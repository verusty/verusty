//! The lower half of the address space: our image, page by page, and the UART, each at its own address.
//!
//! Made once, at boot. No value from the normal world gets in here: for its memory there is the window
//! in the upper half, which verified code manages. See docs/ADAPTER.md.

use aarch64_paging::descriptor::{El1Attributes, PhysicalAddress};
use aarch64_paging::paging::{
    Constraints, El1And0, MemoryRegion, PageTable, Translation, VaRange, PAGE_SIZE,
};
use aarch64_paging::Mapping;
use core::cell::UnsafeCell;
use core::mem::ManuallyDrop;
use core::ops::Range;
use core::ptr::NonNull;

use crate::{console, CORES, STACK_STRIDE};

/// All memory of the secure world on this platform, also that of TF-A.
pub const SECURE: Range<u64> = 0x0e00_0000..0x0f00_0000;
/// The part that TF-A gives us, as in link.ld.
pub const OURS: Range<u64> = 0x0e10_0000..0x0f00_0000;

/// Three levels, for 39 bits of address. `TCR` in main.rs must agree.
const ROOT_LEVEL: usize = 1;
pub const ADDRESS_BITS: u8 = 39;

// The attribute numbers are those of `window::MAIR`.
const DEVICE: El1Attributes = El1Attributes::ATTRIBUTE_INDEX_0;
const CACHED: El1Attributes =
    El1Attributes::ATTRIBUTE_INDEX_1.union(El1Attributes::INNER_SHAREABLE);
const NEVER_EXECUTE: El1Attributes = El1Attributes::PXN.union(El1Attributes::UXN);
const VALID: El1Attributes = El1Attributes::VALID.union(El1Attributes::ACCESSED);

/// Enough for an image across four regions of 2 MB, the UART, and a device tree across two.
const TABLES_MAX: usize = 11;

#[repr(transparent)]
pub struct Tables(UnsafeCell<[PageTable<El1Attributes>; TABLES_MAX]>);

// SAFETY: only `Pool` hands out pointers into it, each table once, and there is one `Pool`, on the first core.
unsafe impl Sync for Tables {}

/// The first table is the root. entry.S puts its address into TTBR0_EL1 on every core.
pub static TABLES: Tables = Tables(UnsafeCell::new([PageTable::EMPTY; TABLES_MAX]));

/// The entry of the root for the first GB, where all of the kernel lies. Every space of S-EL0 has it as well. It stays as
/// it is: later changes, for the device tree, are below other entries or in deeper tables.
pub fn first_entry() -> u64 {
    // SAFETY: inside the root. Only `LowerHalf` writes there, on the first core, and it has no reference between calls.
    unsafe { TABLES.0.get().cast::<u64>().read_volatile() }
}

/// Takes tables from `TABLES`, one after the other.
struct Pool {
    used: usize,
}

impl Translation<El1Attributes> for Pool {
    fn allocate_table(&mut self) -> (NonNull<PageTable<El1Attributes>>, PhysicalAddress) {
        assert!(self.used < TABLES_MAX, "out of page tables");
        // SAFETY: the index is in the array, as just checked.
        let table = unsafe {
            TABLES
                .0
                .get()
                .cast::<PageTable<El1Attributes>>()
                .add(self.used)
        };
        self.used += 1;
        let table = NonNull::new(table).expect("a static has an address");
        (table, PhysicalAddress(table.as_ptr() as usize))
    }

    /// Not used again. We never replace a table, so this does not run.
    unsafe fn deallocate_table(&mut self, _table: NonNull<PageTable<El1Attributes>>) {}

    fn physical_to_virtual(&self, pa: PhysicalAddress) -> NonNull<PageTable<El1Attributes>> {
        NonNull::new(pa.0 as *mut PageTable<El1Attributes>).expect("no table is at address 0")
    }
}

/// Never dropped, since the hardware goes on using the tables.
pub struct LowerHalf(ManuallyDrop<Mapping<Pool, El1And0>>);

impl LowerHalf {
    /// The tables for our image and the UART. Runs once, with the MMU off, so without atomic instructions
    /// other than single loads and stores.
    ///
    /// # Safety
    ///
    /// Only one may ever be made.
    pub unsafe fn new() -> Self {
        extern "C" {
            static __text_start: u8;
            static __rodata_start: u8;
            static __data_start: u8;
            static __stacks_start: u8;
            static __stacks_end: u8;
        }
        let text = &raw const __text_start as usize;
        let rodata = &raw const __rodata_start as usize;
        let data = &raw const __data_start as usize;
        let stacks = &raw const __stacks_start as usize;
        assert!(&raw const __stacks_end as usize == stacks + CORES * STACK_STRIDE);

        let pool = Pool { used: 0 };
        let asid = 0;
        let mapping =
            Mapping::with_asid_and_va_range(pool, asid, ROOT_LEVEL, El1And0, VaRange::Lower);
        let mut this = LowerHalf(ManuallyDrop::new(mapping));
        assert!(this.0.root_address().0 == TABLES.0.get() as usize);

        this.map(
            text..rodata,
            CACHED | El1Attributes::READ_ONLY | El1Attributes::UXN,
        );
        this.map(
            rodata..data,
            CACHED | El1Attributes::READ_ONLY | NEVER_EXECUTE,
        );
        this.map(data..stacks, CACHED | NEVER_EXECUTE);
        for core in 0..CORES {
            // The lowest page is the guard. It stays unmapped.
            let stack = stacks + core * STACK_STRIDE;
            this.map(
                stack + PAGE_SIZE..stack + STACK_STRIDE,
                CACHED | NEVER_EXECUTE,
            );
        }
        let uart = console::BASE.as_ptr() as usize;
        this.map(uart..uart + PAGE_SIZE, DEVICE | NEVER_EXECUTE);
        this
    }

    /// From now on a change also reaches the TLBs. Call it when the MMU is on.
    pub fn mark_active(&mut self) {
        self.0.mark_active();
    }

    /// Lends `range` of normal memory to `f`, cached, non-secure and not executable. Afterwards it is out of the
    /// tables, of all TLBs, and of the caches, since the next user has them off.
    ///
    /// # Safety
    ///
    /// Nobody else uses that memory meanwhile, so the normal world must not run yet.
    pub unsafe fn with_normal<R>(
        &mut self,
        range: Range<usize>,
        f: impl FnOnce(&mut [u8]) -> R,
    ) -> R {
        let whole = |at: usize| at.is_multiple_of(PAGE_SIZE);
        assert!(whole(range.start) && whole(range.end), "not whole pages");
        self.map(range.clone(), CACHED | NEVER_EXECUTE | El1Attributes::NS);
        // SAFETY: just mapped, and as `map` succeeded, apart from all that was mapped before. Any bytes are good,
        // and our caller promises that nobody else uses them.
        let bytes = unsafe { core::slice::from_raw_parts_mut(range.start as *mut u8, range.len()) };
        let result = f(bytes);
        crate::check::lower_half(range.clone());
        // As long as the memory is mapped as cached, the core may load lines from it whenever it likes. So first that
        // mapping goes. For the cache instructions, which need an address, a mapping as a device will do.
        self.set(range.clone(), El1Attributes::empty());
        self.map(range.clone(), DEVICE | NEVER_EXECUTE | El1Attributes::NS);
        crate::arch::write_back(range.clone());
        self.set(range, El1Attributes::empty());
        result
    }

    fn map(&mut self, range: Range<usize>, attributes: El1Attributes) {
        self.set(range, attributes | VALID);
    }

    fn set(&mut self, range: Range<usize>, attributes: El1Attributes) {
        let pages = Constraints::NO_BLOCK_MAPPINGS | Constraints::NO_CONTIGUOUS_HINT;
        let region = MemoryRegion::new(range.start, range.end);
        let same = PhysicalAddress(range.start);
        if let Err(error) = self.0.map_range(&region, same, attributes, pages) {
            panic!("cannot map {region}: {error}");
        }
    }
}
