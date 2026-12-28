//! Looks at the start of the image from the outside, at every boot. A mistake in the page tables changes no answer to
//! Linux, so without this no test would see it. Each failure is a panic, and each good check ends in one line on the
//! console, for which the scripts wait.
//!
//! The entries that we want are written out here as numbers. They are compared with what the hardware reads from
//! TTBR0_EL1 on, and with what it says when it is asked to translate.

use core::arch::asm;
use core::ops::Range;

use arm_sysregs::el0::accessors::read_tpidrro_el0;
use arm_sysregs::el1::accessors::{
    read_cntkctl_el1, read_cpacr_el1, read_mdscr_el1, read_par_el1, read_sctlr_el1, read_ttbr0_el1,
    read_vbar_el1,
};
use arm_sysregs::el1::registers::{CntkctlEl1, MdscrEl1, ParEl1, SctlrEl1};
use verusty_adapter::window::WINDOW;

use crate::{console, CORES, STACK_SIZE, STACK_STRIDE};

const PAGE: usize = 4096;
const ENTRIES: usize = 512;
/// Bits 12 to 47 of an entry, and of TTBR0_EL1.
const ADDRESS: u64 = 0x0000_ffff_ffff_f000;

// Entries for pages, without the address. Bits 0 and 1: a page. 2: attribute 1 of MAIR, cached. 5: non-secure. 6: for EL0.
// 7: read only. 8 and 9: inner shareable. 10: accessed. 53 and 54: not executable at EL1, at EL0.
const CODE: u64 = 0x0040_0000_0000_0787;
const CONSTANTS: u64 = 0x0060_0000_0000_0787;
const DATA: u64 = 0x0060_0000_0000_0707;
const DEVICE: u64 = 0x0060_0000_0000_0403;
/// Memory of the normal world, while we edit the device tree.
const LENT: u64 = 0x0060_0000_0000_0727;
/// No page.
const NOTHING: u64 = 0;
const VALID: u64 = 1;
const NON_SECURE: u64 = 1 << 5;
const READ_ONLY: u64 = 1 << 7;

struct Image {
    text: usize,
    rodata: usize,
    data: usize,
    stacks: usize,
    end: usize,
}

impl Image {
    fn new() -> Self {
        extern "C" {
            static __text_start: u8;
            static __rodata_start: u8;
            static __data_start: u8;
            static __stacks_start: u8;
            static __stacks_end: u8;
        }
        Image {
            text: &raw const __text_start as usize,
            rodata: &raw const __rodata_start as usize,
            data: &raw const __data_start as usize,
            stacks: &raw const __stacks_start as usize,
            end: &raw const __stacks_end as usize,
        }
    }

    /// The entry that belongs to this page.
    fn wanted(&self, at: usize, lent: &Range<usize>) -> u64 {
        let kind = if lent.contains(&at) {
            LENT
        } else if at == console::BASE.as_ptr() as usize {
            DEVICE
        } else if at < self.text || at >= self.end {
            NOTHING
        } else if at < self.rodata {
            CODE
        } else if at < self.data {
            CONSTANTS
        } else if at < self.stacks || !(at - self.stacks).is_multiple_of(STACK_STRIDE) {
            DATA
        } else {
            // The lowest page of a stack: the guard.
            NOTHING
        };
        match kind {
            NOTHING => NOTHING,
            _ => kind | at as u64,
        }
    }

    fn pages(&self) -> usize {
        (self.end - self.text) / PAGE - CORES + 1
    }
}

/// Reads an entry of a table.
///
/// # Safety
///
/// `table` is the address of a page table of the lower half, and `index` below `ENTRIES`.
unsafe fn entry(table: usize, index: usize) -> u64 {
    // SAFETY: the tables lie in a static of this image. The first core reads them while nobody writes.
    unsafe { (table as *const u64).add(index).read_volatile() }
}

/// What the hardware makes of an access to this address at EL1. None if it would fault.
fn translate(at: usize, write: bool) -> Option<ParEl1> {
    // SAFETY: asks for a translation. No memory is accessed but the page tables, and only PAR_EL1 changes, which
    // nobody else uses.
    unsafe {
        if write {
            asm!("at s1e1w, {}", "isb", in(reg) at, options(nostack, preserves_flags));
        } else {
            asm!("at s1e1r, {}", "isb", in(reg) at, options(nostack, preserves_flags));
        }
    }
    let answer = read_par_el1();
    (!answer.contains(ParEl1::F)).then_some(answer)
}

/// Compares the whole lower half with what it should be. `lent` is memory of the normal world that is mapped at this
/// time. Returns how many pages are mapped.
pub fn lower_half(lent: Range<usize>) -> usize {
    let image = Image::new();
    let root = (read_ttbr0_el1().bits() & ADDRESS) as usize;
    let mut pages = 0;
    // The table that an entry of a higher level leads to. A block is a mistake.
    let next = |table: usize, index: usize| {
        // SAFETY: the root comes from the register, and the others from entries that lead to a table.
        let e = unsafe { entry(table, index) };
        assert!(
            e == 0 || e & !ADDRESS == 0b11,
            "entry {e:#x} for tables at {table:#x}"
        );
        (e != 0).then_some((e & ADDRESS) as usize)
    };
    for i in 0..ENTRIES {
        let Some(middle) = next(root, i) else {
            continue;
        };
        for j in 0..ENTRIES {
            let Some(last) = next(middle, j) else {
                continue;
            };
            for k in 0..ENTRIES {
                let at = ((i << 9 | j) << 9 | k) * PAGE;
                // SAFETY: as above.
                let e = unsafe { entry(last, k) };
                let wanted = image.wanted(at, &lent);
                assert!(e == wanted, "{at:#x} has entry {e:#x}, not {wanted:#x}");
                compare(at, e);
                pages += (e != 0) as usize;
            }
        }
    }
    // Otherwise a table is missing.
    assert!(
        pages == image.pages() + lent.len() / PAGE,
        "{pages} pages are mapped"
    );
    pages
}

/// Whether S-EL0 could read or write there. Every space of S-EL0 has these tables below its first entry.
fn user_reaches(at: usize) -> bool {
    // SAFETY: as in `translate`.
    unsafe { asm!("at s1e0r, {}", "isb", in(reg) at, options(nostack, preserves_flags)) };
    let read = !read_par_el1().contains(ParEl1::F);
    // SAFETY: as in `translate`.
    unsafe { asm!("at s1e0w, {}", "isb", in(reg) at, options(nostack, preserves_flags)) };
    read || !read_par_el1().contains(ParEl1::F)
}

/// Asks the hardware for the same. It may still know an older entry.
fn compare(at: usize, e: u64) {
    assert!(!user_reaches(at), "{at:#x}: S-EL0 has rights");
    let (read, write) = (translate(at, false), translate(at, true));
    assert!(read.is_some() == (e & VALID != 0), "{at:#x}: read {read:?}");
    let writable = e & VALID != 0 && e & READ_ONLY == 0;
    assert!(write.is_some() == writable, "{at:#x}: write {write:?}");
    if let Some(read) = read {
        // Not all of the attributes: a core may report what it made of them.
        let (device, cached) = (read.attr() >> 4 == 0, e >> 2 & 7 == 1);
        assert!(
            read.bits() & ADDRESS == at as u64
                && device != cached
                && read.contains(ParEl1::NS) == (e & NON_SECURE != 0),
            "{at:#x}: {read:?}"
        );
    }
}

/// For each core: MMU, caches and the ban on writable code are on, and that on memory of S-EL0. The registers that say what
/// S-EL0 may use have the values of `init_el1` in entry.S, and its exceptions come to us. A TA runs on whatever core calls,
/// so one core with another value is enough for a TA to reach more than on the first one.
pub fn this_core() {
    crate::arch::kernel_is_alone();
    let on = read_sctlr_el1();
    for bit in [SctlrEl1::M, SctlrEl1::C, SctlrEl1::I, SctlrEl1::WXN] {
        assert!(on.contains(bit), "SCTLR_EL1 is {on:?}");
    }
    extern "C" {
        static exception_vectors: u8;
    }
    let vectors = &raw const exception_vectors as u64;
    for (name, is, wanted) in [
        ("VBAR_EL1", read_vbar_el1().bits(), vectors),
        ("CPACR_EL1", read_cpacr_el1().bits(), 0),
        (
            "CNTKCTL_EL1",
            read_cntkctl_el1().bits(),
            CntkctlEl1::EL0PCTEN.bits(),
        ),
        ("MDSCR_EL1", read_mdscr_el1().bits(), MdscrEl1::TDCC.bits()),
        ("TPIDRRO_EL0", read_tpidrro_el0().bits(), 0),
    ] {
        assert!(is == wanted, "{name} is {is:#x}, not {wanted:#x}");
    }
}

/// Only while no other core runs, since they share the window, and one of them may be in a call.
pub fn window_is_closed() {
    assert!(translate(WINDOW as usize, false).is_none(), "open window");
}

/// How much of the stack of the first core was ever used. entry.S has filled it with ones.
pub fn stack_used() -> usize {
    let bottom = Image::new().stacks + crate::arch::core_number() * STACK_STRIDE + PAGE;
    let words = STACK_SIZE / 8;
    // SAFETY: the words lie in the stack of this core. Below `sp` nothing changes meanwhile, and the scan ends before
    // it reaches the frames in use, since these are not all ones.
    let unused = (0..words)
        .take_while(|n| unsafe { (bottom as *const u64).add(*n).read_volatile() } == u64::MAX)
        .count();
    STACK_SIZE - 8 * unused
}
