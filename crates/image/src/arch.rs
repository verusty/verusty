//! The state of this core, and the few instructions that no crate has for us.

use core::arch::asm;
use core::ops::Range;

use arm_sysregs::el0::accessors::{read_ctr_el0, read_currentel};
use arm_sysregs::el1::accessors::{
    read_icc_iar1_el1, read_id_aa64mmfr1_el1, read_mpidr_el1, read_sctlr_el1, read_tcr_el1,
    read_tpidr_el1, read_ttbr0_el1, write_icc_eoir1_el1, write_tcr_el1, write_tpidr_el1,
    write_ttbr1_el1,
};
use arm_sysregs::el1::registers::{IccEoir1El1, SctlrEl1, TcrEl1, TpidrEl1, Ttbr1El1};
use verusty_adapter::config::PAGE_WORDS;
use verusty_adapter::window::WINDOW;

use crate::console::println;
use crate::CORES;

pub fn exception_level() -> u8 {
    read_currentel().el()
}

/// The affinity fields of this core, as TF-A and Linux name it.
pub fn core_id() -> u64 {
    read_mpidr_el1().bits() & 0xff_00ff_ffff
}

/// The number of this core, below `CORES`, computed as `set_stack` in entry.S does for the stack.
pub fn core_number() -> usize {
    let id = core_id() as usize;
    let number = (id >> 8 & 0xff) * 16 + (id & 0xff);
    // `set_stack` has stopped all others.
    assert!(number < CORES);
    number
}

pub fn mmu_is_on() -> bool {
    read_sctlr_el1().contains(SctlrEl1::M)
}

/// Switches on the MMU and the caches of the first core.
///
/// # Safety
///
/// The MMU is off, no other core runs, and `memory::TABLES` maps all that this core uses, each at its address.
pub unsafe fn first_mmu_on() {
    extern "C" {
        fn first_mmu_on();
    }
    // SAFETY: it changes only registers that a call may change. The caller promises the rest.
    unsafe { first_mmu_on() }
}

/// Gives this core the upper half of the address space, where the window lies.
///
/// # Safety
///
/// `root` is the root of page tables that stay there for good, and that only the adapter writes.
pub unsafe fn use_window(root: *const [u64; PAGE_WORDS]) {
    // The upper half is off here, so nothing of it can be in the TLB.
    // SAFETY: the caller promises that the tables are good.
    unsafe { write_ttbr1_el1(Ttbr1El1::from_bits_retain(root as u64)) };
    // SAFETY: a barrier. The register must hold the new table before the hardware may walk it.
    unsafe { asm!("dsb ishst", "isb", options(nostack, preserves_flags)) };
    // SAFETY: changes nothing but the switch for the upper half.
    unsafe { write_tcr_el1(read_tcr_el1() - TcrEl1::EPD1) };
    // SAFETY: a barrier.
    unsafe { asm!("isb", options(nostack, preserves_flags)) };
}

/// Makes the page tables of the window as they are now visible to the hardware, and removes the window
/// from the TLBs of all cores.
pub fn sync_window() {
    // Bits 0 to 43 are the number of the page. The upper ones, all 0, give no hint of a level.
    let page = WINDOW << 8 >> 20;
    // SAFETY: a TLB can always forget. The assembly may read any memory, for the compiler: so writes to the tables
    // come before it.
    unsafe {
        asm!(
            "dsb ishst",
            "tlbi vaae1is, {page}",
            "dsb ish",
            "isb",
            page = in(reg) page,
            options(nostack, preserves_flags),
        );
    }
}

/// Tells the compiler that something other than Rust code reads and writes this memory. Else it could see that the
/// adapter enters a page, never reads the entry, and removes it, and leave out both writes. No instruction comes of it.
pub fn seen_by_others<T>(it: *const T) {
    // SAFETY: no instruction.
    unsafe { asm!("/* {0} */", in(reg) it, options(nostack, preserves_flags)) };
}

/// Makes the tables of S-EL0 as they are now visible to the hardware, and removes all entries of one ASID from the TLBs of
/// all cores.
pub fn flush_space(asid: u64) {
    // SAFETY: as in `sync_window`.
    unsafe {
        asm!(
            "dsb ishst",
            "tlbi aside1is, {asid}",
            "dsb ish",
            "isb",
            asid = in(reg) asid << 48,
            options(nostack, preserves_flags),
        );
    }
}

/// Writes this memory back from all caches, and removes it from them.
pub fn write_back(range: Range<usize>) {
    let line = 4 << read_ctr_el0().dminline();
    for at in (range.start & !(line - 1)..range.end).step_by(line) {
        // SAFETY: does not change what memory holds, for anyone who uses the caches.
        unsafe { asm!("dc civac, {at}", at = in(reg) at, options(nostack, preserves_flags)) };
    }
    // SAFETY: a barrier.
    unsafe { asm!("dsb sy", options(nostack, preserves_flags)) };
}

/// After S-EL0, and after each copy for it: the tables are those of the kernel, and it could not use memory of S-EL0 by an
/// ordinary access. Nothing else would show a mistake there, since a space has the kernel's memory too.
pub fn kernel_is_alone() {
    let root = read_ttbr0_el1().bits();
    assert!(
        root == &raw const crate::memory::TABLES as u64,
        "TTBR0_EL1 is {root:#x}"
    );
    assert!(user_memory_is_banned(), "PSTATE.PAN is off");
}

/// True also on a chip before Armv8.1, which cannot do it.
fn user_memory_is_banned() -> bool {
    if read_id_aa64mmfr1_el1().pan() == 0 {
        return true;
    }
    let pan: u64;
    // SAFETY: PSTATE.PAN, which is there as the chip has the feature.
    unsafe { asm!("mrs {}, s3_0_c4_c2_3", out(reg) pan, options(nomem, nostack, preserves_flags)) };
    pan >> 22 & 1 == 1
}

/// Notes that this core reports a failure. Returns false if it did so before: then the report
/// itself failed, and must not start again.
pub fn start_reporting() -> bool {
    let first = read_tpidr_el1().is_empty();
    // SAFETY: TPIDR_EL1 has no effect on the machine. Only this flag uses it.
    unsafe { write_tpidr_el1(TpidrEl1::from_bits_retain(1)) };
    first
}

/// Whether the entry code has cleared all of .bss.
pub fn bss_is_clear() -> bool {
    extern "C" {
        static __bss_start: u64;
        static __bss_end: u64;
    }
    let mut at = &raw const __bss_start;
    let end = &raw const __bss_end;
    while at < end {
        // SAFETY: inside .bss, whose bounds link.ld aligns to 16 bytes. Nothing writes to it at this time.
        if unsafe { at.read_volatile() } != 0 {
            return false;
        }
        at = at.wrapping_add(1);
    }
    true
}

/// Takes the pending secure interrupt from the GIC and ends it. None if there was none.
/// TF-A has enabled the system registers of the GIC for the secure state.
///
/// `arm-gic` has the same two steps, but brings a second version of `arm-sysregs`, and leaves the
/// barriers to us as well.
fn take_interrupt() -> Option<u32> {
    let id = read_icc_iar1_el1().intid();
    // SAFETY: a barrier. The GIC sees the acknowledgement before anything that follows.
    unsafe { asm!("dsb sy", options(nostack, preserves_flags)) };
    // 1020 to 1023 are not interrupts, but the GIC's ways to say that there is none for us.
    if (1020..1024).contains(&id) {
        return None;
    }
    write_icc_eoir1_el1(IccEoir1El1::empty().with_intid(id));
    // SAFETY: a barrier. The interrupt has ended before we go on.
    unsafe { asm!("isb", options(nostack, preserves_flags)) };
    Some(id)
}

/// A secure interrupt arrived. We have enabled none, so this is a surprise, but it has to be taken from the GIC, or it
/// would come back at once and for ever.
pub fn report_interrupt() {
    match take_interrupt() {
        Some(id) => println!("verusty: unexpected interrupt {id}"),
        None => println!("verusty: called for an interrupt, but none is pending"),
    }
}

pub fn stop() -> ! {
    extern "C" {
        fn stop() -> !;
    }
    // SAFETY: `stop` in entry.S masks exceptions and loops. It uses neither memory nor stack.
    unsafe { stop() }
}
