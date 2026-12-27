//! The state of this core, and the few instructions that no crate has for us.

use core::arch::asm;

use arm_sysregs::el0::accessors::read_currentel;
use arm_sysregs::el1::accessors::{
    read_icc_iar1_el1, read_mpidr_el1, read_tpidr_el1, write_icc_eoir1_el1, write_tpidr_el1,
};
use arm_sysregs::el1::registers::{IccEoir1El1, TpidrEl1};

pub fn exception_level() -> u8 {
    read_currentel().el()
}

/// The affinity fields of this core, as TF-A and Linux name it.
pub fn core_id() -> u64 {
    read_mpidr_el1().bits() & 0xff_00ff_ffff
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
pub fn take_interrupt() -> Option<u32> {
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

pub fn stop() -> ! {
    extern "C" {
        fn stop() -> !;
    }
    // SAFETY: `stop` in entry.S masks exceptions and loops. It uses neither memory nor stack.
    unsafe { stop() }
}
