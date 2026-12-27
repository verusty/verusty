//! The few instructions that Rust has no words for.

use core::arch::asm;

macro_rules! read_register {
    ($name:literal) => {{
        let value: u64;
        // SAFETY: reads a system register that EL1 may read, without side effects.
        unsafe { asm!(concat!("mrs {}, ", $name), out(reg) value, options(nomem, nostack, preserves_flags)) };
        value
    }};
}

pub fn exception_level() -> u64 {
    (read_register!("CurrentEL") >> 2) & 3
}

/// The affinity fields of this core, as TF-A and Linux name it.
pub fn core_id() -> u64 {
    read_register!("mpidr_el1") & 0xff_00ff_ffff
}

/// Notes that this core reports a failure. Returns false if it did so before: then the report
/// itself failed, and must not start again.
pub fn start_reporting() -> bool {
    let first = read_register!("tpidr_el1") == 0;
    // SAFETY: TPIDR_EL1 has no effect on the machine. Only this flag uses it.
    unsafe { asm!("msr tpidr_el1, {}", in(reg) 1u64, options(nomem, nostack, preserves_flags)) };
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
pub fn take_interrupt() -> Option<u32> {
    let id: u64;
    // SAFETY: TF-A has enabled the system registers of the GIC for the secure state. Reading
    // ICC_IAR1_EL1 acknowledges an interrupt, which touches no memory of ours.
    unsafe {
        asm!("mrs {}, s3_0_c12_c12_0", "dsb sy", out(reg) id, options(nostack, preserves_flags))
    };
    let id = id as u32 & 0xff_ffff;
    // 1020 to 1023 are not interrupts, but the GIC's ways to say that there is none for us.
    if (1020..1024).contains(&id) {
        return None;
    }
    // SAFETY: writes to ICC_EOIR1_EL1 the number just read from ICC_IAR1_EL1, as the GIC requires.
    unsafe {
        asm!("msr s3_0_c12_c12_1, {}", "isb", in(reg) u64::from(id), options(nostack, preserves_flags))
    };
    Some(id)
}

pub fn stop() -> ! {
    extern "C" {
        fn stop() -> !;
    }
    // SAFETY: `stop` in entry.S masks exceptions and loops. It uses neither memory nor stack.
    unsafe { stop() }
}
