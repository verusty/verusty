//! The SMC instruction with all registers under control.
//!
//! The MMU stays off, so all memory is Device memory. The target forbids unaligned accesses.
use core::arch::{asm, naked_asm};
use core::cell::UnsafeCell;
use core::mem::offset_of;

/// General registers around an SMC. The assembly relies on x being first.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
pub struct Regs {
    /// x0 to x30
    pub x: [u64; 31],
    pub sp_el0: u64,
    pub v: [[u64; 2]; 32],
    pub fpcr: u64,
    pub fpsr: u64,
}

impl Regs {
    pub const ZERO: Self = Regs {
        x: [0; 31],
        sp_el0: 0,
        v: [[0; 2]; 32],
        fpcr: 0,
        fpsr: 0,
    };
}

#[repr(C, align(16))]
struct Probe {
    after: Regs,
    before: Regs,
    sp_before: u64,
    sp_after: u64,
}

struct ProbeCell(UnsafeCell<Probe>);
// SAFETY: one core, interrupts masked, and only `smc` below touches it.
unsafe impl Sync for ProbeCell {}

/// Fixed address: after the SMC no register can be trusted to hold a pointer.
static PROBE: ProbeCell = ProbeCell(UnsafeCell::new(Probe {
    after: Regs::ZERO,
    before: Regs::ZERO,
    sp_before: 0,
    sp_after: 0,
}));

/// Loads every register from PROBE.before, does the SMC, stores every register to PROBE.after.
#[unsafe(naked)]
unsafe extern "C" fn smc_all_registers() {
    naked_asm!(
        ".arch_extension fp",
        ".arch_extension simd",
        "stp     x29, x30, [sp, #-112]!",
        "stp     x19, x20, [sp, #16]",
        "stp     x21, x22, [sp, #32]",
        "stp     x23, x24, [sp, #48]",
        "stp     x25, x26, [sp, #64]",
        "stp     x27, x28, [sp, #80]",
        "str     x18, [sp, #96]",
        "adrp    x9, {probe}",
        "add     x9, x9, :lo12:{probe}",
        "mov     x10, sp",
        "str     x10, [x9, #{sp_before}]",
        "add     x30, x9, #{before}",
        "add     x10, x30, #{v}",
        "ldp     q0, q1, [x10], #32",
        "ldp     q2, q3, [x10], #32",
        "ldp     q4, q5, [x10], #32",
        "ldp     q6, q7, [x10], #32",
        "ldp     q8, q9, [x10], #32",
        "ldp     q10, q11, [x10], #32",
        "ldp     q12, q13, [x10], #32",
        "ldp     q14, q15, [x10], #32",
        "ldp     q16, q17, [x10], #32",
        "ldp     q18, q19, [x10], #32",
        "ldp     q20, q21, [x10], #32",
        "ldp     q22, q23, [x10], #32",
        "ldp     q24, q25, [x10], #32",
        "ldp     q26, q27, [x10], #32",
        "ldp     q28, q29, [x10], #32",
        "ldp     q30, q31, [x10], #32",
        "ldp     x11, x12, [x10]",
        "msr     fpcr, x11",
        "msr     fpsr, x12",
        "ldr     x10, [x30, #{sp_el0}]",
        "msr     sp_el0, x10",
        "ldp     x0, x1, [x30]",
        "ldp     x2, x3, [x30, #16]",
        "ldp     x4, x5, [x30, #32]",
        "ldp     x6, x7, [x30, #48]",
        "ldp     x8, x9, [x30, #64]",
        "ldp     x10, x11, [x30, #80]",
        "ldp     x12, x13, [x30, #96]",
        "ldp     x14, x15, [x30, #112]",
        "ldp     x16, x17, [x30, #128]",
        "ldp     x18, x19, [x30, #144]",
        "ldp     x20, x21, [x30, #160]",
        "ldp     x22, x23, [x30, #176]",
        "ldp     x24, x25, [x30, #192]",
        "ldp     x26, x27, [x30, #208]",
        "ldp     x28, x29, [x30, #224]",
        "ldr     x30, [x30, #240]",
        "smc     #0",
        // x30 must be free as a pointer; nothing else here uses TPIDR_EL1.
        "msr     tpidr_el1, x30",
        "adrp    x30, {probe}",
        "add     x30, x30, :lo12:{probe}",
        "stp     x0, x1, [x30]",
        "stp     x2, x3, [x30, #16]",
        "stp     x4, x5, [x30, #32]",
        "stp     x6, x7, [x30, #48]",
        "stp     x8, x9, [x30, #64]",
        "stp     x10, x11, [x30, #80]",
        "stp     x12, x13, [x30, #96]",
        "stp     x14, x15, [x30, #112]",
        "stp     x16, x17, [x30, #128]",
        "stp     x18, x19, [x30, #144]",
        "stp     x20, x21, [x30, #160]",
        "stp     x22, x23, [x30, #176]",
        "stp     x24, x25, [x30, #192]",
        "stp     x26, x27, [x30, #208]",
        "stp     x28, x29, [x30, #224]",
        "mrs     x0, tpidr_el1",
        "mrs     x1, sp_el0",
        "stp     x0, x1, [x30, #240]",
        "mov     x0, sp",
        "str     x0, [x30, #{sp_after}]",
        "add     x10, x30, #{v}",
        "stp     q0, q1, [x10], #32",
        "stp     q2, q3, [x10], #32",
        "stp     q4, q5, [x10], #32",
        "stp     q6, q7, [x10], #32",
        "stp     q8, q9, [x10], #32",
        "stp     q10, q11, [x10], #32",
        "stp     q12, q13, [x10], #32",
        "stp     q14, q15, [x10], #32",
        "stp     q16, q17, [x10], #32",
        "stp     q18, q19, [x10], #32",
        "stp     q20, q21, [x10], #32",
        "stp     q22, q23, [x10], #32",
        "stp     q24, q25, [x10], #32",
        "stp     q26, q27, [x10], #32",
        "stp     q28, q29, [x10], #32",
        "stp     q30, q31, [x10], #32",
        "mrs     x11, fpcr",
        "mrs     x12, fpsr",
        "stp     x11, x12, [x10]",
        // Go on with the old stack even if the SMC changed SP, so that it can be reported.
        "ldr     x0, [x30, #{sp_before}]",
        "mov     sp, x0",
        "ldr     x18, [sp, #96]",
        "ldp     x27, x28, [sp, #80]",
        "ldp     x25, x26, [sp, #64]",
        "ldp     x23, x24, [sp, #48]",
        "ldp     x21, x22, [sp, #32]",
        "ldp     x19, x20, [sp, #16]",
        "ldp     x29, x30, [sp], #112",
        "ret",
        ".arch_extension nosimd",
        ".arch_extension nofp",
        probe = sym PROBE,
        before = const offset_of!(Probe, before),
        sp_before = const offset_of!(Probe, sp_before),
        sp_after = const offset_of!(Probe, sp_after),
        sp_el0 = const offset_of!(Regs, sp_el0),
        v = const offset_of!(Regs, v),
    )
}

/// System registers around an SMC. For each: its name; the value to write, made from a pattern; the
/// bits to compare. Those without a value keep what they have.
///
/// The MMU, pointer authentication and the timers are off here, so the patterns have no effect. TF-A
/// saves some of these registers; the timers and the keys are kept by nobody, so BL32 must not touch them.
///
/// Not through `arm-sysregs`: it has no accessor for the upper half of the APGA key.
macro_rules! system_registers {
    ($($name:literal, $register:literal $(= $value:expr)?, $mask:expr;)*) => {
        pub const SYSTEM_NAMES: &[&str] = &[$($name),*];

        /// Writes the patterns, and returns what the registers have to hold afterwards.
        fn prepare_system(pattern: impl Fn(u32) -> u64) -> [u64; SYSTEM_NAMES.len()] {
            let mut want = read_system();
            let mut n = 0;
            $(
                $(
                    let make: fn(u64) -> u64 = $value;
                    want[n] = make(pattern(n as u32)) & $mask;
                    // SAFETY: nothing in this program depends on the register, see above.
                    unsafe { asm!(concat!("msr ", $register, ", {}"), in(reg) want[n]) };
                )?
                n += 1;
            )*
            // SAFETY: a barrier, so that the writes come before the SMC.
            unsafe { asm!("isb") };
            debug_assert!(n == want.len());
            want
        }

        fn read_system() -> [u64; SYSTEM_NAMES.len()] {
            [$({
                let value: u64;
                // SAFETY: reading has no side effect.
                unsafe { asm!(concat!("mrs {}, ", $register), out(reg) value) };
                value & $mask
            }),*]
        }
    };
}

const ALL: u64 = u64::MAX;
system_registers! {
    "CNTV_CVAL_EL0", "cntv_cval_el0" = |p| p, ALL;
    "CNTP_CVAL_EL0", "cntp_cval_el0" = |p| p, ALL;
    // Disabled and masked. The status bit has no meaning then.
    "CNTV_CTL_EL0", "cntv_ctl_el0" = |_| 2, 3;
    "CNTP_CTL_EL0", "cntp_ctl_el0" = |_| 2, 3;
    // EL0 may use the counters and timers, no event stream.
    "CNTKCTL_EL1", "cntkctl_el1" = |_| 0x303, ALL;
    "APIAKeyLo_EL1", "s3_0_c2_c1_0" = |p| p, ALL;
    "APIAKeyHi_EL1", "s3_0_c2_c1_1" = |p| p, ALL;
    "APIBKeyLo_EL1", "s3_0_c2_c1_2" = |p| p, ALL;
    "APIBKeyHi_EL1", "s3_0_c2_c1_3" = |p| p, ALL;
    "APDAKeyLo_EL1", "s3_0_c2_c2_0" = |p| p, ALL;
    "APDAKeyHi_EL1", "s3_0_c2_c2_1" = |p| p, ALL;
    "APDBKeyLo_EL1", "s3_0_c2_c2_2" = |p| p, ALL;
    "APDBKeyHi_EL1", "s3_0_c2_c2_3" = |p| p, ALL;
    "APGAKeyLo_EL1", "s3_0_c2_c3_0" = |p| p, ALL;
    "APGAKeyHi_EL1", "s3_0_c2_c3_1" = |p| p, ALL;
    "TPIDR_EL0", "tpidr_el0" = |p| p, ALL;
    "TPIDRRO_EL0", "tpidrro_el0" = |p| p, ALL;
    "CONTEXTIDR_EL1", "contextidr_el1" = |p| p, 0xffff_ffff;
    "ELR_EL1", "elr_el1" = |p| p, ALL;
    "FAR_EL1", "far_el1" = |p| p, ALL;
    "TTBR0_EL1", "ttbr0_el1" = |p| p, !0xfff;
    "TTBR1_EL1", "ttbr1_el1" = |p| p, !0xfff;
    "SCTLR_EL1", "sctlr_el1", ALL;
    "TCR_EL1", "tcr_el1", ALL;
    "MAIR_EL1", "mair_el1", ALL;
    "VBAR_EL1", "vbar_el1", ALL;
    "CPACR_EL1", "cpacr_el1", ALL;
}

pub struct After {
    pub regs: Regs,
    pub sp_kept: bool,
    /// In the order of SYSTEM_NAMES.
    pub system_before: [u64; SYSTEM_NAMES.len()],
    pub system: [u64; SYSTEM_NAMES.len()],
}

/// One SMC with these registers, and with system registers made from `system_pattern`.
pub fn smc(before: &Regs, system_pattern: impl Fn(u32) -> u64) -> After {
    let system_before = prepare_system(system_pattern);
    // SAFETY: the assembly saves what Rust needs. What the secure world does with our memory is
    // what we are here to test.
    unsafe {
        let p = PROBE.0.get();
        (*p).before = *before;
        smc_all_registers();
        After {
            regs: (*p).after,
            sp_kept: (*p).sp_before == (*p).sp_after,
            system_before,
            system: read_system(),
        }
    }
}

/// Where the second core starts, with the MMU off as here. The crate `aarch64-rt` has such an entry
/// as well, but only together with its own way to pass a closure.
#[unsafe(naked)]
pub unsafe extern "C" fn second_entry() -> ! {
    naked_asm!(
        "mrs     x0, cpacr_el1",
        "orr     x0, x0, #(3 << 20)",
        "msr     cpacr_el1, x0",
        "isb",
        "adrp    x0, {stack}",
        "add     x0, x0, :lo12:{stack}",
        "add     sp, x0, {size}",
        "bl      {vectors}",
        "b       {main}",
        stack = sym SECOND_STACK,
        size = const SECOND_STACK_SIZE,
        vectors = sym aarch64_rt::set_exception_vector,
        main = sym crate::second_core::second_main,
    )
}

const SECOND_STACK_SIZE: usize = 0x8000;
#[repr(C, align(16))]
struct SecondStack(UnsafeCell<[u8; SECOND_STACK_SIZE]>);
// SAFETY: only the second core uses it, as its stack.
unsafe impl Sync for SecondStack {}
static SECOND_STACK: SecondStack = SecondStack(UnsafeCell::new([0; SECOND_STACK_SIZE]));

/// The virtual counter, which runs all the time and which BL32 cannot stop.
pub fn counter() -> u64 {
    let value: u64;
    // SAFETY: reading has no side effect. The barrier keeps it in its place.
    unsafe { asm!("isb", "mrs {}, cntvct_el0", out(reg) value) };
    value
}

pub fn counter_frequency() -> u64 {
    let value: u64;
    // SAFETY: as above.
    unsafe { asm!("mrs {}, cntfrq_el0", out(reg) value) };
    value
}
