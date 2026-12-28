//! The SMC instruction with all registers under control.
//!
//! The MMU stays off, so all memory is Device memory. The target forbids unaligned accesses.
use core::arch::{asm, naked_asm};
use core::cell::UnsafeCell;
use core::mem::offset_of;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use arm_sysregs::el1::accessors::read_mpidr_el1;

/// General registers around an SMC. The assembly relies on x being first.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
pub struct Regs {
    /// x0 to x30
    pub x: [u64; 31],
    pub sp_el0: u64,
    pub fpcr: u64,
    pub fpsr: u64,
}

impl Regs {
    pub const ZERO: Self = Regs {
        x: [0; 31],
        sp_el0: 0,
        fpcr: 0,
        fpsr: 0,
    };
}

/// The registers of SVE, one after the other. How long they are is chosen before each SMC, up to 2048 bits, and
/// what is behind the last one means nothing. The low 128 bits of z0 to z31 are v0 to v31.
#[repr(C, align(16))]
struct Vectors {
    p: [u64; 16 * 4],
    ffr: [u64; 4],
    // Last, since the assembly can only add small numbers.
    z: [u64; 32 * 32],
}

impl Vectors {
    const ZERO: Self = Vectors {
        p: [0; 16 * 4],
        ffr: [0; 4],
        z: [0; 32 * 32],
    };
}

#[repr(C, align(16))]
struct Probe {
    after: Regs,
    before: Regs,
    vectors_after: Vectors,
    vectors_before: Vectors,
    sp_before: u64,
    sp_after: u64,
}

struct ProbeCell(UnsafeCell<Probe>);
// SAFETY: one core at a time, see `second_core::run`, interrupts masked, and only `smc` below touches it.
unsafe impl Sync for ProbeCell {}

/// Fixed address: after the SMC no register can be trusted to hold a pointer.
static PROBE: ProbeCell = ProbeCell(UnsafeCell::new(Probe {
    after: Regs::ZERO,
    before: Regs::ZERO,
    vectors_after: Vectors::ZERO,
    vectors_before: Vectors::ZERO,
    sp_before: 0,
    sp_after: 0,
}));

/// Loads every register from PROBE.before, does the SMC, stores every register to PROBE.after.
#[unsafe(naked)]
unsafe extern "C" fn smc_all_registers() {
    naked_asm!(
        ".arch_extension fp",
        ".arch_extension simd",
        ".arch_extension sve",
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
        "adrp    x10, {probe} + {vectors_before}",
        "add     x10, x10, :lo12:{probe} + {vectors_before}",
        "add     x11, x10, #{ffr}",
        "ldr     p0, [x11]",
        "wrffr   p0.b",
        "add     x11, x10, #{p}",
        ".irp    n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15",
        "ldr     p\\n, [x11, #\\n, mul vl]",
        ".endr",
        "add     x12, x10, #{z}",
        ".irp    n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
        "ldr     z\\n, [x12, #\\n, mul vl]",
        ".endr",
        "ldr     x11, [x30, #{fpcr}]",
        "ldr     x12, [x30, #{fpsr}]",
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
        "adrp    x10, {probe} + {vectors_after}",
        "add     x10, x10, :lo12:{probe} + {vectors_after}",
        "add     x12, x10, #{z}",
        ".irp    n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
        "str     z\\n, [x12, #\\n, mul vl]",
        ".endr",
        "add     x11, x10, #{p}",
        ".irp    n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15",
        "str     p\\n, [x11, #\\n, mul vl]",
        ".endr",
        "rdffr   p0.b",
        "add     x11, x10, #{ffr}",
        "str     p0, [x11]",
        "mrs     x11, fpcr",
        "mrs     x12, fpsr",
        "str     x11, [x30, #{fpcr}]",
        "str     x12, [x30, #{fpsr}]",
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
        ".arch_extension nosve",
        ".arch_extension nosimd",
        ".arch_extension nofp",
        probe = sym PROBE,
        before = const offset_of!(Probe, before),
        sp_before = const offset_of!(Probe, sp_before),
        sp_after = const offset_of!(Probe, sp_after),
        sp_el0 = const offset_of!(Regs, sp_el0),
        fpcr = const offset_of!(Regs, fpcr),
        fpsr = const offset_of!(Regs, fpsr),
        vectors_before = const offset_of!(Probe, vectors_before),
        vectors_after = const offset_of!(Probe, vectors_after),
        p = const offset_of!(Vectors, p),
        ffr = const offset_of!(Vectors, ffr),
        z = const offset_of!(Vectors, z),
    )
}

/// System registers around an SMC. For each: its name; the value to write, made from a pattern; the
/// bits to compare. Those without a value keep what they have.
///
/// The MMU, pointer authentication and the timers are off here, so the patterns have no effect, but for the virtual
/// timer, see `interrupt_after`. TF-A saves some of these registers; the timers, the keys, ZCR_EL1 and PMUSERENR_EL0
/// are kept by nobody else, so BL32 must not change them.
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
    "CNTV_CVAL_EL0", "cntv_cval_el0" = |p| match ALARM.load(Relaxed) {
        0 => p,
        ticks => counter() + ticks,
    }, ALL;
    "CNTP_CVAL_EL0", "cntp_cval_el0" = |p| p, ALL;
    // Disabled and masked. The status bit has no meaning then.
    "CNTV_CTL_EL0", "cntv_ctl_el0" = |_| if ALARM.load(Relaxed) == 0 { 2 } else { 1 }, 3;
    "CNTP_CTL_EL0", "cntp_ctl_el0" = |_| 2, 3;
    // EL0 may use the counters and timers, no event stream.
    "CNTKCTL_EL1", "cntkctl_el1" = |_| 0x303, ALL;
    // The length of the registers of SVE, in units of 128 bits and one less. Mostly 256 bits, since more take longer.
    "ZCR_EL1", "s3_0_c1_c2_0" = |p| match (p >> 16) % 16 { 0 => 15, 1 => 0, _ => 1 }, ALL;
    // What EL0 may do with the performance counters.
    "PMUSERENR_EL0", "pmuserenr_el0" = |p| (p >> 16) % 16, 0x7f;
    // TDCC: whether EL0 may use the channel to a debugger. The secure world has a value of its own, so that TF-A has to
    // exchange it.
    "MDSCR_EL1", "mdscr_el1" = |p| ((p >> 16) % 2) << 12, 1 << 12;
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
    /// Bit n: zn is not what it was, and the same for p0 to p15. Then FFR.
    pub z_changed: u32,
    pub p_changed: u32,
    pub ffr_changed: bool,
    pub sp_kept: bool,
    /// In the order of SYSTEM_NAMES.
    pub system_before: [u64; SYSTEM_NAMES.len()],
    pub system: [u64; SYSTEM_NAMES.len()],
}

/// One SMC with these registers, with system registers made from `system_pattern`, and with those of SVE from
/// `vector_pattern`.
pub fn smc(
    before: &Regs,
    system_pattern: impl Fn(u32) -> u64,
    vector_pattern: impl Fn(u32) -> u64,
) -> After {
    // First this, since it sets the length of the others.
    let system_before = prepare_system(system_pattern);
    // SAFETY: the assembly saves what Rust needs. What the secure world does with our memory is
    // what we are here to test. Only this function uses PROBE, see there.
    unsafe {
        let p = &mut *PROBE.0.get();
        let bytes = vector_bytes();
        let words = bytes / 8;
        for (n, word) in p.vectors_before.z.iter_mut().enumerate().take(32 * words) {
            *word = vector_pattern(n as u32);
        }
        for (n, word) in p.vectors_before.p.iter_mut().enumerate().take(2 * words) {
            *word = vector_pattern(!(n as u32));
        }
        // Only the first bits may be set.
        let set = vector_pattern(0) % (bytes as u64 + 1);
        for (n, word) in p.vectors_before.ffr.iter_mut().enumerate() {
            let bits = set.saturating_sub(64 * n as u64).min(64);
            *word = u64::MAX.checked_shr(64 - bits as u32).unwrap_or(0);
        }
        p.before = *before;
        wait_for_alarm_at_once();
        smc_all_registers();
        let system = read_system();
        stop_alarm();
        // Not through `p`, which the assembly does not know.
        let p = &*PROBE.0.get();
        // The words of register n, if each has `size` bytes. Those of p can be shorter than a word.
        let changed = |before: &[u64], after: &[u64], size: usize, count: usize| {
            (0..count).fold(0u32, |mask, n| {
                let same = if size >= 8 {
                    let at = size / 8 * n..size / 8 * (n + 1);
                    before[at.clone()] == after[at]
                } else {
                    let at = |all: &[u64]| {
                        all[n * size / 8] >> (8 * (n * size % 8)) & ((1 << (8 * size)) - 1)
                    };
                    at(before) == at(after)
                };
                mask | (!same as u32) << n
            })
        };
        let (old, new) = (&p.vectors_before, &p.vectors_after);
        After {
            regs: p.after,
            z_changed: changed(&old.z, &new.z, bytes, 32),
            p_changed: changed(&old.p, &new.p, bytes / 8, 16),
            ffr_changed: changed(&old.ffr, &new.ffr, bytes / 8, 1) != 0,
            sp_kept: p.sp_before == p.sp_after,
            system_before,
            system,
        }
    }
}

/// How long a register z0 to z31 is now.
fn vector_bytes() -> usize {
    let bytes: usize;
    // SAFETY: reads a constant of the processor's state.
    unsafe { asm!(".arch_extension sve", "rdvl {}, #1", ".arch_extension nosve", out(reg) bytes) };
    bytes
}

/// Lets this core use SVE, which QEMU's processor has. Without it the program ends here, with an exception.
pub fn enable_vectors() {
    // SAFETY: Rust code of this target uses no such registers.
    unsafe {
        asm!("mrs {x}, cpacr_el1", "orr {x}, {x}, #(3 << 16)", "msr cpacr_el1, {x}", "isb", x = out(reg) _)
    };
}

/// After so many ticks an interrupt stops each call that is still running. 0: never.
static ALARM: AtomicU64 = AtomicU64::new(0);

/// From now on the virtual timer runs during each SMC, for so many microseconds. The interrupts stay masked here, so
/// one that comes is never taken, and it goes away when the timer stops after the call. But it stops a TA.
///
/// 0 is an interrupt that is there already when the call begins, so a TA is stopped at its first instruction. `None`
/// stops all that again. The GIC is set up at the first use. A crate for it would need older versions of two
/// crates that we have already, for these few registers.
pub fn interrupt_after(microseconds: Option<u64>) {
    const DISTRIBUTOR: u64 = 0x0800_0000;
    /// Of the first core: the frame for its own interrupts. Those of the others follow.
    const REDISTRIBUTOR: u64 = 0x080b_0000;
    const NEXT_CORE: u64 = 0x2_0000;
    const TIMER: u64 = 27;
    let Some(microseconds) = microseconds else {
        ALARM.store(0, Relaxed);
        return;
    };
    // SAFETY: registers of the interrupt controller of QEMU's machine, as the manual of GICv3 describes them. TF-A
    // has woken it up. This core has interrupts masked, so nothing changes for this program.
    unsafe {
        let distributor = DISTRIBUTOR as *mut u32;
        // Non-secure group 1 on, with affinity routing.
        distributor.write_volatile(distributor.read_volatile() | 0x12);
        let mine = REDISTRIBUTOR + NEXT_CORE * (read_mpidr_el1().bits() & 0xff);
        ((mine + 0x400 + TIMER) as *mut u8).write_volatile(0x80);
        ((mine + 0x100) as *mut u32).write_volatile(1 << TIMER);
        asm!(
            "msr s3_0_c12_c12_5, {one}", // ICC_SRE_EL1
            "isb",
            "msr s3_0_c4_c6_0, {all}",   // ICC_PMR_EL1
            "msr s3_0_c12_c12_7, {one}", // ICC_IGRPEN1_EL1
            "isb",
            one = in(reg) 1u64,
            all = in(reg) 0xffu64,
        );
    }
    ALARM.store(
        (counter_frequency() * microseconds / 1_000_000).max(1),
        Relaxed,
    );
}

/// The emulator needs a moment until the timer that has run out becomes an interrupt.
fn wait_for_alarm_at_once() {
    if ALARM.load(Relaxed) != 1 {
        return;
    }
    let late = counter() + counter_frequency();
    let mut pending = 0u64;
    while pending & 0xc0 == 0 {
        assert!(counter() < late, "the timer gives no interrupt");
        // SAFETY: reads which interrupts are waiting.
        unsafe { asm!("mrs {}, isr_el1", out(reg) pending) };
    }
}

fn stop_alarm() {
    // SAFETY: the timer is off by default here, see `system_registers`.
    unsafe { asm!("msr cntv_ctl_el0, {}", "isb", in(reg) 2u64) };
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

/// As much as the first core has, since it can run the same tests.
const SECOND_STACK_SIZE: usize = 0x2_0000;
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
