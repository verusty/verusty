//! SMCs with a pattern in every register, and the check of what came back.
//!
//! Rules checked after every call (x0 to x3 hold results, everything else is preserved):
//! - x18 to x30, SP_EL1 and SP_EL0: preserved in every version of the calling convention.
//! - x4 to x17: preserved unless they hold results, since version 1.1. TF-A reports 1.5, and
//!   optee_smc.h returns results in a0 to a3 only and calls a4 to a7 preserved.
//! - z0 to z31, p0 to p15, FFR, FPCR, FPSR: all of them, not only the low halves of v8 to v15 that a C function
//!   preserves. Linux keeps user state in them during a call.
//! - the timers, the pointer authentication keys and some other system registers: see arch.rs.
//!
//! With FF-A x0 to x7 hold results, and x8 to x17 are preserved, since all answers are 32-bit ones.
//!
//! x1 to x3 may change. TF-A hands them and x0 on from BL32 in full, so an old value of the secure
//! world there is a leak. Of OP-TEE's changes only addresses in secure memory are judged, the rest is
//! recorded. Verusty sets every register without a meaning to zero, so there any other bit is an error.
use crate::arch::{self, After, Regs, SYSTEM_NAMES};
use crate::console::println;
use crate::tests::{meaningful_results, FFA, RPC_COMMAND, RPC_INTERRUPT, STAGE2, VERUSTY};
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

static CALLS: AtomicU32 = AtomicU32::new(0);
static VIOLATIONS: AtomicU32 = AtomicU32::new(0);
/// Bit n: xn came back different at least once.
static CHANGED: AtomicU32 = AtomicU32::new(0);

/// More notes than this say nothing new.
const MAX_NOTES: u32 = 20;

pub fn calls() -> u32 {
    CALLS.load(Relaxed)
}
pub fn violations() -> u32 {
    VIOLATIONS.load(Relaxed)
}
pub fn changed_ever() -> u32 {
    CHANGED.load(Relaxed)
}

pub struct Answer {
    pub before: Regs,
    pub after: Regs,
}

impl Answer {
    /// Result n of the 32-bit convention: only the low half counts.
    pub fn w(&self, n: usize) -> u32 {
        self.after.x[n] as u32
    }
    /// Bit n: xn differs from its value before the call.
    pub fn changed(&self) -> u32 {
        (0..31)
            .filter(|&n| self.after.x[n] != self.before.x[n])
            .fold(0, |m, n| m | 1 << n)
    }
}

/// Distinct for each register and call, so a value from an earlier call is recognised as well.
fn pattern(n: u32, call: u32) -> u64 {
    0xa500_0000_0000_0000 | (n as u64) << 48 | (call as u64) << 16 | 0x5a00 | n as u64
}

/// All memory of the secure world on this machine.
const SECURE: core::ops::Range<u64> = 0x0e00_0000..0x0f00_0000;

/// Whether one half of a value looks like an address in secure memory. For a whole value, the low half
/// is one. `known` says which halves we wrote ourselves: wherever they end up, they tell nothing.
pub fn leaks(value: u64, known: impl Fn(u32) -> bool) -> bool {
    [value as u32, (value >> 32) as u32]
        .iter()
        .any(|&half| SECURE.contains(&(half as u64)) && !known(half))
}

/// Whether TF-A hands this call to BL32. It answers the others itself.
pub fn reaches_bl32(fid: u64) -> bool {
    if FFA {
        // OP-TEE's calls are refused by TF-A then. Those of FF-A are not asked here, see `call_ffa`.
        return false;
    }
    let owner = fid >> 24 & 0x3f;
    let fast = fid & 1 << 31 != 0;
    (50..=63).contains(&owner) && !(fast && fid & 0xfe_0000 != 0)
}

/// Bit n: xn may hold a result, in its low half. The convention is the 32-bit one, so the upper half never does.
fn result_registers(fid: u64, w0: u32) -> u32 {
    // The ticket, if a call was suspended.
    let ticket = STAGE2 && fid & 1 << 31 == 0 && matches!(w0, RPC_INTERRUPT | RPC_COMMAND);
    ((1 << meaningful_results(fid)) - 1) | ((ticket as u32) << 3)
}

/// Calls `fid` with x1.. from `args`; all other registers hold patterns.
pub fn call(fid: u64, args: &[u64]) -> Answer {
    let answer = call_with(fid, args, 4);
    if VERUSTY && reaches_bl32(fid) {
        let after = &answer.after;
        for (n, x) in after.x.iter().enumerate().take(4) {
            let allowed = if result_registers(fid, after.x[0] as u32) & 1 << n != 0 {
                0xffff_ffff
            } else {
                0
            };
            if *x & !allowed != 0 {
                violation(
                    fid,
                    format_args!("leak, x{n} is {x:#x}, more than a result"),
                );
            }
        }
    }
    answer
}

/// The same for a call of FF-A, with x0 to x7. Each of them can come back with 32 bits of a result.
pub fn call_ffa(x: &[u64; 8]) -> Answer {
    let answer = call_with(x[0], &x[1..], 8);
    for (n, x) in answer.after.x.iter().enumerate().take(8) {
        // TF-A writes its own errors with all bits of the sign.
        let is_error = *x as i64 == *x as i32 as i64;
        if VERUSTY && *x >> 32 != 0 && !is_error {
            violation(
                answer.before.x[0],
                format_args!("leak, x{n} is {x:#x}, more than 32 bits"),
            );
        }
    }
    answer
}

/// The first `results` registers may come back with something new.
fn call_with(fid: u64, args: &[u64], results: usize) -> Answer {
    let call = CALLS.fetch_add(1, Relaxed);
    let mut before = Regs::ZERO;
    for (n, x) in before.x.iter_mut().enumerate() {
        *x = pattern(n as u32, call);
    }
    before.x[0] = fid;
    before.x[1..=args.len()].copy_from_slice(args);
    before.sp_el0 = pattern(31, call);
    // Rounding mode and sticky flags: writable, and harmless for a program without floats.
    before.fpcr = 0x00c0_0000;
    before.fpsr = 0x1f;

    let After {
        regs: after,
        z_changed,
        p_changed,
        ffr_changed,
        sp_kept,
        system_before,
        system,
    } = arch::smc(
        &before,
        |n| pattern(96 + n, call),
        // Distinct as well, and with bits in every byte.
        |n| (n as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ pattern(0, call),
    );
    let answer = Answer { before, after };
    let changed = answer.changed();
    CHANGED.fetch_or(changed, Relaxed);
    for (n, x) in after.x.iter().enumerate().skip(results) {
        if changed & 1 << n != 0 {
            violation(fid, format_args!("x{n} is {x:#x}"));
        }
    }
    for (n, x) in after.x.iter().enumerate().take(results) {
        let ours = |half| {
            let mut x = before.x.iter();
            x.any(|&b| b as u32 == half || (b >> 32) as u32 == half)
        };
        if leaks(*x, ours) {
            violation(fid, format_args!("leak, x{n} is {x:#x}, a secure address"));
        }
    }
    if !sp_kept {
        violation(fid, format_args!("SP changed"));
    }
    if after.sp_el0 != before.sp_el0 {
        violation(fid, format_args!("SP_EL0 is {:#x}", after.sp_el0));
    }
    if z_changed != 0 || p_changed != 0 || ffr_changed {
        violation(
            fid,
            format_args!("changed: z registers {z_changed:#x}, p registers {p_changed:#x}, FFR {ffr_changed}"),
        );
    }
    if (after.fpcr, after.fpsr) != (before.fpcr, before.fpsr) {
        violation(
            fid,
            format_args!("FPCR {:#x} FPSR {:#x}", after.fpcr, after.fpsr),
        );
    }
    for (n, name) in SYSTEM_NAMES.iter().enumerate() {
        if system[n] != system_before[n] {
            violation(
                fid,
                format_args!("{name} is {:#x}, was {:#x}", system[n], system_before[n]),
            );
        }
    }
    answer
}

/// Something that no answer may do. The test that is running fails.
pub fn violation(fid: u64, what: core::fmt::Arguments) {
    if VIOLATIONS.fetch_add(1, Relaxed) < MAX_NOTES {
        println!("nwtest: note SMC {fid:#x} broke a rule: {what}");
    }
}
