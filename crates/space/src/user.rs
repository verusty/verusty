//! What goes in and out of S-EL0. TA.md, section 5, has the registers.
use vstd::prelude::*;

verus! {

/// All registers of S-EL0. The assembly saves and loads them in this order, 816 bytes.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
pub struct Frame {
    pub x: [u64; 31],
    pub sp: u64,
    pub pc: u64,
    pub pstate: u64,
    /// TPIDR_EL0.
    pub thread: u64,
    pub fpcr: u64,
    pub fpsr: u64,
    pub unused: u64,
    /// v0 to v31, the low half of each first.
    pub v: [u64; 64],
}

/// What S-EL0 may have in SPSR_EL1: NZCV, TCO, DIT, SSBS and BTYPE. All else is 0: EL0 in AArch64, nothing masked, no
/// single step, no illegal state.
pub const USER_BITS: u64 = 0xf300_1c00;

pub open spec fn is_user(pstate: u64) -> bool {
    pstate & !USER_BITS == 0
}

/// What these bits mean for the processor, with the numbers of the architecture. A TA can neither mask an interrupt (D, A, I
/// and F) nor leave EL0 in AArch64 (M). Nor does it step (SS), or stop at once for an illegal state (IL).
pub proof fn user_state_masks_nothing(pstate: u64)
    requires
        is_user(pstate),
    ensures
        pstate & 0x3c0 == 0,
        pstate & 0x1f == 0,
        pstate & 0x30_0000 == 0,
{
    assert(pstate & !0xf300_1c00u64 == 0 ==> pstate & 0x3c0 == 0 && pstate & 0x1f == 0 && pstate & 0x30_0000 == 0) by (bit_vector);
}

/// The frame that is kept, whatever the glue brought. So nobody has to promise anything about it.
pub open spec fn cleaned(f: Frame) -> Frame {
    Frame { pstate: f.pstate & USER_BITS, ..f }
}

pub proof fn cleaned_is_user(f: Frame)
    ensures
        is_user(cleaned(f).pstate),
        is_user(f.pstate) ==> cleaned(f) == f,
{
    let p = f.pstate;
    assert((p & 0xf300_1c00u64) & !0xf300_1c00u64 == 0) by (bit_vector);
    assert(p & !0xf300_1c00u64 == 0 ==> p & 0xf300_1c00u64 == p) by (bit_vector);
}

/// Why S-EL0 stopped. The glue handles secure interrupts by itself.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Trap {
    /// ESR_EL1. A system call if its class is 0x15, whatever number the `svc` has. Else a crash.
    Synchronous { esr: u64 },
    /// An interrupt of Linux. Nobody has touched the GIC.
    Foreign,
}

pub open spec fn is_system_call(esr: u64) -> bool {
    (esr >> 26) & 0x3f == 0x15
}

/// The number of the system call, in x8.
pub const FINISH: u64 = 0;
pub const PANIC: u64 = 1;
pub const LOG: u64 = 2;
pub const CALL_SERVICE: u64 = 3;

/// The longest text of one `log`.
pub const LOG_BYTES: u64 = 256;

/// x0 when a program is entered. The first five are for a TA.
pub const ENTER_CREATE: u64 = 0;
pub const ENTER_OPEN: u64 = 1;
pub const ENTER_INVOKE: u64 = 2;
pub const ENTER_CLOSE: u64 = 3;
pub const ENTER_DESTROY: u64 = 4;
pub const ENTER_SERVE: u64 = 5;

/// A program has just started: nothing in any register but these words, from x0 on.
pub open spec fn fresh(f: Frame, pc: int, sp: int, words: Seq<u64>) -> bool {
    &&& f.pc == pc && f.sp == sp && f.pstate == 0 && f.thread == 0 && f.fpcr == 0 && f.fpsr == 0 && f.unused == 0
    &&& forall|i: int| 0 <= i < 31 ==> #[trigger] f.x@[i] == if i < words.len() { words[i] } else { 0 }
    &&& forall|i: int| 0 <= i < 64 ==> #[trigger] f.v@[i] == 0
}

/// `f` after a system call: x0 and what follows it are `words`, all else is as it was.
pub open spec fn answered(f: Frame, g: Frame, words: Seq<u64>) -> bool {
    &&& g == Frame { x: g.x, ..f }
    &&& forall|i: int| 0 <= i < 31 ==> #[trigger] g.x@[i] == if i < words.len() { words[i] } else { f.x@[i] }
}

} // verus!
