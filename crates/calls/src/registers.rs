//! What a program finds in its registers, and what becomes of those with which it stops.
use crate::calls::*;
#[cfg(verus_only)]
use crate::rules::*;
use verusty_space::spaces::*;
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

pub fn clean(f: &Frame) -> (r: Frame)
    ensures
        r == cleaned(*f),
        is_user(r.pstate),
{
    proof {
        cleaned_is_user(*f);
    }
    Frame { pstate: f.pstate & USER_BITS, ..*f }
}

pub fn is_call(esr: u64) -> (r: bool)
    ensures
        r == is_system_call(esr),
{
    (esr >> 26) & 0x3f == 0x15
}

/// The low half. A result has 32 bits.
pub fn low(x: u64) -> (r: u32)
    ensures
        r == x as u32,
{
    assert(x % 0x1_0000_0000 == x as u32) by (bit_vector);
    (x % 0x1_0000_0000) as u32
}

/// Whether the program lies in the image, and fits into its space. The build has checked the same.
pub fn program_fits(p: &Program, image: (u64, u64)) -> (r: bool)
    ensures
        r == p.fits(image),
{
    let most = REGION_PAGES;
    if p.code > most || p.constants > most || p.data > most || p.zero > most || p.stack > most {
        return false;
    }
    let pages = p.code + p.constants + p.data;
    if 2 + pages + p.zero + p.stack > most || p.stack == 0 {
        return false;
    }
    proof {
        assert(p.in_image() * PAGE <= 512 * 4096) by (nonlinear_arith)
            requires
                p.in_image() <= 512,
                PAGE == 4096,
        ;
    }
    p.image % PAGE == 0 && image.0 <= p.image && p.image <= image.1 && image.1 - p.image >= pages as u64 * PAGE && p.entry % 4 == 0
        && USER + PAGE <= p.entry && p.entry < USER + (1 + p.code as u64) * PAGE
}

pub fn param(q: &Request, i: usize) -> (r: Param)
    requires
        i < PARAMS,
    ensures
        r == q.param(i as int),
{
    match q {
        Request::Open { params, .. } => params[i],
        Request::Invoke { params, .. } => params[i],
        Request::Close { .. } => Param::None,
    }
}

fn type_number(p: &Param) -> (r: u64)
    ensures
        r == type_of(*p),
        r < 8,
{
    match *p {
        Param::None => 0,
        Param::Value { input, output, .. } => (if input { 1 } else { 0 }) + if output { 2 } else { 0 },
        Param::Memory { input, output, .. } => 4 + (if input { 1 } else { 0 }) + if output { 2 } else { 0 },
        Param::Null { input, output } => 4 + (if input { 1 } else { 0 }) + if output { 2 } else { 0 },
    }
}

fn types(q: &Request) -> (r: u64)
    ensures
        r == types_of(*q),
{
    let (a, b, c, d) = (param(q, 0), param(q, 1), param(q, 2), param(q, 3));
    type_number(&a) + 0x10 * type_number(&b) + 0x100 * type_number(&c) + 0x1000 * type_number(&d)
}

/// The two words of a parameter.
fn words(q: &Request, i: usize) -> (r: (u64, u64))
    requires
        i < PARAMS,
    ensures
        r == words_of(*q, i as int),
{
    match param(q, i) {
        Param::None | Param::Null { .. } => (0, 0),
        Param::Value { a, b, .. } => (a, b),
        Param::Memory { offset, size, .. } => (USER + (i as u64 + 1) * REGION + offset % PAGE, size),
    }
}

/// `entry_words` without the state: `word` is the word of the session.
pub open spec fn words_with(q: Request, entry: u64, word: u64) -> Seq<u64> {
    let command = if entry == ENTER_INVOKE { q->Invoke_command as u64 } else { 0 };
    if entry == ENTER_OPEN || entry == ENTER_INVOKE {
        seq![entry, word, command, types_of(q) as u64] + Seq::new(8, |k: int| if k % 2 == 0 { words_of(q, k / 2).0 } else { words_of(q, k / 2).1 })
    } else {
        seq![entry, word]
    }
}

/// All registers of a program that starts. What the last program left there is gone.
fn start(pc: u64, sp: u64, x: [u64; 31]) -> (f: Frame)
    ensures
        f.pstate == 0,
        forall|words: Seq<u64>| (forall|i: int| 0 <= i < 31 ==> #[trigger] x@[i] == if i < words.len() { words[i] } else { 0 }) ==> #[trigger] fresh(f, pc as int, sp as int, words),
{
    Frame { x, sp, pc, pstate: 0, thread: 0, fpcr: 0, fpsr: 0, unused: 0, v: [0; 64] }
}

/// The address after the stack.
fn top(p: &Program, Ghost(image): Ghost<(u64, u64)>) -> (r: u64)
    requires
        p.fits(image),
    ensures
        r == p.top(),
{
    USER + (2 + p.code + p.constants + p.data + p.zero + p.stack) as u64 * PAGE
}

/// The TA is entered.
pub fn enter_frame(p: &Program, image: Ghost<(u64, u64)>, q: &Request, entry: u64, word: u64) -> (f: Frame)
    requires
        p.fits(image@),
        entry == ENTER_INVOKE ==> q is Invoke,
    ensures
        fresh(f, p.entry as int, p.top(), words_with(*q, entry, word)),
        is_user(f.pstate),
{
    let mut x = [0u64; 31];
    x[0] = entry;
    x[1] = word;
    if entry == ENTER_OPEN || entry == ENTER_INVOKE {
        if entry == ENTER_INVOKE {
            if let Request::Invoke { command, .. } = q {
                x[2] = *command as u64;
            }
        }
        x[3] = types(q);
        let (a, b, c, d) = (words(q, 0), words(q, 1), words(q, 2), words(q, 3));
        x[4] = a.0;
        x[5] = a.1;
        x[6] = b.0;
        x[7] = b.1;
        x[8] = c.0;
        x[9] = c.1;
        x[10] = d.0;
        x[11] = d.1;
    }
    assert(0u64 & !USER_BITS == 0) by (bit_vector);
    start(p.entry, top(p, image), x)
}

/// The service is entered, with words and lengths from `f`, the registers of the TA.
pub fn serve_frame(p: &Program, image: Ghost<(u64, u64)>, f: &Frame) -> (g: Frame)
    requires
        p.fits(image@),
        p.zero >= 2,
    ensures
        fresh(g, p.entry as int, p.top(), service_words(*p, *f)),
        is_user(g.pstate),
{
    let first = USER + (1 + p.code + p.constants + p.data) as u64 * PAGE;
    let mut x = [0u64; 31];
    x[0] = ENTER_SERVE;
    x[1] = f.x[0];
    x[2] = f.x[1];
    x[3] = f.x[2];
    x[4] = f.x[3];
    x[5] = first;
    x[6] = f.x[5];
    x[7] = first + PAGE;
    x[8] = f.x[7];
    assert(0u64 & !USER_BITS == 0) by (bit_vector);
    start(p.entry, top(p, image), x)
}

/// `f` after a system call with only a result.
pub fn result_frame(f: &Frame, r: u32) -> (g: Frame)
    ensures
        answered(*f, g, seq![r as u64]),
        g.pstate == f.pstate,
{
    let mut g = *f;
    g.x[0] = r as u64;
    g
}

/// The service has finished with registers `s`, and the TA, which stopped with `f`, goes on.
pub fn served_frame(f: &Frame, s: &Frame) -> (g: Frame)
    ensures
        answered(*f, g, seq![SUCCESS as u64, s.x@[0], s.x@[1], s.x@[2], s.x@[3], s.x@[4]]),
        g.pstate == f.pstate,
{
    let mut g = *f;
    g.x[0] = SUCCESS as u64;
    g.x[1] = s.x[0];
    g.x[2] = s.x[1];
    g.x[3] = s.x[2];
    g.x[4] = s.x[3];
    g.x[5] = s.x[4];
    g
}

fn output(q: &Request, x: &[u64; 31], i: usize) -> (r: Option<(u64, u64)>)
    requires
        i < PARAMS,
    ensures
        r == out_of(*q, x@, i as int),
{
    match param(q, i) {
        Param::None => None,
        Param::Value { output, .. } => if output { Some((x[10 + 2 * i], x[11 + 2 * i])) } else { None },
        Param::Memory { output, .. } => if output { Some((x[11 + 2 * i], 0)) } else { None },
        Param::Null { output, .. } => if output { Some((x[11 + 2 * i], 0)) } else { None },
    }
}

/// An answer without anything from the TA.
pub fn plain(code: u32) -> (r: Reply)
    ensures
        forall|q: Request, h: u32| r == #[trigger] reply_of(q, End::Kernel { code }, h),
        forall|q: Request, h: u32| code == TARGET_DEAD ==> r == #[trigger] reply_of(q, End::Crashed, h),
{
    Reply { ret: code, origin: ORIGIN_TEE, session: 0, out: [None, None, None, None] }
}

pub fn not_created(code: u32) -> (r: Reply)
    ensures
        forall|q: Request, h: u32| r == #[trigger] reply_of(q, End::NotCreated { code }, h),
{
    Reply { ret: code, origin: ORIGIN_TA, session: 0, out: [None, None, None, None] }
}

pub fn said(q: &Request, x: &[u64; 31], handle: u32) -> (r: Reply)
    ensures
        r == reply_of(*q, End::Said { x: x@ }, handle),
{
    if let Request::Close { .. } = q {
        // A TA cannot refuse to close.
        let r = plain(SUCCESS);
        assert(r == reply_of(*q, End::Kernel { code: SUCCESS }, handle));
        return r;
    }
    Reply { ret: low(x[0]), origin: ORIGIN_TA, session: handle, out: [output(q, x, 0), output(q, x, 1), output(q, x, 2), output(q, x, 3)] }
}

} // verus!
