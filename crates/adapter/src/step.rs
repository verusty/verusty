//! What each step does: an SMC of Linux, `enters`, and a stop of S-EL0, `trapped`. And what follows from it.
//!
//! `serve` is proven to do this for all registers and frames, on every core, whatever `Glue::read` returns. Between two
//! steps the lock is free, and `between_steps` holds.
#[cfg(verus_only)]
use crate::asks::*;
#[cfg(verus_only)]
use crate::machine::*;
#[cfg(verus_only)]
use crate::message::*;
use crate::outcome::Known;
#[cfg(verus_only)]
use crate::outcome::*;
use crate::registry::Place;
#[cfg(verus_only)]
use crate::registry::*;
#[cfg(verus_only)]
use crate::smc::*;
use verusty_calls::calls::{Calls, Reply};
#[cfg(verus_only)]
use verusty_calls::calls::{Request, *};
#[cfg(verus_only)]
use verusty_calls::rules::*;
#[cfg(verus_only)]
use verusty_core::invariant::inv;
use verusty_core::model::State;
#[cfg(verus_only)]
use verusty_core::model::{index_of, number, Kind, Phase, Reason, Run, Thread};
#[cfg(verus_only)]
use verusty_space::hardware::Done;
#[cfg(verus_only)]
use verusty_space::spaces::*;
#[cfg(verus_only)]
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

pub const TEE_ERROR_NOT_SUPPORTED: u32 = 0xffff_000a;
pub const TEE_ERROR_BUSY: u32 = 0xffff_000d;
pub const RETURN_RPC_FOREIGN_INTR: u32 = 0xffff_0004;
pub const RETURN_RPC_CMD: u32 = 0xffff_0005;
pub const RPC_CMD_NOTIFICATION: u32 = 4;

pub enum Next {
    /// To Linux, with these in w0 to w3. Load Linux's registers first.
    Return([u32; 4]),
    /// To S-EL0 with the frame, and with this in TTBR0_EL1. Then `trap`.
    User { ttbr: u64 },
}

/// What is kept of a call while it is away. In the code this is an array with one entry for each thread.
pub ghost struct Pending {
    pub place: Place,
    /// The registration in which the message lies.
    pub own: Option<int>,
    /// Our copy of the message, all that we ever read of it.
    pub copied: Seq<u64>,
}

pub ghost struct Kernel {
    pub known: Known,
    pub threads: State,
    pub calls: Calls,
    pub pending: Seq<Option<Pending>>,
}

/// True whenever the lock is free. This takes the place of `turn::idle`.
pub open spec fn between_steps(a: Kernel) -> bool {
    let s = a.threads;
    &&& a.known.sound() && a.known.all.len() == MEMORIES
    &&& inv(s) && fits(s, a.calls)
    &&& a.pending.len() == THREADS
    &&& forall|o: int| 0 <= o < MEMORIES ==> match #[trigger] a.known.all[o] {
        Some(m) => s.objs[o].phase == Phase::Live && m.handle == number(o, s.objs[o].serial),
        None => s.objs[o].phase == Phase::Free,
    }
    &&& forall|u: int| 0 <= u < THREADS ==> #[trigger] call_fits(a, u)
}

pub open spec fn call_fits(a: Kernel, u: int) -> bool {
    match a.calls.work[u] {
        None => a.pending[u] is None && a.threads.threads[u].run == Run::Free,
        Some(w) => a.pending[u] matches Some(p) && {
            &&& a.known.ram.normal(p.place.page) && p.place.offset % 8 == 0 && p.place.offset + p.place.room <= PAGE
            &&& p.copied.len() == copy_words(p.place.room as int)
            &&& high(p.copied[3]) <= USED_PARAMS
            // There is room for the message of an RPC.
            &&& message_size(high(p.copied[3])) + message_size(RPC_PARAMS) <= p.place.room
            // Exactly this memory is pinned: that of the message and of the parameters.
            &&& forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] a.threads.threads[u].pins[o] <==> p.own == Some(o) || names_memory(w.request, o))
            &&& forall|i: int| 0 <= i < PARAMS ==> (#[trigger] w.request.param(i) matches Param::Memory { obj, .. } ==> a.known.all[obj as int]
                matches Some(m) && m.pages == w.pages[i])
            // It runs exactly if it is at S-EL0, and is suspended for the reason that its stage gives.
            &&& match w.stage {
                Stage::Inside { stopped: None, .. } => a.threads.threads[u].run is Running,
                Stage::Inside { .. } => a.threads.threads[u].run == Run::Suspended(Reason::Interrupt),
                _ => a.threads.threads[u].run matches Run::Suspended(Reason::Rpc(_)),
            }
        },
    }
}

pub open spec fn names_memory(q: Request, o: int) -> bool {
    exists|i: int| 0 <= i < PARAMS && (#[trigger] q.param(i) matches Param::Memory { obj, .. } && obj == o)
}

/// The thread of core `core` is at S-EL0.
pub open spec fn in_user(a: Kernel, core: usize) -> bool {
    core < CORES && a.threads.cores[core as int] is Some
}

// ---- The one place through which all leaves that Linux gets

/// All that a step can release. There is no other way: `leaves` makes the registers and the words from this, from the
/// copy of Linux's own message, and from the ticket.
pub ghost enum Released {
    Interrupted,
    /// Please wait until the number of this thread is sent, and please send that of this one.
    WaitFor { thread: int },
    Wake { thread: int },
    Answer { reply: Reply },
}

pub open spec fn released(todo: Todo, thread: int) -> Option<Released> {
    match todo {
        Todo::Run { .. } => None,
        Todo::Interrupted => Some(Released::Interrupted),
        Todo::Wait => Some(Released::WaitFor { thread }),
        Todo::Wake { thread: u } => Some(Released::Wake { thread: u as int }),
        Todo::Finish(reply) => Some(Released::Answer { reply }),
    }
}

pub open spec fn registers(r: Released, ticket: u32) -> Seq<u32> {
    match r {
        Released::Interrupted => seq![RETURN_RPC_FOREIGN_INTR, 0, 0, ticket],
        Released::WaitFor { .. } | Released::Wake { .. } => seq![RETURN_RPC_CMD, 0, 0, ticket],
        Released::Answer { .. } => code(RETURN_OK),
    }
}

/// The message of an RPC: command 4 with one value: 0 to wait or 1 to send, the key, no time limit. The key is the
/// number of a thread and 1.
pub open spec fn rpc_words(send: bool, thread: int) -> Seq<u64> {
    seq![RPC_CMD_NOTIFICATION as u64, 0, 0, pair(0, 1), 1, if send { 1 } else { 0 }, (thread + 1) as u64, 0]
}

/// The answer from word 1 of the message to its end, in one write. All that is not named here is as Linux sent it.
pub open spec fn reply_words(w: Seq<u64>, r: Reply) -> Seq<u64> {
    let header = seq![
        pair(if low(w[0]) == CMD_OPEN_SESSION { r.session } else { low(w[1]) }, high(w[1])),
        pair(low(w[2]), r.ret),
        pair(r.origin, high(w[3])),
    ];
    header + Seq::new(4 * high(w[3]) as nat, |j: int| reply_word(w, r, j / 4, j % 4))
}

/// Word `n` of parameter `i` of the message.
pub open spec fn reply_word(w: Seq<u64>, r: Reply, i: int, n: int) -> u64 {
    let p = i - skipped(w);
    let kind = w[4 + 4 * i] % 0x100;
    let old = w[4 + 4 * i + n];
    if 0 <= p < PARAMS && r.out@[p] is Some {
        let (a, b) = r.out@[p]->0;
        // Both values, or the size, which is the second of the three words.
        if kind < 4 && n == 1 { a } else if kind < 4 && n == 2 { b } else if kind >= 4 && n == 2 { a } else { old }
    } else {
        old
    }
}

pub open spec fn writes(p: Pending, r: Released) -> Seq<Moved> {
    let at = |offset: int, words: Seq<u64>| seq![Moved::Write { page: p.place.page, offset: p.place.offset + offset, words }];
    match r {
        Released::Interrupted => Seq::empty(),
        Released::WaitFor { thread } => at(message_size(high(p.copied[3])), rpc_words(false, thread)),
        Released::Wake { thread } => at(message_size(high(p.copied[3])), rpc_words(true, thread)),
        Released::Answer { reply } => at(8, reply_words(p.copied, reply)),
    }
}

/// The end of every step of a thread that has a call, from `b`, where the calls are done with it, to `z`. What it
/// writes is `m`.
pub open spec fn leaves(b: Kernel, core: usize, p: Pending, todo: Todo, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces) -> bool {
    let thread = b.threads.cores[core as int]->0 as int;
    let old = b.threads.threads[thread];
    match released(todo, thread) {
        None => {
            &&& todo matches Todo::Run { space } && next matches Next::User { ttbr } && ttbr == spaces.root_at(space as int) + asid(space as int)
                * 0x1_0000_0000_0000
            &&& m.len() == 0
            &&& z == Kernel { pending: b.pending.update(thread, Some(p)), ..b }
        },
        Some(r) => {
            &&& next matches Next::Return(w) && w@ == registers(r, number(thread, old.serial) as u32)
            &&& m == writes(p, r)
            &&& z.known == b.known && z.calls == b.calls
            &&& z.threads.objs == b.threads.objs && z.threads.cores == b.threads.cores.update(core as int, None)
            &&& if r is Answer {
                &&& z.pending == b.pending.update(thread, None)
                &&& z.threads.threads == b.threads.threads.update(thread, Thread { run: Run::Free, pins: Seq::new(OBJECTS as nat, |o: int| false), ..old })
            } else {
                &&& z.pending == b.pending.update(thread, Some(p))
                &&& z.threads.threads == b.threads.threads.update(
                    thread,
                    Thread { run: Run::Suspended(if r is Interrupted { Reason::Interrupt } else { Reason::Rpc(RPC_CMD_NOTIFICATION) }), ..old },
                )
            }
        },
    }
}

// ---- The steps

/// `b` is `a` with thread `u` on core `core`, which has pinned `pins`.
pub open spec fn starts(a: Kernel, core: usize, u: int, pins: Seq<bool>, b: State) -> bool {
    &&& 0 <= u < THREADS && a.threads.threads[u].run == Run::Free
    &&& b == State {
        cores: a.threads.cores.update(core as int, Some(u as usize)),
        threads: a.threads.threads.update(u, Thread { run: Run::Running(core), pins, ..a.threads.threads[u] }),
        ..a.threads
    }
}

/// The message of an RPC follows the message.
pub open spec fn has_rpc_room(x: [u64; 8]) -> bool {
    low(x[0]) != CALL_WITH_ARG
}

/// A new call to a TA. `m` is one copy of the message and what `leaves` writes.
pub open spec fn new_call(
    a: Kernel,
    core: usize,
    x: [u64; 8],
    q: Request,
    pages: Seq<Seq<u64>>,
    f: Frame,
    z: Kernel,
    m: Seq<Moved>,
    next: Next,
    spaces: Spaces,
) -> bool {
    let p = Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() };
    let pins = Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (p.own == Some(o) || names_memory(q, o)));
    exists|u: int, t: State, todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] starts(a, core, u, pins, t)
            &&& #[trigger] begins(t, a.calls, u, q, pages, has_rpc_room(x), todo, f, t2, v2)
            &&& only_its_own(t, a.calls, t2, v2, u)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m.skip(1), next, spaces)
        }
}

/// `a.threads` with thread `u` on core `core` again. Its old ticket no longer counts.
pub open spec fn taken_up(a: Kernel, core: usize, u: int) -> State {
    let old = a.threads.threads[u];
    State {
        cores: a.threads.cores.update(core as int, Some(u as usize)),
        threads: a.threads.threads.update(u, Thread { run: Run::Running(core), serial: old.serial + 1, ..old }),
        ..a.threads
    }
}

/// The calls go on with thread `u`, to `t2` and `v2`.
pub open spec fn resumes(a: Kernel, core: usize, u: int, f: Frame, todo: Todo, t2: State, v2: Calls) -> bool {
    let t = taken_up(a, core, u);
    goes_on(t, a.calls, u, todo, f, t2, v2) && only_its_own(t, a.calls, t2, v2, u)
}

/// Linux resumes a call. Of what it brings, only the ticket in w3 counts.
pub open spec fn resumed(a: Kernel, core: usize, u: int, f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces) -> bool {
    exists|todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] resumes(a, core, u, f, todo, t2, v2)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, a.pending[u]->0, todo, z, m, next, spaces)
        }
}

pub open spec fn has_free_thread(a: Kernel) -> bool {
    exists|u: int| 0 <= u < THREADS && #[trigger] a.threads.threads[u].run == Run::Free
}

/// Somebody has pinned the memory with this cookie.
pub open spec fn in_use(a: Kernel, cookie: u64) -> bool {
    named(a.known.all, cookie) matches Some(o) && is_pinned(a.threads, o)
}

/// The message is for a TA, and not refused by its size.
pub open spec fn is_for_ta(k: Known, x: [u64; 8], m: Seq<Moved>) -> bool {
    request_of(k, x, m) is ForTa
}

/// Some thread uses this memory.
pub open spec fn is_pinned(s: State, o: int) -> bool {
    exists|u: int| 0 <= u < THREADS && #[trigger] s.threads[u].pins[o]
}

/// The request would end memory that another call uses. Memory in which the message itself lies is refused before.
pub open spec fn is_busy(a: Kernel, own: Option<int>, q: crate::message::Request) -> bool {
    match q {
        crate::message::Request::Register { cookie, .. } | crate::message::Request::Unregister { cookie } => in_use(a, cookie) && named(
            a.known.all,
            cookie,
        ) != own,
        _ => false,
    }
}

/// `settles`, but memory in use stays.
pub open spec fn settles_or_busy(a: Kernel, own: Option<int>, q: crate::message::Request, lists: Seq<Moved>, z: Known, ret: u32) -> bool {
    if is_busy(a, own, q) {
        ret == TEE_ERROR_BUSY && lists.len() == 0 && z == a.known
    } else {
        settles(a.known, own, q, lists, z, ret)
    }
}

/// A yielding SMC. Compare `outcome::does`, which still says what happens to all that is not for a TA.
pub open spec fn enters(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces) -> bool {
    let k = a.known;
    let function = low(x[0]);
    let only = |w0: u32| next matches Next::Return(r) && r@ == code(w0) && z == a;
    if !k.started || !takes_message(function) && function != RETURN_FROM_RPC {
        only(RETURN_UNKNOWN_FUNCTION) && m.len() == 0
    } else if function == RETURN_FROM_RPC {
        let ticket = low(x[3]);
        if in_user(a, core) || core >= CORES {
            only(RETURN_EBUSY) && m.len() == 0
        } else if !a.threads.ticket_fits(ticket) {
            only(RETURN_ERESUME) && m.len() == 0
        } else {
            resumed(a, core, index_of(ticket), f, z, m, next, spaces)
        }
    } else if message_place(k, x) is None {
        only(RETURN_EBADADDR) && m.len() == 0
    } else if in_user(a, core) || core >= CORES {
        only(RETURN_EBUSY) && m.len() == 0
    } else if !has_free_thread(a) {
        only(RETURN_ETHREAD_LIMIT) && m.len() == 0
    } else {
        let p = message_place(k, x)->0;
        &&& reads_message(p, m)
        &&& if is_for_ta(k, x, m) {
            exists|q: Asked| #[trigger] asks(k, m[0].words(), q) && match q {
                Asked::Answer { ret } => {
                    &&& next matches Next::Return(r) && r@ == code(RETURN_OK) && z == a
                    &&& m == seq![m[0], Moved::Write { page: p.page, offset: p.offset + 8, words: answer_words(m[0].words(), ret) }]
                },
                Asked::Call { request, pages } => new_call(a, core, x, request, pages, f, z, m, next, spaces),
            }
        } else {
            &&& next matches Next::Return(r) && if is_busy(a, own_memory(k, x), request_of(k, x, m)) {
                refused_as_busy(a, p, z, m, r@)
            } else {
                does(k, x, z.known, m, r@)
            }
            // Of the table, only objects of memory can have changed. So the tickets of other calls stay good.
            &&& z.calls == a.calls && z.pending == a.pending
            &&& z.threads.cores == a.threads.cores && z.threads.threads == a.threads.threads
        }
    }
}

/// Memory in use stays. Linux may ask again. Its driver never gets here: it keeps a reference during each call.
pub open spec fn refused_as_busy(a: Kernel, p: Place, z: Kernel, m: Seq<Moved>, r: Seq<u32>) -> bool {
    &&& r == code(RETURN_OK) && z == a
    &&& m == seq![m[0], Moved::Write { page: p.page, offset: p.offset + 8, words: answer_words(m[0].words(), TEE_ERROR_BUSY) }]
}

/// S-EL0 stopped on core `core` with frame `f`, and goes on with `g`, if it does.
pub open spec fn trapped(
    a: Kernel,
    core: usize,
    trap: Trap,
    f: Frame,
    g: Frame,
    z: Kernel,
    m: Seq<Moved>,
    done: Seq<Done>,
    next: Next,
    spaces: Spaces,
) -> bool {
    let u = a.threads.cores[core as int]->0 as int;
    exists|todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] traps(a.threads, a.calls, u, trap, f, todo, g, t2, v2, done)
            &&& only_its_own(a.threads, a.calls, t2, v2, u)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, a.pending[u]->0, todo, z, m, next, spaces)
        }
}

/// What does not depend on the kind of step.
pub open spec fn step_keeps(a: Kernel, z: Kernel, core: usize, next: Next, f: Frame, before: Seq<Done>, now: Seq<Done>) -> bool {
    &&& z.known.started ==> between_steps(z) && free_pages_are_clear(z.calls.world, now)
    &&& before.is_prefix_of(now)
    &&& flushed_after_removal(a.calls.world, z.calls.world, now.skip(before.len() as int))
    &&& z.calls.world.placed_as(a.calls.world)
    &&& cleared_when_freed(a.calls.world, z.calls.world, now.skip(before.len() as int))
    &&& memory_stays(a.calls.world, z.calls.world, now.skip(before.len() as int))
    &&& starts_fresh(a.threads, a.calls, z.threads, z.calls, before, now)
    &&& next is User ==> in_user(z, core) && is_user(f.pstate) && z.known.started
    &&& next is Return ==> core < CORES ==> (z.threads.cores[core as int] is None || z == a)
    // Other cores go on as they were.
    &&& forall|c: usize| c < CORES && c != core ==> #[trigger] z.threads.cores[c as int] == a.threads.cores[c as int]
}

pub open spec fn added_log(a: Seq<Done>, b: Seq<Done>) -> Seq<Done> {
    b.skip(a.len() as int)
}

// ---- What follows

/// An interrupt gives Linux one ticket and nothing else: no word in memory, and three constants.
pub proof fn interrupt_releases_a_ticket(b: Kernel, core: usize, p: Pending, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        leaves(b, core, p, Todo::Interrupted, z, m, next, spaces),
    ensures
        m.len() == 0,
        next matches Next::Return(w) && w@[0] == RETURN_RPC_FOREIGN_INTR && w@[1] == 0 && w@[2] == 0,
{
}

/// A crash tells Linux that the TA is dead and nothing else: not where, nor why, and no word of the TA.
pub proof fn crash_releases_one_code(q: Request, w: Seq<u64>, n: int)
    requires
        w.len() >= 4 + 4 * high(w[3]),
        0 <= n < 4 * high(w[3]),
    ensures
        reply_words(w, reply_of(q, End::Crashed, 0))[3 + n] == w[4 + n],
        reply_words(w, reply_of(q, End::Crashed, 0))[1] == pair(low(w[2]), TARGET_DEAD),
{
}

/// The message of an RPC and the answer stay inside the message that Linux gave us, and in one page.
pub proof fn writes_stay_inside(a: Kernel, u: int, r: Released)
    requires
        between_steps(a),
        0 <= u < THREADS,
        a.pending[u] is Some,
    ensures
        a.known.ram.normal(a.pending[u]->0.place.page),
        forall|i: int| 0 <= i < writes(a.pending[u]->0, r).len() ==> (#[trigger] writes(a.pending[u]->0, r)[i] matches Moved::Write { page, offset, words }
            && page == a.pending[u]->0.place.page && a.pending[u]->0.place.offset <= offset && offset + 8 * words.len() <= a.pending[u]->0.place.offset
            + a.pending[u]->0.place.room),
{
    assert(call_fits(a, u));
}

} // verus!
