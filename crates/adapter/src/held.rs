//! What follows for a message by FF-A, and for the memory that the endpoint has. Only for proofs.
//!
//! The middle of a message is a step as by SMC, `message_is_a_step`. So what `facts` proves of steps holds here as well.
use crate::asks::*;
use crate::config::*;
use crate::facts::*;
use crate::ffa::*;
use crate::lend::*;
use crate::message::*;
use crate::outcome::*;
use crate::promise::*;
use crate::registry::*;
use crate::smc::*;
use crate::step::*;
use verusty_calls::calls::{Param, PARAMS};
use verusty_calls::rules::*;
use verusty_core::invariant::inv;
use verusty_core::model::*;
use verusty_space::spaces::Spaces;
use verusty_space::user::*;
use verusty_space::world::{Memory, Reach};
use vstd::prelude::*;

verus! {

/// The step in the middle of a message.
pub ghost struct Middle {
    /// Before it, with the shares of the message.
    pub b: Kernel,
    pub c: Kernel,
    /// The registers of the same call by SMC.
    pub x: [u64; 8],
    /// What was moved before the step, and in it.
    pub n: Seq<Moved>,
    pub m: Seq<Moved>,
}

/// Between its shares a message is one step as by SMC, from a state in which all theorems about steps hold. Calls, sessions and
/// threads are at first as `a` has them, and in the end as the step left them.
pub proof fn message_is_a_step(a: Kernel, sure: Sure, core: usize, id: u64, at: u32, f: Frame, z: Kernel, moved: Seq<Moved>, r: Next, spaces: Spaces) -> (t: Middle)
    requires
        messaged(a, sure, core, id, at, f, z, moved, r, spaces),
    ensures
        in_three(a, sure, t.b, t.c, z, core, id, at, f, t.n, t.m, r, spaces),
        moved == t.n + t.m,
        between_steps(t.b),
        only_memory(a, t.b),
        enters(t.b, core, t.x, f, t.c, t.m, r, spaces),
        only_memory(t.c, z),
        t.x@ == call_of(id, at),
        message_place(t.b.known, t.x) == place_of(t.b.known, id, at),
        own_place(t.b, t.x) == place_of(t.b.known, id, at),
{
    hide(enters);
    let (b, c, n, m) = choose|b: Kernel, c: Kernel, n: Seq<Moved>, m: Seq<Moved>| moved == n + m && #[trigger] in_three(a, sure, b, c, z, core, id, at, f, n, m, r, spaces);
    let x = choose|x: [u64; 8]| x@ == call_of(id, at) && #[trigger] enters(b, core, x, f, c, m, r, spaces);
    call_names_its_share(b.known, id, at, x);
    nothing_adopted(c);
    Middle { b, c, x, n, m }
}

/// A resume is one as by SMC.
pub proof fn resume_is_a_step(a: Kernel, core: usize, ticket: u32, f: Frame, z: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces) -> (t: Middle)
    requires
        resumed_by(a, core, ticket, f, z, m, r, spaces),
    ensures
        t.b == a && t.m == m,
        t.x@ == resume_of(ticket),
        low(t.x[0]) == RETURN_FROM_RPC && low(t.x[3]) == ticket,
        enters(a, core, t.x, f, t.c, m, r, spaces),
        between_steps(t.c),
        only_memory(t.c, z),
{
    hide(enters);
    let (x, c) = choose|x: [u64; 8], c: Kernel|
        {
            &&& x@ == resume_of(ticket) && between_steps(c)
            &&& #[trigger] enters(a, core, x, f, c, m, r, spaces)
            &&& goes_back(c, z, r matches Next::Return(w) && w@[0] == RETURN_OK)
        };
    assert(x[0] == x@[0] && x[3] == x@[3]);
    nothing_adopted(c);
    Middle { b: a, c, x, n: Seq::empty(), m }
}

/// Both copies of a message, and all that its step moves, lie in normal memory. What is written is written last, and lies in the
/// message itself.
pub proof fn message_touches_only_normal_memory(
    a: Kernel,
    sure: Sure,
    core: usize,
    id: u64,
    at: u32,
    f: Frame,
    z: Kernel,
    moved: Seq<Moved>,
    r: Next,
    spaces: Spaces,
    i: int,
) -> (t: Middle)
    requires
        messaged(a, sure, core, id, at, f, z, moved, r, spaces),
        0 <= i < moved.len(),
    ensures
        a.known.ram.normal(moved[i].page()),
        0 <= moved[i].offset() && moved[i].offset() % 8 == 0 && moved[i].offset() + 8 * moved[i].words().len() <= PAGE,
        only_memory(a, t.b) && gets_only_named(a, t.b, id, t.n),
        moved[i] is Write ==> i == moved.len() - 1 && (place_of(t.b.known, id, at) matches Some(p) && is_inside(moved[i], p)),
{
    hide(enters);
    hide(between_steps);
    let t = message_is_a_step(a, sure, core, id, at, f, z, moved, r, spaces);
    let k = t.b.known;
    if i < t.n.len() {
        assert(moved[i] == t.n[i]);
        let o = named(k.all, id)->0;
        assert(has_cookie(k.all, o, id));
        assert(k.sound()) by {
            reveal(between_steps);
        }
        place_is_good(k, o, at);
        assert(moved[i].words().len() <= COPY_WORDS);
    } else {
        let j = i - t.n.len();
        assert(moved[i] == t.m[j]);
        step_touches_only_normal_memory(t.b, core, t.x, f, t.c, t.m, r, spaces, j);
        if moved[i] is Write {
            only_its_message_is_written(t.b, core, t.x, f, t.c, t.m, r, spaces, j);
        }
    }
    t
}

/// What the endpoint has after `a` is named by the message: its own share, or a word of the first copy.
pub open spec fn gets_only_named(a: Kernel, b: Kernel, id: u64, n: Seq<Moved>) -> bool {
    forall|o: int| 0 <= o < MEMORIES && a.known.all[o] is None ==> (#[trigger] b.known.all[o] matches Some(r) ==> r.cookie == id || n.len() == 1 && n[0].words().contains(r.cookie))
}

/// Whoever has a free thread and sends a message in one page, which the manager lends or the endpoint has already, gets it
/// read, whatever clients share or keep in open calls. That the manager has room for it is for the manager to say.
pub proof fn message_has_room(a: Kernel, sure: Sure, page: u64, core: usize, id: u64, at: u32, f: Frame, z: Kernel, moved: Seq<Moved>, r: Next, spaces: Spaces) -> (t: Middle)
    requires
        messaged(a, sure, core, id, at, f, z, moved, r, spaces),
        sure(id) == Some(seq![page]),
        a.known.started,
        can_sweep(a, core),
        at % 8 == 0,
        at + 32 <= PAGE,
    ensures
        in_three(a, sure, t.b, t.c, z, core, id, at, f, t.n, t.m, r, spaces),
        enters(t.b, core, t.x, f, t.c, t.m, r, spaces),
        can_start(t.b, core, t.x),
        message_place(t.b.known, t.x) == Some(Place { page, offset: at as usize, room: (PAGE - at) as usize }),
        reads_message(Place { page, offset: at as usize, room: (PAGE - at) as usize }, t.m),
        moved == t.n + t.m,
{
    hide(enters);
    hide(between_steps);
    let t = message_is_a_step(a, sure, core, id, at, f, z, moved, r, spaces);
    assert(t.x[0] == t.x@[0]);
    whole_page_is_a_place(t.b.known, id, page, at);
    let u = choose|u: int| 0 <= u < THREADS && #[trigger] a.threads.threads[u].run == Run::Free;
    assert(t.b.threads.threads[u].run == Run::Free);
    started_message_is_read(t.b, core, t.x, f, t.c, t.m, r, spaces);
    t
}

proof fn whole_page_is_a_place(k: Known, id: u64, page: u64, at: u32)
    requires
        has_share(k, id, seq![page]),
        at % 8 == 0,
        at + 32 <= PAGE,
    ensures
        place_of(k, id, at) == Some(Place { page, offset: at as usize, room: (PAGE - at) as usize }),
{
    let own = k.all[named(k.all, id)->0]->0;
    assert(own.pages[0] == page);
    assert((own.offset + at) / (PAGE as int) == 0 && (own.offset + at) % (PAGE as int) == at);
}

/// Parameter `i` of a message that the step reads. If Linux leaves the message as it is between the two copies, and the manager
/// lends the share with this handle, then the step finds it, with all its pages, or there is no room for so many here. For one
/// page there always is. So nothing else gives a client "out of memory".
pub proof fn parameter_has_room(a: Kernel, sure: Sure, core: usize, id: u64, at: u32, f: Frame, z: Kernel, moved: Seq<Moved>, r: Next, spaces: Spaces, i: int) -> (t: Middle)
    requires
        messaged(a, sure, core, id, at, f, z, moved, r, spaces),
        0 <= i < PARAMS,
    ensures
        in_three(a, sure, t.b, t.c, z, core, id, at, f, t.n, t.m, r, spaces),
        enters(t.b, core, t.x, f, t.c, t.m, r, spaces),
        moved == t.n + t.m,
        // Two copies of the same words, one before the step and one in it.
        can_start(t.b, core, t.x) ==> t.n.len() == 1 && t.m.len() > 0 && t.n[0] == (Moved::Read { page: t.m[0].page(), offset: t.m[0].offset(), words: t.n[0].words() })
            && t.n[0].words().len() == t.m[0].words().len(),
        can_start(t.b, core, t.x) && t.n[0] == t.m[0] ==> gets_parameter(t.b.known, sure, t.m[0].words(), i),
{
    hide(enters);
    hide(between_steps);
    let t = message_is_a_step(a, sure, core, id, at, f, z, moved, r, spaces);
    assert(t.x[0] == t.x@[0]);
    if can_start(t.b, core, t.x) {
        started_message_is_read(t.b, core, t.x, f, t.c, t.m, r, spaces);
        let w = t.n[0].words();
        assert(comes(t.b.known, sure, handle_in(w, i))) by {
            let ids = choose|ids: Seq<u64>|
                ids.len() == PARAMS && #[trigger] gets(a, t.b, id, ids) && looked(t.b.known, id, at, t.n, ids) && forall|i: int|
                    0 <= i < PARAMS ==> comes(t.b.known, sure, #[trigger] ids[i]);
            assert(ids[i] == handle_in(w, i));
        }
        assert(w.len() >= 4) by {
            reveal(between_steps);
            let o = named(t.b.known.all, id)->0;
            assert(has_cookie(t.b.known.all, o, id));
            place_is_good(t.b.known, o, at);
        }
        let j = skipped(w) + i;
        if handle_in(w, i) != NO_MEMORY {
            let words = w.subrange(4 + 4 * j, 8 + 4 * j);
            assert(words[0] == w[4 + 4 * j] && words[3] == w[7 + 4 * j]);
            assert(param_at(t.b.known, w, skipped(w), i) == param_of(t.b.known, words));
        }
    }
    t
}

/// The share in parameter `i` is there, or there is no room for it, and "out of memory" comes only of this.
pub open spec fn gets_parameter(k: Known, sure: Sure, w: Seq<u64>, i: int) -> bool {
    handle_in(w, i) != NO_MEMORY ==> (sure(handle_in(w, i)) matches Some(p) ==> if has_share(k, handle_in(w, i), p) {
        param_at(k, w, skipped(w), i) matches Err(ret) ==> ret == TEE_ERROR_SECURITY
    } else {
        p.len() != 1 && !room_for(k.pieces, p.len() as int)
    })
}

proof fn started_message_is_read(b: Kernel, core: usize, x: [u64; 8], f: Frame, c: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces)
    requires
        enters(b, core, x, f, c, m, r, spaces),
        can_start(b, core, x),
        low(x[0]) == CALL_WITH_REGD_ARG,
    ensures
        reads_message(message_place(b.known, x)->0, m),
{
}

/// Between two steps, if the last one was the end of a call: whatever the endpoint has, an open call uses, for its message or
/// for a parameter. So a share goes back with the last call that uses it.
pub proof fn idle_holds_nothing<M: Manager>(z: Kernel, lender: &M, id: u64) -> (r: (int, int))
    requires
        between_steps(z),
        agrees(z.known, lender),
        none_is_idle(z),
        lender.held(id) is Some,
    ensures
        has_cookie(z.known.all, r.0, id),
        is_used_by(z, r.0, r.1),
{
    let o = choose|o: int| has_cookie(z.known.all, o, id);
    assert(has_cookie(z.known.all, o, id));
    (o, kept_is_used(z, o))
}

/// The call in thread `u` uses this memory.
pub open spec fn is_used_by(z: Kernel, o: int, u: int) -> bool {
    &&& 0 <= u < THREADS && z.threads.threads[u].pins[o]
    &&& z.pending[u] matches Some(p) && z.calls.work[u] matches Some(w) && (p.own == Some(o) || names_memory(w.request, o))
}

pub proof fn kept_is_used(z: Kernel, o: int) -> (u: int)
    requires
        between_steps(z),
        none_is_idle(z),
        0 <= o < MEMORIES && z.known.all[o] is Some,
    ensures
        is_used_by(z, o, u),
{
    let u = choose|u: int| 0 <= u < THREADS && #[trigger] z.threads.threads[u].pins[o];
    assert(z.threads.holds(u, o));
    assert(call_fits(z, u));
    u
}

/// Between two steps, so also when memory goes back, since that changes no space: each page of Linux that a space maps belongs
/// to a share that the endpoint has and that a call uses. With `flushed_after_removal` of `step_keeps` no core remembers
/// another one.
pub proof fn mapped_is_held<M: Manager>(z: Kernel, lender: &M, s: int, va: u64) -> (o: int)
    requires
        between_steps(z),
        agrees(z.known, lender),
        z.calls.world.reach(s, va) matches Reach::User { memory: Memory::Normal(_), .. },
    ensures
        0 <= o < MEMORIES && is_pinned(z.threads, o),
        z.known.all[o] matches Some(r) && r.pages.contains(z.calls.world.reach(s, va)->User_memory->Normal_0) && (lender.held(r.cookie) matches Some(h) && h.pages
            == r.pages && h.write && !h.secure && h.is_read()),
{
    mapped_is_registered(z, s, va)
}

/// The same without a manager: the page belongs to a registration that a call uses.
pub proof fn mapped_is_registered(z: Kernel, s: int, va: u64) -> (o: int)
    requires
        between_steps(z),
        z.calls.world.reach(s, va) matches Reach::User { memory: Memory::Normal(_), .. },
    ensures
        0 <= o < MEMORIES && is_pinned(z.threads, o),
        z.known.all[o] matches Some(r) && r.pages.contains(z.calls.world.reach(s, va)->User_memory->Normal_0),
{
    shared_only_during_a_call(z.threads, z.calls, s, va);
    let u = z.threads.objs[verusty_calls::calls::INSTANCE as int].inside->0 as int;
    let w = z.calls.work[u]->0;
    let page = z.calls.world.reach(s, va)->User_memory->Normal_0;
    let i = choose|i: int| 0 <= i < PARAMS && (#[trigger] w.request.param(i) matches Param::Memory { obj, .. } && z.threads.threads[u].pins[obj as int] && w.pages[i].contains(page));
    assert(call_fits(z, u));
    assert(thread_fits(z.threads, z.calls, u));
    assert(w.request.param(i) is Memory);
    let o = w.request.param(i)->Memory_obj as int;
    assert(z.threads.threads[u].pins[o]);
    pinned_is_registered(z, o);
    o
}

// ---- All that Linux hears of a message

/// Everything that a step can say, with all that it writes.
pub ghost enum Said {
    /// Nothing. The TA runs.
    Nothing,
    /// One code, neither OK nor one of an RPC. Nothing was written.
    Refused { code: u32 },
    /// OK, and this result in the message. The rest of the header is as Linux sent it.
    Result { ret: u32 },
    /// Of the call in this thread. See `Released`.
    OfCall { thread: int, what: Released },
}

pub open spec fn is_rpc(code: u32) -> bool {
    code == RETURN_RPC_FOREIGN_INTR || code == RETURN_RPC_CMD
}

pub open spec fn none_written(m: Seq<Moved>) -> bool {
    forall|i: int| 0 <= i < m.len() ==> #[trigger] m[i] is Read
}

/// Of the step in the middle of a message. `p` is what the message would be as a call.
pub open spec fn message_says(s: Said, b: Kernel, p: Pending, m: Seq<Moved>, r: Next) -> bool {
    match s {
        Said::Nothing => r is User && none_written(m),
        Said::Refused { code: w0 } => r matches Next::Return(w) && w@ == code(w0) && w0 != RETURN_OK && !is_rpc(w0) && none_written(m),
        Said::Result { ret } => {
            &&& r matches Next::Return(w) && w@ == code(RETURN_OK)
            &&& m.len() >= 2 && none_written(m.drop_last())
            &&& m.last() == (Moved::Write { page: p.place.page, offset: p.place.offset + 8, words: answer_words(p.copied, ret) })
        },
        Said::OfCall { thread: u, what } => {
            &&& 0 <= u < THREADS && b.threads.threads[u].run == Run::Free
            &&& m.len() > 0 && m[0] is Read && says_only(what, p, number(u, b.threads.threads[u].serial) as u32, m.skip(1), r)
        },
    }
}

/// The message as Linux sent it, where it lies.
pub open spec fn brought(b: Kernel, x: [u64; 8], m: Seq<Moved>) -> Pending {
    Pending { place: message_place(b.known, x)->0, own: own_memory(b.known, x), copied: m[0].words() }
}

pub proof fn message_says_only(b: Kernel, core: usize, x: [u64; 8], f: Frame, c: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces) -> (s: Said)
    requires
        between_steps(b),
        enters(b, core, x, f, c, m, r, spaces),
        low(x[0]) == CALL_WITH_REGD_ARG,
    ensures
        message_says(s, b, brought(b, x, m), m, r),
{
    hide(new_call);
    hide(does);
    hide(asks);
    hide(between_steps);
    if !can_start(b, core, x) {
        Said::Refused { code: r->Return_0@[0] }
    } else if is_for_ta(b.known, x, m) {
        message_to_a_ta_says(b, core, x, f, c, m, r, spaces)
    } else {
        other_message_says(b, core, x, f, c, m, r, spaces)
    }
}

proof fn other_message_says(b: Kernel, core: usize, x: [u64; 8], f: Frame, c: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces) -> (s: Said)
    requires
        enters(b, core, x, f, c, m, r, spaces),
        can_start(b, core, x),
        !is_for_ta(b.known, x, m),
        reads_message(message_place(b.known, x)->0, m),
    ensures
        message_says(s, b, brought(b, x, m), m, r),
{
    hide(does);
    hide(enters);
    other_messages_are_as_before(b, core, x, f, c, m, r, spaces);
    let k = b.known;
    let y = r->Return_0@;
    if is_busy(b, own_memory(k, x), request_of(k, x, m)) {
        assert(m.drop_last() =~= seq![m[0]]);
        Said::Result { ret: TEE_ERROR_BUSY }
    } else if y[0] == RETURN_OK {
        only_the_answer_is_written(k, x, c.known, m, y);
        Said::Result { ret: result_of(m) }
    } else {
        refusal_writes_nothing(k, x, c.known, m, y);
        refusal_is_no_rpc(k, x, c.known, m, y);
        Said::Refused { code: y[0] }
    }
}

proof fn message_to_a_ta_says(b: Kernel, core: usize, x: [u64; 8], f: Frame, c: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces) -> (s: Said)
    requires
        between_steps(b),
        enters(b, core, x, f, c, m, r, spaces),
        can_start(b, core, x),
        is_for_ta(b.known, x, m),
    ensures
        message_says(s, b, brought(b, x, m), m, r),
{
    hide(new_call);
    hide(asks);
    let k = b.known;
    let w = m[0].words();
    let q = choose|q: Asked| #[trigger] asks(k, w, q) && match q {
        Asked::Answer { ret } => {
            &&& r matches Next::Return(r) && r@ == code(RETURN_OK) && c == b
            &&& m == seq![m[0], Moved::Write { page: message_place(k, x)->0.page, offset: message_place(k, x)->0.offset + 8, words: answer_words(w, ret) }]
        },
        Asked::Call { request, pages } => new_call(b, core, x, request, pages, f, c, m, r, spaces),
    };
    match q {
        Asked::Answer { ret } => {
            assert(m.drop_last() =~= seq![m[0]]);
            Said::Result { ret }
        },
        Asked::Call { request, pages } => {
            let (e, u) = new_call_says_only(b, core, x, request, pages, f, c, m, r, spaces);
            match e {
                None => Said::Nothing,
                Some(what) => Said::OfCall { thread: u, what },
            }
        },
    }
}

proof fn refusal_is_no_rpc(k: Known, x: [u64; 8], z: Known, m: Seq<Moved>, y: Seq<u32>)
    requires
        does(k, x, z, m, y),
        y[0] != RETURN_OK,
    ensures
        !is_rpc(y[0]),
{
}

/// Of a resume. `u` is the thread of its ticket.
pub open spec fn resume_says(s: Said, a: Kernel, ticket: u32, m: Seq<Moved>, r: Next) -> bool {
    match s {
        Said::Nothing => r is User && m.len() == 0,
        Said::Refused { code: w0 } => r matches Next::Return(w) && w@ == code(w0) && w0 != RETURN_OK && !is_rpc(w0) && m.len() == 0,
        Said::Result { .. } => false,
        Said::OfCall { thread: u, what } => {
            &&& u == index_of(ticket) && a.threads.ticket_fits(ticket) && a.pending[u] is Some
            &&& says_only(what, a.pending[u]->0, number(u, a.threads.threads[u].serial + 1) as u32, m, r)
        },
    }
}

pub proof fn resume_says_only(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces) -> (s: Said)
    requires
        between_steps(a),
        a.known.started,
        enters(a, core, x, f, z, m, r, spaces),
        low(x[0]) == RETURN_FROM_RPC,
    ensures
        resume_says(s, a, low(x[3]), m, r),
{
    hide(resumed);
    if in_user(a, core) || core >= CORES || !a.threads.ticket_fits(low(x[3])) {
        Said::Refused { code: r->Return_0@[0] }
    } else {
        let u = index_of(low(x[3]));
        assert(call_fits(a, u));
        match one_way_out_after_a_resume(a, core, x, f, z, m, r, spaces) {
            None => Said::Nothing,
            Some(what) => Said::OfCall { thread: u, what },
        }
    }
}

/// Words of the endpoint for Linux: finished, busy, wrong, or one of the two RPCs with a number that names a thread and
/// counts its resumes. Nothing else can stand in w3 to w7.
pub open spec fn is_told(v: Seq<u32>) -> bool {
    ||| v == seq![0u32, 0, 0, 0, 0]
    ||| v == seq![TEE_ERROR_BUSY, 0, 0, 0, 0]
    ||| v == seq![TEE_ERROR_BAD_PARAMETERS, 0, 0, 0, 0]
    ||| exists|u: int, serial: nat| 0 <= u < THREADS && (v == seq![0u32, 1, 0, 0, #[trigger] number(u, serial) as u32] || v == seq![0u32, 2, 0, 0, number(u, serial) as u32])
}

pub proof fn told_is_little(e: Released, ticket: u32, u: int, serial: nat)
    requires
        0 <= u < THREADS,
        ticket == number(u, serial) as u32,
    ensures
        is_told(told(registers(e, ticket))),
{
    let v = told(registers(e, ticket));
    match e {
        Released::Interrupted => assert(v == seq![0u32, 2, 0, 0, number(u, serial) as u32]),
        Released::Answer { .. } => {},
        _ => assert(v == seq![0u32, 1, 0, 0, number(u, serial) as u32]),
    }
}

pub proof fn told_code_is_little(w0: u32)
    requires
        !is_rpc(w0),
    ensures
        is_told(told(code(w0))),
{
}

/// A message that was refused, also for want of a thread: calls, threads and sessions are as they were, and nothing was
/// written. Only shares may have come or gone that no call uses.
pub proof fn refused_message_changes_no_call(a: Kernel, sure: Sure, core: usize, id: u64, at: u32, f: Frame, z: Kernel, moved: Seq<Moved>, r: Next, spaces: Spaces)
    requires
        messaged(a, sure, core, id, at, f, z, moved, r, spaces),
        r matches Next::Return(w) && w@[0] != RETURN_OK && !is_rpc(w@[0]),
    ensures
        z.calls == a.calls && z.pending == a.pending,
        z.threads.cores == a.threads.cores && z.threads.threads == a.threads.threads,
        forall|o: int| 0 <= o < MEMORIES && #[trigger] is_pinned(a.threads, o) ==> z.known.all[o] == a.known.all[o],
        none_written(moved),
{
    let t = message_is_a_step(a, sure, core, id, at, f, z, moved, r, spaces);
    refused_step_changes_nothing(t.b, core, t.x, f, t.c, t.m, r, spaces);
    assert forall|o: int| 0 <= o < MEMORIES && #[trigger] is_pinned(a.threads, o) implies z.known.all[o] == a.known.all[o] by {
        assert(is_pinned(t.b.threads, o) && is_pinned(t.c.threads, o));
    }
    assert forall|i: int| 0 <= i < moved.len() implies #[trigger] moved[i] is Read by {
        if i < t.n.len() {
            assert(moved[i] == t.n[i]);
        } else {
            assert(moved[i] == t.m[i - t.n.len()]);
        }
    }
}

} // verus!
