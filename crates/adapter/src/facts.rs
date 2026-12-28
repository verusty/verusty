//! What follows from `enters` and `trapped`, the definitions of a step. Only for proofs.
//!
//! What stage 1 proves of a message, `outcome` still says, of `does`. `other_messages_are_as_before` leads from a step
//! to it. For a message to a TA, and for what a TA leaves behind, the theorems are here.
use crate::asks::*;
use crate::config::*;
use crate::message::*;
use crate::outcome::*;
use crate::ram::Ram;
use crate::registry::*;
use crate::smc::*;
use crate::step::*;
use verusty_calls::calls::{Param, Request, *};
use verusty_calls::rules::*;
use verusty_core::invariant::inv;
use verusty_core::model::*;
use verusty_space::hardware::Done;
use verusty_space::spaces::{Spaces, REGION};
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

/// Nothing keeps us from reading the message.
pub open spec fn can_start(a: Kernel, core: usize, x: [u64; 8]) -> bool {
    &&& a.known.started && takes_message(low(x[0]))
    &&& message_place(a.known, x) is Some
    &&& core < CORES && a.threads.cores[core as int] is None
    &&& has_free_thread(a)
}

/// The message that a call has or brings: that of the call which is resumed, or the new one.
pub open spec fn own_place(a: Kernel, x: [u64; 8]) -> Option<Place> {
    if low(x[0]) == RETURN_FROM_RPC {
        match a.pending[index_of(low(x[3]))] {
            Some(p) => Some(p.place),
            None => None,
        }
    } else {
        message_place(a.known, x)
    }
}

pub open spec fn is_inside(m: Moved, p: Place) -> bool {
    m.page() == p.page && p.offset <= m.offset() && m.offset() + 8 * m.words().len() <= p.offset + p.room
}

/// All that a step can tell Linux of a call. The code, the ticket and the words are functions of `r`, of our copy of
/// Linux's own message, and of a number that counts resumes.
pub open spec fn says_only(r: Released, p: Pending, ticket: u32, m: Seq<Moved>, next: Next) -> bool {
    &&& next matches Next::Return(w) && w@ == registers(r, ticket)
    &&& m == writes(p, r)
}

// ---- What stage 1 did

/// A message that is not for a TA is handled as at stage 1, also while calls are suspended: `does` holds, with all that
/// `outcome` proves of it. No call and no thread changes. Only memory in use has its own answer.
pub proof fn other_messages_are_as_before(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        enters(a, core, x, f, z, m, next, spaces),
        can_start(a, core, x),
        !is_for_ta(a.known, x, m),
    ensures
        z.calls == a.calls && z.pending == a.pending,
        z.threads.cores == a.threads.cores && z.threads.threads == a.threads.threads,
        next matches Next::Return(r) && if is_busy(a, own_memory(a.known, x), request_of(a.known, x, m)) {
            refused_as_busy(a, message_place(a.known, x)->0, z, m, r@)
        } else {
            does(a.known, x, z.known, m, r@)
        },
{
}

/// A code other than OK and the two of an RPC: nothing was written, nothing at all has changed, and w1 to w3 are 0.
pub proof fn refused_step_changes_nothing(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        enters(a, core, x, f, z, m, next, spaces),
        next matches Next::Return(r) && r@[0] != RETURN_OK && r@[0] != RETURN_RPC_FOREIGN_INTR && r@[0] != RETURN_RPC_CMD,
    ensures
        z.known == a.known && z.calls == a.calls && z.pending == a.pending,
        z.threads.cores == a.threads.cores && z.threads.threads == a.threads.threads,
        next matches Next::Return(r) && r@ == code(r@[0]),
        forall|i: int| 0 <= i < m.len() ==> #[trigger] m[i] is Read,
{
    if can_start(a, core, x) && !is_for_ta(a.known, x, m) {
        let r = next->Return_0@;
        refusal_writes_nothing(a.known, x, z.known, m, r);
    }
}

/// Memory that a suspended or running call uses stays registered, with the same pages, whatever Linux asks for.
pub proof fn memory_in_use_stays(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces, o: int)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        0 <= o < MEMORIES,
        is_pinned(a.threads, o),
    ensures
        a.known.all[o] is Some,
        z.known.all[o] == a.known.all[o],
{
    pinned_is_registered(a, o);
    if z.known.all[o] != a.known.all[o] {
        let r = next->Return_0@;
        let q = request_of(a.known, x, m);
        others_keep_their_memory(a.known, x, z.known, m, r, o);
        let c = a.known.all[o]->0.cookie;
        assert(has_cookie(a.known.all, o, c));
        cookie_names_one(a.known.all, o, c);
        assert(is_busy(a, own_memory(a.known, x), q));
    }
}

pub proof fn pinned_is_registered(a: Kernel, o: int)
    requires
        between_steps(a),
        0 <= o < MEMORIES,
        is_pinned(a.threads, o),
    ensures
        a.known.all[o] is Some,
{
    let u = choose|u: int| 0 <= u < THREADS && #[trigger] a.threads.threads[u].pins[o];
    assert(a.threads.holds(u, o));
}

// ---- What is touched

proof fn new_place_is_good(k: Known, x: [u64; 8])
    requires
        k.sound(),
        message_place(k, x) is Some,
    ensures
        message_place(k, x) matches Some(p) && k.ram.normal(p.page) && p.offset % 8 == 0 && 32 <= p.room && p.offset + p.room <= PAGE,
{
    if low(x[0]) == CALL_WITH_REGD_ARG {
        let o = named(k.all, joined(x))->0;
        assert(has_cookie(k.all, o, joined(x)));
        place_is_good(k, o, low(x[3]));
    }
}

/// What a call writes when it leaves lies in its message.
proof fn left_inside(b: Kernel, core: usize, p: Pending, todo: Todo, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        leaves(b, core, p, todo, z, m, next, spaces),
        32 + 32 * high(p.copied[3]) <= p.place.room,
        todo is Wait || todo is Wake ==> message_size(high(p.copied[3])) + message_size(RPC_PARAMS) <= p.place.room,
        p.place.offset % 8 == 0,
    ensures
        m.len() <= 1,
        m.len() == 1 ==> m[0] is Write && is_inside(m[0], p.place) && m[0].offset() % 8 == 0,
{
}

/// A step writes at most once, as the last thing that it moves, and only inside the message of its own call.
pub proof fn only_its_message_is_written(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces, i: int)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        0 <= i < m.len(),
        m[i] is Write,
    ensures
        i == m.len() - 1,
        own_place(a, x) matches Some(p) && is_inside(m[i], p),
{
    touched(a, core, x, f, z, m, next, spaces, i);
}

/// No byte outside of normal memory is read or written, and no access leaves its page.
pub proof fn step_touches_only_normal_memory(
    a: Kernel,
    core: usize,
    x: [u64; 8],
    f: Frame,
    z: Kernel,
    m: Seq<Moved>,
    next: Next,
    spaces: Spaces,
    i: int,
)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        0 <= i < m.len(),
    ensures
        a.known.ram.normal(m[i].page()),
        0 <= m[i].offset(),
        m[i].offset() % 8 == 0,
        m[i].offset() + 8 * m[i].words().len() <= PAGE,
{
    touched(a, core, x, f, z, m, next, spaces, i);
}

/// `m[i]` is as the two theorems above want it. `p` is the message.
pub open spec fn is_proper(ram: Ram, m: Seq<Moved>, i: int, p: Option<Place>) -> bool {
    &&& m[i] is Write ==> i == m.len() - 1 && (p matches Some(p) && is_inside(m[i], p))
    &&& ram.normal(m[i].page())
    &&& 0 <= m[i].offset() && m[i].offset() % 8 == 0 && m[i].offset() + 8 * m[i].words().len() <= PAGE
}

proof fn touched(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces, i: int)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        0 <= i < m.len(),
    ensures
        is_proper(a.known.ram, m, i, own_place(a, x)),
{
    hide(fits);
    hide(resumed);
    hide(new_call);
    hide(does);
    hide(asks);
    hide(is_proper);
    hide(is_busy);
    let k = a.known;
    if low(x[0]) == RETURN_FROM_RPC {
        touched_by_resumed(a, core, x, f, z, m, next, spaces, i);
    } else {
        new_place_is_good(k, x);
        let p = message_place(k, x)->0;
        let w = m[0].words();
        if is_for_ta(k, x, m) {
            let asked = choose|q: Asked| #[trigger] asks(k, w, q) && match q {
                Asked::Answer { ret } => {
                    &&& next matches Next::Return(r) && r@ == code(RETURN_OK) && z == a
                    &&& m == seq![m[0], Moved::Write { page: p.page, offset: p.offset + 8, words: answer_words(w, ret) }]
                },
                Asked::Call { request, pages } => new_call(a, core, x, request, pages, f, z, m, next, spaces),
            };
            match asked {
                Asked::Answer { ret } => two_moves_are_proper(k.ram, p, m, ret, i),
                Asked::Call { request, pages } => touched_by_new_call(a, core, x, request, pages, f, z, m, next, spaces, i),
            }
        } else if is_busy(a, own_memory(k, x), request_of(k, x, m)) {
            two_moves_are_proper(k.ram, p, m, TEE_ERROR_BUSY, i);
        } else {
            let r = next->Return_0@;
            only_normal_memory_is_touched(k, x, z.known, m, r, i);
            if r[0] == RETURN_OK {
                only_the_answer_is_written(k, x, z.known, m, r);
            } else {
                refusal_writes_nothing(k, x, z.known, m, r);
            }
            reveal(is_proper);
        }
    }
}

proof fn two_moves_are_proper(ram: Ram, p: Place, m: Seq<Moved>, ret: u32, i: int)
    requires
        ram.normal(p.page) && p.offset % 8 == 0 && 32 <= p.room && p.offset + p.room <= PAGE,
        reads_message(p, m),
        m == seq![m[0], Moved::Write { page: p.page, offset: p.offset + 8, words: answer_words(m[0].words(), ret) }],
        0 <= i < m.len(),
    ensures
        is_proper(ram, m, i, Some(p)),
{
}

proof fn touched_by_new_call(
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
    i: int,
)
    requires
        a.known.sound(),
        low(x[0]) != RETURN_FROM_RPC,
        message_place(a.known, x) matches Some(p) && reads_message(p, m),
        is_for_ta(a.known, x, m),
        new_call(a, core, x, q, pages, f, z, m, next, spaces),
        0 <= i < m.len(),
    ensures
        is_proper(a.known.ram, m, i, message_place(a.known, x)),
{
    hide(new_call);
    new_place_is_good(a.known, x);
    if i > 0 {
        let (b, own, todo) = new_call_leaves(a, core, x, q, pages, f, z, m, next, spaces);
        left_inside(b, core, own, todo, z, m.skip(1), next, spaces);
        assert(m[i] == m.skip(1)[i - 1]);
    }
}

proof fn touched_by_resumed(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces, i: int)
    requires
        between_steps(a),
        low(x[0]) == RETURN_FROM_RPC,
        enters(a, core, x, f, z, m, next, spaces),
        0 <= i < m.len(),
    ensures
        is_proper(a.known.ram, m, i, own_place(a, x)),
{
    let u = index_of(low(x[3]));
    assert(a.threads.threads[u].run is Suspended);
    assert(call_fits(a, u));
    let p = a.pending[u]->0;
    let (todo, t2, v2) = choose|todo: Todo, t2: State, v2: Calls| #[trigger] resumes(a, core, u, f, todo, t2, v2) && leaves(
        Kernel { threads: t2, calls: v2, ..a },
        core,
        p,
        todo,
        z,
        m,
        next,
        spaces,
    );
    left_inside(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m, next, spaces);
}

/// The parts of `new_call`.
proof fn new_call_leaves(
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
) -> (r: (
    Kernel,
    Pending,
    Todo,
))
    requires
        new_call(a, core, x, q, pages, f, z, m, next, spaces),
    ensures
        r.1 == (Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() }),
        leaves(r.0, core, r.1, r.2, z, m.skip(1), next, spaces),
        r.2 is Wait || r.2 is Wake ==> has_rpc_room(x),
{
    let p = Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() };
    let pins = Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (p.own == Some(o) || names_memory(q, o)));
    let (u, t, todo, t2, v2) = choose|u: int, t: State, todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] starts(a, core, u, pins, t)
            &&& #[trigger] begins(t, a.calls, u, q, pages, has_rpc_room(x), todo, f, t2, v2)
            &&& only_its_own(t, a.calls, t2, v2, u)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m.skip(1), next, spaces)
        };
    (Kernel { threads: t2, calls: v2, ..a }, p, todo)
}

/// The same for a stop of S-EL0: one write at most, in the message of the call, in normal memory. No registration
/// changes. What a TA writes itself, into buffers that Linux shares, is not here, see docs/TA.md.
pub proof fn trap_writes_only_its_message(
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
)
    requires
        between_steps(a),
        in_user(a, core),
        trapped(a, core, trap, f, g, z, m, done, next, spaces),
    ensures
        z.known == a.known,
        m.len() <= 1,
        m.len() == 1 ==> m[0] is Write && a.known.ram.normal(m[0].page()) && (a.pending[a.threads.cores[core as int]->0 as int] matches Some(p) && is_inside(
            m[0],
            p.place,
        )),
{
    let u = running_call(a, core);
    let p = a.pending[u]->0;
    let (todo, t2, v2) = choose|todo: Todo, t2: State, v2: Calls| #[trigger] traps(a.threads, a.calls, u, trap, f, todo, g, t2, v2, done) && only_its_own(
        a.threads,
        a.calls,
        t2,
        v2,
        u,
    ) && leaves(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m, next, spaces);
    left_inside(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m, next, spaces);
}

/// A thread at S-EL0 has a call.
pub proof fn running_call(a: Kernel, core: usize) -> (u: int)
    requires
        between_steps(a),
        in_user(a, core),
    ensures
        u == a.threads.cores[core as int]->0,
        0 <= u < THREADS,
        a.pending[u] is Some,
        call_fits(a, u),
        a.calls.work[u] is Some,
        a.threads.threads[u].run == Run::Running(core),
{
    let u = a.threads.cores[core as int]->0 as int;
    assert(call_fits(a, u));
    u
}

/// Whatever a TA did, and whatever its registers and pages hold: Linux learns one `Released`. The rest is a constant,
/// Linux's own message as we copied it, or the ticket.
pub proof fn one_way_out(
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
) -> (r: Option<Released>)
    requires
        between_steps(a),
        in_user(a, core),
        trapped(a, core, trap, f, g, z, m, done, next, spaces),
    ensures
        ({
            let u = a.threads.cores[core as int]->0 as int;
            match r {
                None => next is User && m.len() == 0,
                Some(r) => says_only(r, a.pending[u]->0, number(u, a.threads.threads[u].serial) as u32, m, next),
            }
        }),
{
    let u = running_call(a, core);
    let p = a.pending[u]->0;
    let (todo, t2, v2) = choose|todo: Todo, t2: State, v2: Calls| #[trigger] traps(a.threads, a.calls, u, trap, f, todo, g, t2, v2, done) && only_its_own(
        a.threads,
        a.calls,
        t2,
        v2,
        u,
    ) && leaves(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m, next, spaces);
    assert(t2.threads[u].serial == a.threads.threads[u].serial);
    released(todo, u)
}

/// The same when Linux resumes a call.
pub proof fn one_way_out_after_a_resume(
    a: Kernel,
    core: usize,
    x: [u64; 8],
    f: Frame,
    z: Kernel,
    m: Seq<Moved>,
    next: Next,
    spaces: Spaces,
) -> (r: Option<Released>)
    requires
        between_steps(a),
        a.known.started,
        low(x[0]) == RETURN_FROM_RPC,
        core < CORES && !in_user(a, core),
        a.threads.ticket_fits(low(x[3])),
        enters(a, core, x, f, z, m, next, spaces),
    ensures
        ({
            let u = index_of(low(x[3]));
            match r {
                None => next is User && m.len() == 0,
                Some(r) => says_only(r, a.pending[u]->0, number(u, a.threads.threads[u].serial + 1) as u32, m, next),
            }
        }),
{
    let u = index_of(low(x[3]));
    let p = a.pending[u]->0;
    let (todo, t2, v2) = choose|todo: Todo, t2: State, v2: Calls| #[trigger] resumes(a, core, u, f, todo, t2, v2) && leaves(
        Kernel { threads: t2, calls: v2, ..a },
        core,
        p,
        todo,
        z,
        m,
        next,
        spaces,
    );
    let t = taken_up(a, core, u);
    assert(t.threads[u].serial == t2.threads[u].serial);
    released(todo, u)
}

/// And when a call begins. What it reads is only the message itself. If a parameter is wrong there is no call, and the
/// answer is one code.
pub proof fn one_way_out_of_a_new_call(
    a: Kernel,
    core: usize,
    x: [u64; 8],
    f: Frame,
    z: Kernel,
    m: Seq<Moved>,
    next: Next,
    spaces: Spaces,
) -> (r: (Option<Released>, int))
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        can_start(a, core, x),
        is_for_ta(a.known, x, m),
        form_is_good(m[0].words()),
        wrong_param(a.known, m[0].words(), skipped(m[0].words())) is None,
    ensures
        0 <= r.1 < THREADS && a.threads.threads[r.1].run == Run::Free,
        ({
            let p = Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() };
            match r.0 {
                None => next is User && m.len() == 1,
                Some(e) => says_only(e, p, number(r.1, a.threads.threads[r.1].serial) as u32, m.skip(1), next),
            }
        }),
{
    let q = good_form_is_a_call(a, core, x, f, z, m, next, spaces);
    let pages = pages_of(a.known, q);
    assert(m.len() > 0);
    new_call_says_only(a, core, x, q, pages, f, z, m, next, spaces)
}

pub proof fn new_call_says_only(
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
) -> (r: (Option<Released>, int))
    requires
        m.len() > 0,
        core < CORES,
        a.threads.cores.len() == CORES,
        a.threads.threads.len() == THREADS,
        new_call(a, core, x, q, pages, f, z, m, next, spaces),
    ensures
        0 <= r.1 < THREADS && a.threads.threads[r.1].run == Run::Free,
        ({
            let p = Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() };
            match r.0 {
                None => next is User && m.len() == 1,
                Some(e) => says_only(e, p, number(r.1, a.threads.threads[r.1].serial) as u32, m.skip(1), next),
            }
        }),
{
    let own = Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() };
    let pins = Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (own.own == Some(o) || names_memory(q, o)));
    let (u, t, todo, t2, v2) = choose|u: int, t: State, todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] starts(a, core, u, pins, t)
            &&& #[trigger] begins(t, a.calls, u, q, pages, has_rpc_room(x), todo, f, t2, v2)
            &&& only_its_own(t, a.calls, t2, v2, u)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, own, todo, z, m.skip(1), next, spaces)
        };
    assert(t2.cores[core as int] == Some(u as usize));
    assert(t.threads[u].serial == t2.threads[u].serial);
    assert(m.skip(1).len() == m.len() - 1);
    (released(todo, u), u)
}

// ---- What a good message gets

/// The TA runs for this request, on this core.
pub open spec fn runs_for(z: Kernel, core: usize, q: Request, entry: u64, m: Seq<Moved>, next: Next) -> bool {
    &&& next is User && m.len() == 1
    &&& z.threads.cores[core as int] matches Some(u) && z.calls.work[u as int] matches Some(w) && w.request == q && (w.stage matches Stage::Inside {
        entry: e,
        calling: None,
        stopped: None,
        ..
    } && e == entry)
}

/// Somebody else is in the TA. Linux gets the message of an RPC, and the call begins anew when it is resumed.
pub open spec fn waits_for(z: Kernel, core: usize, q: Request, p: Place, m: Seq<Moved>, next: Next) -> bool {
    &&& next matches Next::Return(r) && r@[0] == RETURN_RPC_CMD
    &&& exists|u: int|
        {
            &&& 0 <= u < THREADS && (#[trigger] z.calls.work[u] matches Some(w) && w.request == q && w.stage is Waits)
            &&& m.len() == 2 && m[1] == (Moved::Write {
                page: p.page,
                offset: p.offset + message_size(high(m[0].words()[3])),
                words: rpc_words(false, u),
            })
        }
}

pub open spec fn accepted(a: Kernel, z: Kernel, core: usize, x: [u64; 8], q: Request, entry: u64, m: Seq<Moved>, next: Next) -> bool {
    if a.threads.objs[INSTANCE as int].inside is Some {
        waits_for(z, core, q, message_place(a.known, x)->0, m, next)
    } else {
        runs_for(z, core, q, entry, m, next)
    }
}

/// No buffer of the message is larger than its place in the TA.
pub open spec fn buffers_fit(k: Known, w: Seq<u64>) -> bool {
    forall|i: int| 0 <= i < PARAMS ==> (#[trigger] param_at(k, w, skipped(w), i) matches Ok(Param::Memory { offset, size, .. }) ==> offset % PAGE + size <= REGION)
}

/// A new call whose first look says `Go` or `Wait` gets there.
proof fn good_call_is_accepted(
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
    entry: u64,
)
    requires
        between_steps(a),
        core < CORES,
        has_rpc_room(x),
        m.len() > 0,
        new_call(a, core, x, q, pages, f, z, m, next, spaces),
        a.threads.objs[INSTANCE as int].inside is Some ==> first(a.threads, a.calls, q) is Wait,
        a.threads.objs[INSTANCE as int].inside is None ==> (first(a.threads, a.calls, q) matches First::Go { entry: e, .. } && e == entry),
    ensures
        accepted(a, z, core, x, q, entry, m, next),
{
    let p = Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() };
    let pins = Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (p.own == Some(o) || names_memory(q, o)));
    let (u, t, todo, t2, v2) = choose|u: int, t: State, todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] starts(a, core, u, pins, t)
            &&& #[trigger] begins(t, a.calls, u, q, pages, has_rpc_room(x), todo, f, t2, v2)
            &&& only_its_own(t, a.calls, t2, v2, u)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m.skip(1), next, spaces)
        };
    assert(t.objs == a.threads.objs);
    assert(first(t, a.calls, q) == first(a.threads, a.calls, q));
    assert(t2.cores == t.cores);
    if a.threads.objs[INSTANCE as int].inside is Some {
        assert(todo is Wait);
        assert(t2.cores[core as int] == Some(u as usize));
        assert(z.calls.work[u] is Some);
        assert(m.skip(1).len() == 1);
        assert(m[1] == m.skip(1)[0]);
    }
}

/// What `enters` leaves over for a message whose form is good.
proof fn good_form_is_a_call(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces) -> (q: Request)
    requires
        enters(a, core, x, f, z, m, next, spaces),
        can_start(a, core, x),
        is_for_ta(a.known, x, m),
        form_is_good(m[0].words()),
        wrong_param(a.known, m[0].words(), skipped(m[0].words())) is None,
    ensures
        asks(a.known, m[0].words(), Asked::Call { request: q, pages: pages_of(a.known, q) }),
        new_call(a, core, x, q, pages_of(a.known, q), f, z, m, next, spaces),
{
    let w = m[0].words();
    let p = message_place(a.known, x)->0;
    let asked = choose|q: Asked| #[trigger] asks(a.known, w, q) && match q {
        Asked::Answer { ret } => {
            &&& next matches Next::Return(r) && r@ == code(RETURN_OK) && z == a
            &&& m == seq![m[0], Moved::Write { page: p.page, offset: p.offset + 8, words: answer_words(w, ret) }]
        },
        Asked::Call { request, pages } => new_call(a, core, x, request, pages, f, z, m, next, spaces),
    };
    asked->request
}

proof fn good_buffers_are_not_too_large(k: Known, w: Seq<u64>, q: Request)
    requires
        buffers_fit(k, w),
        asks(k, w, Asked::Call { request: q, pages: pages_of(k, q) }),
    ensures
        !too_large(q),
{
    let skip = skipped(w);
    assert forall|i: int| 0 <= i < PARAMS implies !(#[trigger] q.param(i) matches Param::Memory { offset, size, .. } && offset % PAGE + size > REGION) by {
        assert(param_at(k, w, skip, i) is Ok);
        if !(q is Close) {
            assert(q.param(i) == param_at(k, w, skip, i)->Ok_0);
        }
    }
}

/// An open with the UUID of the TA, good parameters and a free session gets into the TA, or waits for it.
pub proof fn good_open_is_accepted(
    a: Kernel,
    core: usize,
    x: [u64; 8],
    f: Frame,
    z: Kernel,
    m: Seq<Moved>,
    next: Next,
    spaces: Spaces,
    o: int,
) -> (q: Request)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        can_start(a, core, x),
        has_rpc_room(x),
        is_for_ta(a.known, x, m),
        low(m[0].words()[0]) == CMD_OPEN_SESSION,
        open_is_good(m[0].words(), high(m[0].words()[3])),
        m[0].words().subrange(5, 7) == a.calls.built_in.uuid@,
        wrong_param(a.known, m[0].words(), 2) is None,
        buffers_fit(a.known, m[0].words()),
        MEMORIES <= o < INSTANCE && a.threads.objs[o].phase == Phase::Free,
    ensures
        q matches Request::Open { uuid, params } && uuid == a.calls.built_in.uuid && params_of(a.known, m[0].words(), 2, params),
        accepted(a, z, core, x, q, if a.threads.objs[INSTANCE as int].phase == Phase::Free { ENTER_CREATE } else { ENTER_OPEN }, m, next),
{
    let q = good_form_is_a_call(a, core, x, f, z, m, next, spaces);
    good_buffers_are_not_too_large(a.known, m[0].words(), q);
    let entry = if a.threads.objs[INSTANCE as int].phase == Phase::Free { ENTER_CREATE } else { ENTER_OPEN };
    assert(q->uuid =~= a.calls.built_in.uuid);
    good_call_is_accepted(a, core, x, q, pages_of(a.known, q), f, z, m, next, spaces, entry);
    q
}

/// An invoke with the handle of a live session and good parameters gets into the TA, or waits for it.
pub proof fn good_invoke_is_accepted(
    a: Kernel,
    core: usize,
    x: [u64; 8],
    f: Frame,
    z: Kernel,
    m: Seq<Moved>,
    next: Next,
    spaces: Spaces,
) -> (q: Request)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        can_start(a, core, x),
        has_rpc_room(x),
        is_for_ta(a.known, x, m),
        low(m[0].words()[0]) == CMD_INVOKE_COMMAND,
        high(m[0].words()[3]) <= PARAMS,
        forall|i: int| 0 <= i < high(m[0].words()[3]) ==> attr_is_valid(#[trigger] m[0].words()[4 + 4 * i]),
        wrong_param(a.known, m[0].words(), 0) is None,
        buffers_fit(a.known, m[0].words()),
        live_session(a.threads, low(m[0].words()[1])) matches Some(o) && a.threads.objs[o].parent is Some,
    ensures
        q matches Request::Invoke { session, command, params } && session == low(m[0].words()[1]) && command == high(m[0].words()[0]) && params_of(
            a.known,
            m[0].words(),
            0,
            params,
        ),
        accepted(a, z, core, x, q, ENTER_INVOKE, m, next),
{
    let q = good_form_is_a_call(a, core, x, f, z, m, next, spaces);
    good_buffers_are_not_too_large(a.known, m[0].words(), q);
    good_call_is_accepted(a, core, x, q, pages_of(a.known, q), f, z, m, next, spaces, ENTER_INVOKE);
    q
}

/// A close with the handle of a live session gets into the TA, or waits for it.
pub proof fn good_close_is_accepted(
    a: Kernel,
    core: usize,
    x: [u64; 8],
    f: Frame,
    z: Kernel,
    m: Seq<Moved>,
    next: Next,
    spaces: Spaces,
) -> (q: Request)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        can_start(a, core, x),
        has_rpc_room(x),
        is_for_ta(a.known, x, m),
        low(m[0].words()[0]) == CMD_CLOSE_SESSION,
        high(m[0].words()[3]) == 0,
        live_session(a.threads, low(m[0].words()[1])) matches Some(o) && a.threads.objs[o].parent is Some,
    ensures
        q == (Request::Close { session: low(m[0].words()[1]) }),
        accepted(a, z, core, x, q, ENTER_CLOSE, m, next),
{
    let q = good_form_is_a_call(a, core, x, f, z, m, next, spaces);
    good_call_is_accepted(a, core, x, q, pages_of(a.known, q), f, z, m, next, spaces, ENTER_CLOSE);
    q
}

proof fn refused_open_is_answered(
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
)
    requires
        between_steps(a),
        core < CORES,
        a.threads.cores[core as int] is None,
        m.len() > 0,
        new_call(a, core, x, q, pages, f, z, m, next, spaces),
        first(a.threads, a.calls, q) == (First::Refuse { code: ITEM_NOT_FOUND }),
    ensures
        next matches Next::Return(r) && r@ == code(RETURN_OK),
        z.known == a.known && z.calls == a.calls && z.pending == a.pending && z.threads.cores == a.threads.cores && z.threads.objs == a.threads.objs,
        m.len() == 2,
        m[1] is Write,
        m[1].words() == reply_words(m[0].words(), reply_of(q, End::Kernel { code: ITEM_NOT_FOUND }, 0)),
{
    let p = Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() };
    let pins = Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (p.own == Some(o) || names_memory(q, o)));
    let (u, t, todo, t2, v2) = choose|u: int, t: State, todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] starts(a, core, u, pins, t)
            &&& #[trigger] begins(t, a.calls, u, q, pages, has_rpc_room(x), todo, f, t2, v2)
            &&& only_its_own(t, a.calls, t2, v2, u)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m.skip(1), next, spaces)
        };
    assert(t.objs == a.threads.objs);
    assert(first(t, a.calls, q) == first(a.threads, a.calls, q));
    assert(t2.cores[core as int] == Some(u as usize));
    assert(call_fits(a, u));
    assert(z.calls.work =~= a.calls.work);
    assert(z.pending =~= a.pending);
    assert(z.threads.cores =~= a.threads.cores);
    assert(m.skip(1).len() == 1);
    assert(m[1] == m.skip(1)[0]);
}

/// An open with another UUID is answered at once: no such TA, session 0, and nothing has changed. This is what stage 1
/// says of each open.
pub proof fn open_session_is_answered(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        can_start(a, core, x),
        is_for_ta(a.known, x, m),
        low(m[0].words()[0]) == CMD_OPEN_SESSION,
        open_is_good(m[0].words(), high(m[0].words()[3])),
        m[0].words().subrange(5, 7) != a.calls.built_in.uuid@,
        wrong_param(a.known, m[0].words(), 2) is None,
    ensures
        next matches Next::Return(r) && r@ == code(RETURN_OK),
        z.known == a.known && z.calls == a.calls && z.pending == a.pending && z.threads.cores == a.threads.cores && z.threads.objs == a.threads.objs,
        m.len() == 2,
        m[1] is Write,
        // The header of the answer: the result, who says so, and the session.
        high(m[1].words()[1]) == ITEM_NOT_FOUND,
        low(m[1].words()[2]) == ORIGIN_TEE,
        low(m[1].words()[0]) == 0,
{
    hide(enters);
    hide(asks);
    hide(leaves);
    let q = good_form_is_a_call(a, core, x, f, z, m, next, spaces);
    assert(q is Open && q->uuid != a.calls.built_in.uuid) by {
        reveal(asks);
    }
    assert(m.len() > 0) by {
        reveal(enters);
    }
    refused_open_is_answered(a, core, x, q, pages_of(a.known, q), f, z, m, next, spaces);
    header_of_reply(m[0].words(), reply_of(q, End::Kernel { code: ITEM_NOT_FOUND }, 0));
}

proof fn header_of_reply(w: Seq<u64>, r: Reply)
    ensures
        high(reply_words(w, r)[1]) == r.ret,
        low(reply_words(w, r)[2]) == r.origin,
        low(reply_words(w, r)[0]) == if low(w[0]) == CMD_OPEN_SESSION { r.session } else { low(w[1]) },
{
    let words = reply_words(w, r);
    assert(words[0] == pair(if low(w[0]) == CMD_OPEN_SESSION { r.session } else { low(w[1]) }, high(w[1])));
    assert(words[1] == pair(low(w[2]), r.ret));
    assert(words[2] == pair(r.origin, high(w[3])));
}

/// The answer of a TA arrives as it is: the result, who says so, the handle of a new session, and two words or one size
/// for each output. All else is as Linux sent it.
pub proof fn reply_arrives(w: Seq<u64>, r: Reply, i: int)
    requires
        w.len() >= 4 + 4 * high(w[3]),
        0 <= i < PARAMS,
        skipped(w) + i < high(w[3]),
    ensures
        ({
            let words = reply_words(w, r);
            let at = 4 * (skipped(w) + i);
            &&& high(words[1]) == r.ret && low(words[2]) == r.origin
            &&& low(words[0]) == if low(w[0]) == CMD_OPEN_SESSION { r.session } else { low(w[1]) }
            &&& words[3 + at] == w[4 + at] && words[6 + at] == w[7 + at]
            &&& match r.out@[i] {
                None => words[4 + at] == w[5 + at] && words[5 + at] == w[6 + at],
                Some((a, b)) => if w[4 + at] % 0x100 < 4 { words[4 + at] == a && words[5 + at] == b } else { words[4 + at] == w[5 + at] && words[5 + at] == a },
            }
        }),
{
    let words = reply_words(w, r);
    let j = skipped(w) + i;
    let from = 3 + 4 * j;
    header_of_reply(w, r);
    assert forall|n: int| 0 <= n < 4 implies #[trigger] words[from + n] == reply_word(w, r, j, n) by {
        assert((4 * j + n) / 4 == j && (4 * j + n) % 4 == n);
    }
    assert(words[from + 0] == reply_word(w, r, j, 0) && words[from + 1] == reply_word(w, r, j, 1) && words[from + 2] == reply_word(w, r, j, 2) && words[from + 3]
        == reply_word(w, r, j, 3));
}

} // verus!
