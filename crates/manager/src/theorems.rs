//! What follows from `called` and `has_stopped`, the definitions of a step by FF-A. Only for proofs.
//!
//! What a client gets is in the middle of a message, a step as by SMC. So `verusty_adapter::facts` says of `Heard::middle`
//! what docs/ADAPTER.md says of calls.
use crate::abi::{Answer, *};
use crate::descriptor::*;
use crate::handle::*;
use crate::shares::*;
use crate::spmc::*;
use crate::table::*;
use verusty_adapter::config::*;
use verusty_adapter::facts::*;
use verusty_adapter::ffa::*;
use verusty_adapter::held::*;
use verusty_adapter::lend::*;
use verusty_adapter::outcome::*;
use verusty_adapter::promise::*;
use verusty_adapter::ram::Ram;
use verusty_adapter::registry::{has_cookie, Place};
use verusty_adapter::smc::*;
use verusty_adapter::step::*;
use verusty_calls::calls::PARAMS;
use verusty_core::model::*;
use verusty_space::hardware::Done;
use verusty_space::spaces::Spaces;
use verusty_space::user::{Frame, Trap};
use verusty_space::world::{Memory, Reach};
use vstd::prelude::*;

verus! {

/// What Linux hears of a call by FF-A, and where it comes from.
pub ghost struct Heard {
    pub answer: Answer,
    /// For the rows of the endpoint: what its step says, the way out, and the step in the middle.
    pub said: Said,
    pub next: Next,
    pub middle: Middle,
}

pub open spec fn is_of_endpoint(r: Row) -> bool {
    r is Calls || r is Resumes
}

/// The manager's own answers. Of numbers they hold only handles and how many bytes Linux has sent.
pub open spec fn manager_says(z: Book, q: Answer) -> bool {
    match q {
        Answer::Reply { w } => {
            ||| w@ == seq![1u32, 0, 0, 0, 0]
            ||| w@ == seq![0u32, 1, 0, 0, 0]
            ||| w@ == seq![0u32, 4, 1, 0, 0]
            ||| w@ == seq![0u32, 0, 0, 0, 0]
            ||| w@ == seq![0xffff_fffcu32, 0, 0, 0, 0]
            ||| w@ == seq![0xffff_0006u32, 0, 0, 0, 0]
        },
        Answer::Failed { code } => code == NOT_SUPPORTED || code == INVALID_PARAMETERS || code == NO_MEMORY || code == DENIED,
        Answer::Shared { id } => z.table.contains_key(id) || run_of(id) is Some,
        Answer::More { id, sent } => z.part matches Some(p) && p.id == id && p.sent == sent,
        _ => true,
    }
}

/// All eight registers are those of one `Answer`, or Linux gets none since the TA runs. For a call and a resume they hold
/// one of five forms, `is_told`, and all that is written is `said`. In every other case the manager answers, and the only thing
/// that it ever writes are 24 constant bytes in the buffer of Linux.
pub proof fn answer_says_only_this(a: Whole, sure: Sure, core: usize, x: Seq<u64>, f: Frame, m: Seq<Moved>, z: Whole, r: Step, spaces: Spaces) -> (h: Heard)
    requires
        between_steps(a.kernel),
        a.kernel.known.started,
        called(a, sure, core, x, f, m, z, r, spaces),
    ensures
        r is User ==> is_of_endpoint(row_of(a, x)),
        r is Return ==> is_answer(r, h.answer),
        match row_of(a, x) {
            Row::Calls { id, at } => {
                &&& passes_on(r, h.next)
                &&& r is Return ==> (h.answer matches Answer::Reply { w } && is_told(w@))
                &&& can_sweep(a.kernel, core) ==> {
                    &&& m == h.middle.n + h.middle.m && none_written(h.middle.n)
                    &&& in_three(a.kernel, sure, h.middle.b, h.middle.c, z.kernel, core, id, at, f, h.middle.n, h.middle.m, h.next, spaces)
                    &&& enters(h.middle.b, core, h.middle.x, f, h.middle.c, h.middle.m, h.next, spaces)
                    &&& message_says(h.said, h.middle.b, brought(h.middle.b, h.middle.x, h.middle.m), h.middle.m, h.next)
                }
                &&& !can_sweep(a.kernel, core) ==> m.len() == 0 && z == a
            },
            Row::Resumes { ticket } => {
                &&& passes_on(r, h.next)
                &&& r is Return ==> (h.answer matches Answer::Reply { w } && is_told(w@))
                &&& resume_says(h.said, a.kernel, ticket, m, h.next)
            },
            row => {
                &&& manager_says(z.book, h.answer)
                &&& forall|i: int| 0 <= i < m.len() && #[trigger] m[i] is Write ==> row is Lists && m == seq![
                    Moved::Write { page: a.boxes->0.rx, offset: 0, words: PARTITIONS@ },
                ]
            },
        },
{
    hide(enters);
    hide(message_says);
    hide(in_three);
    let none = arbitrary::<Middle>();
    match row_of(a, x) {
        Row::Calls { id, at } => {
            let next = choose|next: Next| #[trigger] passes_on(r, next) && if can_sweep(a.kernel, core) {
                messaged(a.kernel, sure, core, id, at, f, z.kernel, m, next, spaces)
            } else {
                (next matches Next::Return(w) && w@ == code(RETURN_ETHREAD_LIMIT)) && z == a && m.len() == 0
            };
            if can_sweep(a.kernel, core) {
                let t = message_is_a_step(a.kernel, sure, core, id, at, f, z.kernel, m, next, spaces);
                assert(t.x[0] == t.x@[0]);
                let s = message_says_only(t.b, core, t.x, f, t.c, t.m, next, spaces);
                first_copies_only_read(a.kernel, sure, core, id, at, f, z.kernel, t, next, spaces);
                message_is_told(s, t.b, brought(t.b, t.x, t.m), t.m, next);
                Heard { answer: reply_in(r, next), said: s, next, middle: t }
            } else {
                told_code_is_little(RETURN_ETHREAD_LIMIT);
                Heard { answer: reply_in(r, next), said: Said::Refused { code: RETURN_ETHREAD_LIMIT }, next, middle: none }
            }
        },
        Row::Resumes { ticket } => {
            let next = choose|next: Next| #[trigger] passes_on(r, next) && resumed_by(a.kernel, core, ticket, f, z.kernel, m, next, spaces);
            let t = resume_is_a_step(a.kernel, core, ticket, f, z.kernel, m, next, spaces);
            let s = resume_says_only(a.kernel, core, t.x, f, t.c, m, next, spaces);
            resume_is_told(s, a.kernel, ticket, m, next);
            Heard { answer: reply_in(r, next), said: s, next, middle: t }
        },
        _ => {
            let q = choose|q: Answer| #[trigger] is_answer(r, q) && managed(a, x, m, z, q);
            Heard { answer: q, said: Said::Nothing, next: arbitrary(), middle: none }
        },
    }
}

spec fn reply_in(r: Step, next: Next) -> Answer {
    Answer::Reply { w: choose|v: [u32; 5]| v@ == told(next->Return_0@) && #[trigger] is_answer(r, Answer::Reply { w: v }) }
}

proof fn first_copies_only_read(a: Kernel, sure: Sure, core: usize, id: u64, at: u32, f: Frame, z: Kernel, t: Middle, r: Next, spaces: Spaces)
    requires
        in_three(a, sure, t.b, t.c, z, core, id, at, f, t.n, t.m, r, spaces),
    ensures
        none_written(t.n),
{
}

proof fn message_is_told(s: Said, b: Kernel, p: Pending, m: Seq<Moved>, r: Next)
    requires
        message_says(s, b, p, m, r),
    ensures
        r matches Next::Return(w) ==> is_told(told(w@)),
{
    match s {
        Said::Nothing => {},
        Said::Refused { code } => told_code_is_little(code),
        Said::Result { .. } => told_code_is_little(RETURN_OK),
        Said::OfCall { thread: u, what } => {
            let serial = b.threads.threads[u].serial;
            told_is_little(what, number(u, serial) as u32, u, serial);
        },
    }
}

proof fn resume_is_told(s: Said, a: Kernel, ticket: u32, m: Seq<Moved>, r: Next)
    requires
        resume_says(s, a, ticket, m, r),
        a.threads.threads.len() == THREADS,
    ensures
        r matches Next::Return(w) ==> is_told(told(w@)),
{
    match s {
        Said::Refused { code } => told_code_is_little(code),
        Said::OfCall { thread: u, what } => {
            let serial = a.threads.threads[u].serial + 1;
            told_is_little(what, number(u, serial) as u32, u, serial);
        },
        _ => {},
    }
}

/// The same when S-EL0 stops: whatever a TA did, Linux learns one `Released`, or nothing.
pub proof fn stop_says_only_this(a: Whole, core: usize, trap: Trap, f: Frame, g: Frame, z: Whole, m: Seq<Moved>, done: Seq<Done>, r: Step, spaces: Spaces) -> (h: (
    Option<Released>,
    Answer,
    Next,
))
    requires
        between_steps(a.kernel),
        a.kernel.known.ffa,
        in_user(a.kernel, core),
        has_stopped(a, core, trap, f, g, z, m, done, r, spaces),
    ensures
        ({
            let u = a.kernel.threads.cores[core as int]->0 as int;
            &&& passes_on(r, h.2)
            &&& match h.0 {
                None => r is User && m.len() == 0,
                Some(e) => {
                    &&& is_answer(r, h.1) && (h.1 matches Answer::Reply { w } && is_told(w@))
                    &&& says_only(e, a.kernel.pending[u]->0, number(u, a.kernel.threads.threads[u].serial) as u32, m, h.2)
                },
            }
        }),
{
    hide(trapped);
    let next = choose|next: Next| #[trigger] passes_on(r, next) && stopped_by(a.kernel, core, trap, f, g, z.kernel, m, done, next, spaces);
    let c = choose|c: Kernel| between_steps(c) && #[trigger] trapped(a.kernel, core, trap, f, g, c, m, done, next, spaces);
    let e = one_way_out(a.kernel, core, trap, f, g, c, m, done, next, spaces);
    let u = running_call(a.kernel, core);
    if let Some(what) = e {
        let serial = a.kernel.threads.threads[u].serial;
        told_is_little(what, number(u, serial) as u32, u, serial);
    }
    (e, reply_in(r, next), next)
}

/// An error of the manager changes nothing and writes nothing, but an unfinished share may be gone.
pub proof fn refusal_keeps_all(a: Whole, sure: Sure, core: usize, x: Seq<u64>, f: Frame, m: Seq<Moved>, z: Whole, r: Step, spaces: Spaces)
    requires
        called(a, sure, core, x, f, m, z, r, spaces),
        r matches Step::Return(y) && y[0] == ERROR,
    ensures
        z.kernel == a.kernel && z.boxes == a.boxes,
        z.book == a.book || z.book == (Book { part: None, ..a.book }),
        none_written(m),
{
    let y = r->Return_0@;
    match row_of(a, x) {
        Row::Calls { .. } | Row::Resumes { .. } => {
            assert(false);
        },
        _ => {
            let q = choose|q: Answer| #[trigger] is_answer(r, q) && managed(a, x, m, z, q);
            assert(y == words_of(q));
            assert(q is Failed);
        },
    }
}

/// A call or a resume that the endpoint refused, in w3, has changed no call and no session, and has written nothing.
pub proof fn refused_call_changes_no_call(a: Whole, sure: Sure, core: usize, x: Seq<u64>, f: Frame, m: Seq<Moved>, z: Whole, r: Step, spaces: Spaces)
    requires
        between_steps(a.kernel),
        a.kernel.known.started,
        called(a, sure, core, x, f, m, z, r, spaces),
        is_of_endpoint(row_of(a, x)),
        r matches Step::Return(y) && y[3] != 0,
    ensures
        only_held(a, z),
        no_call_changed(a.kernel, z.kernel, m),
{
    hide(messaged);
    hide(resumed_by);
    hide(between_steps);
    hide(row_of);
    hide(can_sweep);
    let y = r->Return_0@;
    match row_of(a, x) {
        Row::Calls { id, at } => {
            let next = choose|next: Next| #[trigger] passes_on(r, next) && if can_sweep(a.kernel, core) {
                messaged(a.kernel, sure, core, id, at, f, z.kernel, m, next, spaces)
            } else {
                (next matches Next::Return(w) && w@ == code(RETURN_ETHREAD_LIMIT)) && z == a && m.len() == 0
            };
            assert(y[3] == told(next->Return_0@)[0] as u64);
            if can_sweep(a.kernel, core) {
                refused_message_changes_no_call(a.kernel, sure, core, id, at, f, z.kernel, m, next, spaces);
            }
        },
        Row::Resumes { ticket } => {
            let next = choose|next: Next| #[trigger] passes_on(r, next) && resumed_by(a.kernel, core, ticket, f, z.kernel, m, next, spaces);
            assert(y[3] == told(next->Return_0@)[0] as u64);
            refused_resume_changes_nothing(a.kernel, core, ticket, f, z.kernel, m, next, spaces);
        },
        _ => {},
    }
}

pub open spec fn no_call_changed(a: Kernel, z: Kernel, m: Seq<Moved>) -> bool {
    &&& z.calls == a.calls && z.pending == a.pending
    &&& z.threads.cores == a.threads.cores && z.threads.threads == a.threads.threads
    &&& none_written(m)
}

proof fn refused_resume_changes_nothing(a: Kernel, core: usize, ticket: u32, f: Frame, z: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces)
    requires
        resumed_by(a, core, ticket, f, z, m, r, spaces),
        r matches Next::Return(w) && w@[0] != RETURN_OK && !is_rpc(w@[0]),
    ensures
        no_call_changed(a, z, m),
{
    hide(enters);
    hide(between_steps);
    let t = resume_is_a_step(a, core, ticket, f, z, m, r, spaces);
    refused_step_changes_nothing(a, core, t.x, f, t.c, m, r, spaces);
}

/// Whatever Linux asks of the manager, the endpoint keeps what it has, and all its calls. Only its own calls take memory and
/// give it back.
pub proof fn manager_keeps_its_promise(a: Whole, sure: Sure, core: usize, x: Seq<u64>, f: Frame, m: Seq<Moved>, z: Whole, r: Step, spaces: Spaces)
    requires
        called(a, sure, core, x, f, m, z, r, spaces),
        !is_of_endpoint(row_of(a, x)),
    ensures
        z.kernel == a.kernel,
        z.book.held == a.book.held,
        // To reclaim it is refused.
        row_of(a, x) matches Row::Reclaims { id } && pages_of(a.book, id) is Some && a.book.held.contains_key(id) ==> z == a && is_answer(r, Answer::Failed { code: DENIED }),
{
}

/// The endpoint for its part leaves the shares of Linux, finished or not, and the buffers as they are.
pub proof fn endpoint_keeps_the_book(a: Whole, sure: Sure, core: usize, x: Seq<u64>, f: Frame, m: Seq<Moved>, z: Whole, r: Step, spaces: Spaces)
    requires
        called(a, sure, core, x, f, m, z, r, spaces),
        is_of_endpoint(row_of(a, x)),
    ensures
        z.boxes == a.boxes && z.book.table == a.book.table && z.book.part == a.book.part,
{
}

/// After the end of a call, which Linux sees as 0 in w3 and w4, no memory is idle. So `idle_holds_nothing` holds.
pub proof fn end_leaves_nothing_idle(a: Whole, sure: Sure, core: usize, x: Seq<u64>, f: Frame, m: Seq<Moved>, z: Whole, r: Step, spaces: Spaces)
    requires
        called(a, sure, core, x, f, m, z, r, spaces),
        is_of_endpoint(row_of(a, x)),
        r matches Step::Return(y) && y[3] == 0 && y[4] == 0,
    ensures
        none_is_idle(z.kernel),
{
    hide(enters);
    let y = r->Return_0@;
    match row_of(a, x) {
        Row::Calls { id, at } => {
            let next = choose|next: Next| #[trigger] passes_on(r, next) && if can_sweep(a.kernel, core) {
                messaged(a.kernel, sure, core, id, at, f, z.kernel, m, next, spaces)
            } else {
                (next matches Next::Return(w) && w@ == code(RETURN_ETHREAD_LIMIT)) && z == a && m.len() == 0
            };
            assert(y[3] == told(next->Return_0@)[0] as u64 && y[4] == told(next->Return_0@)[1] as u64);
        },
        Row::Resumes { ticket } => {
            let next = choose|next: Next| #[trigger] passes_on(r, next) && resumed_by(a.kernel, core, ticket, f, z.kernel, m, next, spaces);
            assert(y[3] == told(next->Return_0@)[0] as u64 && y[4] == told(next->Return_0@)[1] as u64);
        },
        _ => {},
    }
}

/// The same after the last stop of a call.
pub proof fn last_stop_leaves_nothing_idle(a: Whole, core: usize, trap: Trap, f: Frame, g: Frame, z: Whole, m: Seq<Moved>, done: Seq<Done>, r: Step, spaces: Spaces)
    requires
        a.kernel.known.ffa,
        has_stopped(a, core, trap, f, g, z, m, done, r, spaces),
        r matches Step::Return(y) && y[3] == 0 && y[4] == 0,
    ensures
        none_is_idle(z.kernel),
{
    hide(trapped);
    let y = r->Return_0@;
    let next = choose|next: Next| #[trigger] passes_on(r, next) && stopped_by(a.kernel, core, trap, f, g, z.kernel, m, done, next, spaces);
    assert(y[3] == told(next->Return_0@)[0] as u64 && y[4] == told(next->Return_0@)[1] as u64);
}

/// After the end of a call the endpoint has only memory that an open call uses. `r` is the registration and the thread.
pub proof fn idle_holds_nothing(z: Whole, id: u64) -> (r: (int, int))
    requires
        between_steps(z.kernel),
        held_agrees(z.kernel.known, z.book.held),
        none_is_idle(z.kernel),
        z.book.held.contains_key(id),
    ensures
        has_cookie(z.kernel.known.all, r.0, id),
        verusty_adapter::held::is_used_by(z.kernel, r.0, r.1),
{
    let o = choose|o: int| has_cookie(z.kernel.known.all, o, id);
    assert(has_cookie(z.kernel.known.all, o, id));
    (o, kept_is_used(z.kernel, o))
}

/// Between two steps, so also when memory goes back: each page of Linux that a space maps belongs to a share that the endpoint
/// has, and Linux cannot reclaim that.
pub proof fn mapped_is_held(z: Whole, s: int, va: u64) -> (id: u64)
    requires
        between_steps(z.kernel),
        held_agrees(z.kernel.known, z.book.held),
        z.kernel.calls.world.reach(s, va) matches Reach::User { memory: Memory::Normal(_), .. },
    ensures
        z.book.held.contains_key(id) && z.book.held[id].pages.contains(z.kernel.calls.world.reach(s, va)->User_memory->Normal_0),
        exists|o: int| #[trigger] has_cookie(z.kernel.known.all, o, id) && is_pinned(z.kernel.threads, o),
{
    let o = mapped_is_registered(z.kernel, s, va);
    let r = z.kernel.known.all[o]->0;
    assert(has_cookie(z.kernel.known.all, o, r.cookie));
    r.cookie
}

/// A message in one page of a share that Linux has, with a free thread and a free core: it is read. No other client can use
/// up the room for it, by shares or by open calls. `Spmc::share_is_sure` says when `sure` has it.
pub proof fn message_has_room(a: Whole, sure: Sure, page: u64, core: usize, x: Seq<u64>, f: Frame, m: Seq<Moved>, z: Whole, r: Step, spaces: Spaces) -> (t: Middle)
    requires
        a.kernel.known.started,
        called(a, sure, core, x, f, m, z, r, spaces),
        can_sweep(a.kernel, core),
        row_of(a, x) matches Row::Calls { id, at } && sure(id) == Some(seq![page]) && at % 8 == 0 && at + 32 <= PAGE,
    ensures
        ({
            let at = row_of(a, x)->Calls_at;
            let p = Place { page, offset: at as usize, room: (PAGE - at) as usize };
            can_start(t.b, core, t.x) && message_place(t.b.known, t.x) == Some(p) && reads_message(p, t.m) && m == t.n + t.m
        }),
{
    hide(messaged);
    hide(enters);
    let (id, at) = (row_of(a, x)->Calls_id, row_of(a, x)->Calls_at);
    let next = choose|next: Next| #[trigger] passes_on(r, next) && messaged(a.kernel, sure, core, id, at, f, z.kernel, m, next, spaces);
    verusty_adapter::held::message_has_room(a.kernel, sure, page, core, id, at, f, z.kernel, m, next, spaces)
}

/// Parameter `i` of a message that is read, if Linux does not change it between the two copies: the step finds the share that it
/// names, with all its pages, or there is no room for so many. For a single page there always is, as for the message.
pub proof fn parameter_has_room(a: Whole, sure: Sure, core: usize, x: Seq<u64>, f: Frame, m: Seq<Moved>, z: Whole, r: Step, spaces: Spaces, i: int) -> (t: Middle)
    requires
        called(a, sure, core, x, f, m, z, r, spaces),
        can_sweep(a.kernel, core),
        row_of(a, x) is Calls,
        0 <= i < PARAMS,
    ensures
        m == t.n + t.m,
        can_start(t.b, core, t.x) ==> t.n.len() == 1 && t.m.len() > 0 && t.n[0].page() == t.m[0].page() && t.n[0].offset() == t.m[0].offset()
            && t.n[0].words().len() == t.m[0].words().len(),
        can_start(t.b, core, t.x) && t.n[0] == t.m[0] ==> gets_parameter(t.b.known, sure, t.m[0].words(), i),
{
    hide(messaged);
    hide(enters);
    hide(in_three);
    let (id, at) = (row_of(a, x)->Calls_id, row_of(a, x)->Calls_at);
    let next = choose|next: Next| #[trigger] passes_on(r, next) && messaged(a.kernel, sure, core, id, at, f, z.kernel, m, next, spaces);
    verusty_adapter::held::parameter_has_room(a.kernel, sure, core, id, at, f, z.kernel, m, next, spaces, i)
}

// ---- Sharing

/// One call that brings a fragment: the state before and after it, its registers, what was moved, and the way out.
pub ghost struct Brought {
    pub a: Spmc,
    pub z: Spmc,
    pub x: Seq<u64>,
    pub m: Seq<Moved>,
    pub r: Step,
}

/// What the answer says of the share.
pub open spec fn shared_in(r: Step) -> Shared {
    let y = r->Return_0@;
    if y[0] == SUCCESS {
        Shared::Done { id: (y[2] + y[3] * 0x1_0000_0000) as u64 }
    } else if y[0] == MEM_FRAG_RX {
        Shared::More { id: (y[1] + y[2] * 0x1_0000_0000) as u64, sent: y[3] as u32 }
    } else {
        Shared::Refused { code: y[2] as u32 as i32 }
    }
}

/// The fragment, with the words that were copied.
pub open spec fn sent_by(c: Brought) -> Sent {
    Sent {
        words: c.m[0].words(),
        here: match row_of(c.a.whole(), c.x) {
            Row::Shares { here, .. } => here,
            Row::SendsMore { here, .. } => here,
            _ => 0,
        },
        before: c.a.whole().book,
        after: c.z.whole().book,
        answer: shared_in(c.r),
    }
}

pub open spec fn all_sent(c: Seq<Brought>) -> Seq<Sent> {
    Seq::new(c.len(), |i: int| sent_by(c[i]))
}

/// The calls of one share, each as the contract of `Spmc::call` says. Whatever came between two of them has left the unfinished
/// share alone.
pub open spec fn bring_a_share(c: Seq<Brought>, total: u32, ram: Ram) -> bool {
    &&& c.len() > 0 && (row_of(c[0].a.whole(), c[0].x) matches Row::Shares { total: t, .. } && t == total)
    &&& numbers_well(&c[0].a, &c[0].z, c[0].x, c[0].m, c[0].r)
    &&& forall|i: int| 0 <= i < c.len() ==> (#[trigger] c[i]).a.whole().kernel.known.ram == ram
    &&& forall|i: int| 0 < i < c.len() ==> #[trigger] brings_more(c, i)
}

pub open spec fn brings_more(c: Seq<Brought>, i: int) -> bool {
    &&& c[i].a.whole().book.part == c[i - 1].z.whole().book.part
    &&& shared_in(c[i - 1].r) matches Shared::More { id, .. } && (row_of(c[i].a.whole(), c[i].x) matches Row::SendsMore { id: j, .. } && j == id)
    &&& exists|q: Answer| #[trigger] is_answer(c[i].r, q) && managed(c[i].a.whole(), c[i].x, c[i].m, c[i].z.whole(), q)
}

proof fn answer_tells_all(r: Step, s: Shared)
    requires
        is_answer(r, answer_to(s)),
    ensures
        shared_in(r) == s,
{
    let y = r->Return_0@;
    assert(y == words_of(answer_to(s)));
    match s {
        Shared::Done { id } => assert(y[2] + y[3] * 0x1_0000_0000 == id),
        Shared::More { id, .. } => assert(y[1] + y[2] * 0x1_0000_0000 == id),
        Shared::Refused { code } => assert(code as u32 as u64 as u32 as i32 == code) by (bit_vector),
    }
}

/// So all that is said of fragments holds for calls, `listed_share_is_what_was_sent` too.
pub proof fn calls_bring_fragments(c: Seq<Brought>, total: u32, ram: Ram)
    requires
        bring_a_share(c, total, ram),
    ensures
        are_sent(all_sent(c), total, ram),
        refused_only_if_full(&c[0].a.table(), all_sent(c)[0].words, total, all_sent(c)[0].here, all_sent(c)[0].answer),
{
    let s = all_sent(c);
    let (a, z) = (c[0].a, c[0].z);
    assert(row_of(c[0].a.whole(), c[0].x) is Shares);
    let q = choose|q: Answer| #[trigger] is_answer(c[0].r, q) && shared_well(&a, &z, c[0].x, c[0].m, q);
    if let Row::Shares { tx, total: t, here } = row_of(a.whole(), c[0].x) {
        let (w, e) = choose|w: Seq<u64>, e: Shared|
            copied_from(tx, here, w, c[0].m) && #[trigger] begun(a.whole().book, w, total, here, a.whole().kernel.known.ram, z.whole().book, e) && q == answer_to(e)
                && refused_only_if_full(&a.table(), w, total, here, e) && numbered(a.table().given(), z.table().given(), e);
        answer_tells_all(c[0].r, e);
        only_copied_words_begin(a.whole().book, w, total, here, ram, z.whole().book, e);
        assert(s[0] == sent_by(c[0]));
    }
    assert forall|i: int| 0 < i < s.len() implies #[trigger] continues(s, i, ram) by {
        assert(brings_more(c, i));
        assert(c[i].a.whole().kernel.known.ram == ram);
        assert(s[i] == sent_by(c[i]) && s[i - 1] == sent_by(c[i - 1]));
        let q = choose|q: Answer| #[trigger] is_answer(c[i].r, q) && managed(c[i].a.whole(), c[i].x, c[i].m, c[i].z.whole(), q);
        if let Row::SendsMore { tx, id, here } = row_of(c[i].a.whole(), c[i].x) {
            let (b, y) = (c[i].a.whole().book, c[i].z.whole().book);
            let (w, e) = choose|w: Seq<u64>, e: Shared| copied_from(tx, here, w, c[i].m) && #[trigger] went_on(b, id, w, here, ram, y, e) && q == answer_to(e);
            answer_tells_all(c[i].r, e);
            only_copied_words_go_on(b, id, w, here, ram, y, e);
        }
    }
}

/// One range of at most 1024 pages, well-formed in our copy: Linux gets a handle for just these pages, in every state, and no
/// place in the table is used. The driver's own messages are such shares.
pub proof fn one_range_always_succeeds(c: Brought, total: u32) -> (id: u64)
    requires
        numbers_well(&c.a, &c.z, c.x, c.m, c.r),
        row_of(c.a.whole(), c.x) matches Row::Shares { total: t, here, .. } && t == total && here == total,
        is_one_good_range(c.m[0].words(), total, c.a.whole().kernel.known.ram),
    ensures
        is_answer(c.r, Answer::Shared { id }),
        pages_of(c.z.whole().book, id) == Some(run(c.m[0].words()[FIRST_RANGE as int], c.m[0].words()[FIRST_RANGE + 1] as nat)),
        c.z.whole().book.table == c.a.whole().book.table,
{
    let ram = c.a.whole().kernel.known.ram;
    let one = seq![c];
    calls_bring_fragments(one, total, ram);
    let s = all_sent(one)[0];
    assert(s == sent_by(c));
    c.a.table_has_the_book();
    one_range_needs_no_room(&c.a.table(), s.words, total, ram, s.after, s.answer);
    let q = choose|q: Answer| #[trigger] is_answer(c.r, q) && shared_well(&c.a, &c.z, c.x, c.m, q);
    let e = choose|e: Shared| q == answer_to(e);
    answer_tells_all(c.r, e);
    s.answer->Done_id
}

/// If Linux sends good fragments, none is refused, and after the last one the share is there with all pages of the ranges, in
/// order. The first call needs room in the table, or no place there.
pub proof fn good_share_succeeds(c: Seq<Brought>, total: u32, ram: Ram)
    requires
        bring_a_share(c, total, ram),
        ({
            let s = all_sent(c);
            let n = s.len() as int;
            &&& head_of(s[0].words, total, s[0].here) matches Some(h) && (c[0].a.table().has_room(h.pages as int) || h.ranges == 1 && h.pages <= 1024) && pages_sent(s, n).len() <= h.pages
                && (bytes_sent(s, n) == total ==> pages_sent(s, n).len() == h.pages)
            &&& forall|i: int| 0 <= i < n ==> #[trigger] good_ranges_of(s, i, ram)
            &&& forall|i: int| 0 <= i < n ==> #[trigger] s[i].here == first_part((total - bytes_sent(s, i)) as u32)
        }),
    ensures
        ({
            let s = all_sent(c);
            let n = s.len() as int;
            &&& bytes_sent(s, n) < total ==> shared_in(c.last().r) is More
            &&& bytes_sent(s, n) == total ==> (shared_in(c.last().r) matches Shared::Done { id } && pages_of(c.last().z.whole().book, id) == Some(pages_sent(s, n)))
        }),
{
    hide(bring_a_share);
    hide(are_sent);
    hide(head_of);
    hide(row_of);
    hide(good_ranges_of);
    hide(bytes_sent);
    hide(pages_sent);
    hide(pages_of);
    hide(refused_only_if_full);
    let s = all_sent(c);
    assert(c.len() > 0) by {
        reveal(bring_a_share);
    }
    calls_bring_fragments(c, total, ram);
    c[0].a.table_has_the_book();
    assert(s[0] == sent_by(c[0]));
    fragments_succeed(&c[0].a.table(), s, total, ram);
    listed_share_is_what_was_sent(s, total, ram);
    assert(s.last() == sent_by(c.last()));
}

/// Two shares whose numbers differ get two handles, also if they are the same memory. `numbers_well` says how the numbers move:
/// only when Linux shares, and by one. So the first one comes again after 65536 shares of one range, the second one never.
pub proof fn two_shares_get_two_handles(c: Brought, d: Brought)
    requires
        numbers_well(&c.a, &c.z, c.x, c.m, c.r) && numbers_well(&d.a, &d.z, d.x, d.m, d.r),
        row_of(c.a.whole(), c.x) is Shares && row_of(d.a.whole(), d.x) is Shares,
        c.a.table().given().small != d.a.table().given().small,
        c.a.table().given().listed != d.a.table().given().listed,
        handle_in_answer(c.r) is Some && handle_in_answer(d.r) is Some,
    ensures
        handle_in_answer(c.r) != handle_in_answer(d.r),
{
    let (i, j) = (handle_in_answer(c.r)->0, handle_in_answer(d.r)->0);
    let (g, h) = (c.a.table().given(), d.a.table().given());
    let e = choose|e: Shared| #[trigger] is_answer(c.r, answer_to(e)) && numbered(g, c.z.table().given(), e);
    let f = choose|f: Shared| #[trigger] is_answer(d.r, answer_to(f)) && numbered(h, d.z.table().given(), f);
    answer_tells_all(c.r, e);
    answer_tells_all(d.r, f);
    any_run_is_small(i);
    any_run_is_small(j);
    if run_of(i) is Some && run_of(j) is Some {
        shares_differ(run_of(i)->0, run_of(j)->0, g.small, h.small);
    }
}

pub open spec fn handle_in_answer(r: Step) -> Option<u64> {
    match shared_in(r) {
        Shared::Done { id } => Some(id),
        Shared::More { id, .. } => Some(id),
        Shared::Refused { .. } => None,
    }
}

} // verus!
