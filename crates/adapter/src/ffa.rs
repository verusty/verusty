//! FF-A: a message of Linux is the step of `serve` between `adopt` and `sweep`.
use crate::asks::*;
use crate::config::*;
#[cfg(verus_only)]
use crate::facts::*;
#[cfg(verus_only)]
use crate::lend::*;
use crate::machine::*;
use crate::message::*;
#[cfg(verus_only)]
use crate::outcome::*;
use crate::promise::*;
use crate::ram::RamMap;
#[cfg(verus_only)]
use crate::registry::*;
#[cfg(verus_only)]
use crate::room::*;
#[cfg(verus_only)]
use crate::serve::*;
use crate::smc::*;
use crate::step::*;
use verusty_calls::calls::PARAMS;
#[cfg(verus_only)]
use verusty_calls::calls::{Calls, Request as Asking, Todo, OBJECTS};
#[cfg(verus_only)]
use verusty_calls::rules::*;
#[cfg(verus_only)]
use verusty_core::model::*;
#[cfg(verus_only)]
use verusty_space::hardware::Done;
use verusty_space::hardware::Hardware;
#[cfg(verus_only)]
use verusty_space::spaces::{free_pages_are_clear, Spaces};
use verusty_space::user::{Frame, Trap};
use vstd::prelude::*;

verus! {

/// The same call by SMC: the message lies at byte `at` of the memory with this name.
pub open spec fn call_of(id: u64, at: u32) -> Seq<u64> {
    seq![CALL_WITH_REGD_ARG as u64, id / 0x1_0000_0000, id % 0x1_0000_0000, at as u64, 0, 0, 0, 0]
}

pub open spec fn resume_of(ticket: u32) -> Seq<u64> {
    seq![RETURN_FROM_RPC as u64, 0, 0, ticket as u64, 0, 0, 0, 0]
}

/// The call is over, or never began.
pub open spec fn is_over(r: Next) -> bool {
    r matches Next::Return(w) && w@[0] != RETURN_RPC_FOREIGN_INTR && w@[0] != RETURN_RPC_CMD
}

/// Where the message lies, if the endpoint has the share.
pub open spec fn place_of(k: Known, id: u64, at: u32) -> Option<Place> {
    match named(k.all, id) {
        Some(o) => k.all[o]->0.place(at),
        None => None,
    }
}

pub proof fn call_names_its_share(k: Known, id: u64, at: u32, x: [u64; 8])
    requires
        x@ == call_of(id, at),
    ensures
        low(x[0]) == CALL_WITH_REGD_ARG,
        low(x[3]) == at,
        joined(x) == id,
        message_place(k, x) == place_of(k, id, at),
        own_memory(k, x) == named(k.all, id),
{
    assert(x[0] == x@[0] && x[1] == x@[1] && x[2] == x@[2] && x[3] == x@[3]);
}

/// The handle in parameter `i` of a message for a TA, if that is memory and was copied.
pub open spec fn handle_in(w: Seq<u64>, i: int) -> u64 {
    let j = skipped(w) + i;
    let at = HEADER_WORDS + PARAM_WORDS * j;
    if j < high(w[3]) && at + 4 <= w.len() && 5 <= w[at] % 0x100 <= 7 { w[at + 3] } else { NO_MEMORY }
}

/// The first of the two copies of the message, `n`, and the handles of its parameters. It is as long as the second one. Nothing
/// was copied if there is no such place.
pub open spec fn looked(k: Known, id: u64, at: u32, n: Seq<Moved>, ids: Seq<u64>) -> bool {
    match place_of(k, id, at) {
        Some(p) => {
            &&& n.len() == 1 && n[0] == (Moved::Read { page: p.page, offset: p.offset as int, words: n[0].words() })
            &&& n[0].words().len() == copy_words(p.room as int)
            &&& forall|i: int| 0 <= i < ids.len() ==> #[trigger] ids[i] == handle_in(n[0].words(), i)
        },
        None => n.len() == 0 && forall|i: int| 0 <= i < ids.len() ==> #[trigger] ids[i] == NO_MEMORY,
    }
}

/// From `a` to `b` only shares have come, and only such as the message names: its own, or one in `ids`.
pub open spec fn gets(a: Kernel, b: Kernel, id: u64, ids: Seq<u64>) -> bool {
    &&& only_memory(a, b)
    &&& forall|o: int| 0 <= o < MEMORIES && a.known.all[o] is Some ==> #[trigger] b.known.all[o] == a.known.all[o]
    &&& forall|o: int| 0 <= o < MEMORIES && a.known.all[o] is None ==> (#[trigger] b.known.all[o] matches Some(r) ==> r.cookie == id || ids.contains(r.cookie) && r.cookie
        != NO_MEMORY)
}

/// The pages of each share that the endpoint can count on: it has it already, or the manager lends it.
pub type Sure = spec_fn(u64) -> Option<Seq<u64>>;

pub open spec fn sure_shares<M: Manager>(a: Kernel, m: &M) -> Sure {
    |id: u64| sure_share(a, m, id)
}

/// A message takes one share of its own and one for each parameter, so the manager needs room for `PARAMS` more than this one.
pub open spec fn sure_share<M: Manager>(a: Kernel, m: &M, id: u64) -> Option<Seq<u64>> {
    if id == 0 || id == NO_MEMORY {
        None
    } else if m.held(id) is Some {
        Some(m.held(id)->0.pages)
    } else if m.is_sure() && m.room() > PARAMS && (m.lends(id) matches Some(p) && p.len() <= MOST_PAGES && forall|i: int| 0 <= i < p.len() ==> a.known.ram.normal(#[trigger] p[i])) {
        m.lends(id)
    } else {
        None
    }
}

/// The endpoint has the share `id`, and these are its pages.
pub open spec fn has_share(k: Known, id: u64, pages: Seq<u64>) -> bool {
    named(k.all, id) matches Some(o) && has_cookie(k.all, o, id) && k.all[o]->0.pages == pages && k.all[o]->0.offset == 0 && k.all[o]->0.size == pages.len() * PAGE
}

/// The share is there, or there is no room for it. For a single page there always is.
pub open spec fn comes(k: Known, sure: Sure, id: u64) -> bool {
    sure(id) matches Some(p) ==> has_share(k, id, p) || p.len() != 1 && !room_for(k.pieces, p.len() as int)
}

/// What the endpoint has under a name are the pages that the manager lends under it.
spec fn is_true_to(k: Known, sure: Sure) -> bool {
    forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] k.all[o] matches Some(r) ==> (sure(r.cookie) matches Some(p) ==> r.pages == p))
}

/// The three parts of a message: shares come, then a step as by SMC, then, if the call is over, some shares go. `n` is moved in
/// the first, `m` in the second, nothing in the third. The shares that come are that of the message and those of its parameters.
pub open spec fn in_three(
    a: Kernel,
    sure: Sure,
    b: Kernel,
    c: Kernel,
    z: Kernel,
    core: usize,
    id: u64,
    at: u32,
    f: Frame,
    n: Seq<Moved>,
    m: Seq<Moved>,
    r: Next,
    spaces: Spaces,
) -> bool {
    &&& between_steps(b) && between_steps(c)
    &&& comes(b.known, sure, id)
    &&& exists|ids: Seq<u64>|
        ids.len() == PARAMS && #[trigger] gets(a, b, id, ids) && looked(b.known, id, at, n, ids) && forall|i: int| 0 <= i < PARAMS ==> comes(b.known, sure, #[trigger] ids[i])
    &&& exists|x: [u64; 8]| x@ == call_of(id, at) && #[trigger] enters(b, core, x, f, c, m, r, spaces)
    &&& goes_back(c, z, is_over(r))
}

/// The end of each step by FF-A. `c` is as the step by SMC leaves it, with the window closed and all flushes done.
pub open spec fn goes_back(c: Kernel, z: Kernel, over: bool) -> bool {
    if over { sweeps(c, z) && none_is_idle(z) } else { z == c }
}

/// A message. `moved` is all that was moved, in this order.
pub open spec fn messaged(a: Kernel, sure: Sure, core: usize, id: u64, at: u32, f: Frame, z: Kernel, moved: Seq<Moved>, r: Next, spaces: Spaces) -> bool {
    exists|b: Kernel, c: Kernel, n: Seq<Moved>, m: Seq<Moved>| moved == n + m && #[trigger] in_three(a, sure, b, c, z, core, id, at, f, n, m, r, spaces)
}

/// A resume. What was refused changes nothing.
pub open spec fn resumed_by(a: Kernel, core: usize, ticket: u32, f: Frame, z: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces) -> bool {
    exists|x: [u64; 8], c: Kernel|
        {
            &&& x@ == resume_of(ticket) && between_steps(c)
            &&& #[trigger] enters(a, core, x, f, c, m, r, spaces)
            &&& goes_back(c, z, r matches Next::Return(w) && w@[0] == RETURN_OK)
        }
}

/// A stop of S-EL0.
pub open spec fn stopped_by(a: Kernel, core: usize, trap: Trap, f: Frame, g: Frame, z: Kernel, m: Seq<Moved>, done: Seq<Done>, r: Next, spaces: Spaces) -> bool {
    exists|c: Kernel|
        {
            &&& between_steps(c)
            &&& #[trigger] trapped(a, core, trap, f, g, c, m, done, r, spaces)
            &&& goes_back(c, z, r matches Next::Return(w) && w@[0] == RETURN_OK)
        }
}

/// Shares that come and go change nothing that `step_keeps` speaks of.
proof fn step_keeps_in_three(a: Kernel, b: Kernel, c: Kernel, z: Kernel, core: usize, r: Next, f: Frame, before: Seq<Done>, now: Seq<Done>)
    requires
        only_memory(a, b),
        only_memory(c, z),
        step_keeps(b, c, core, r, f, before, now),
        between_steps(z),
        r is User ==> c == z,
        a == b && c == z || (r is Return && core < CORES ==> c.threads.cores[core as int] is None),
    ensures
        step_keeps(a, z, core, r, f, before, now),
{
}

/// Nothing was done.
pub proof fn quiet_step(a: Kernel, core: usize, f: Frame, log: Seq<Done>)
    requires
        a.known.started ==> between_steps(a) && free_pages_are_clear(a.calls.world, log),
    ensures
        forall|r: Next| r is Return ==> #[trigger] step_keeps(a, a, core, r, f, log, log),
        moves_nothing(added_log(log, log)),
{
    quiet_log(a.calls.world, log);
}

/// What `step_keeps` says of the state after a step.
proof fn step_leaves_order(a: Kernel, z: Kernel, core: usize, r: Next, f: Frame, before: Seq<Done>, now: Seq<Done>)
    requires
        step_keeps(a, z, core, r, f, before, now),
        z.known.started,
    ensures
        between_steps(z),
        free_pages_are_clear(z.calls.world, now),
{
}

/// After an answer the core is free, or nothing has changed.
proof fn free_cores_agree(a: Kernel, z: Kernel, core: usize, r: Next, f: Frame, before: Seq<Done>, now: Seq<Done>)
    requires
        step_keeps(a, z, core, r, f, before, now),
    ensures
        r is Return && core < CORES ==> z.threads.cores[core as int] is None || z == a,
{
}

proof fn what_was_moved(a: Past, b: Past, first: nat, last: nat)
    requires
        a.when.len() == a.moved.len(),
        goes_on_from(a, b),
        synced(a, b),
        in_step(a, b, first, last),
    ensures
        moves(a, b, first, last, since(a, b)),
{
    assert(b.moved =~= a.moved + since(a, b));
}

proof fn swept_is_plain(c: Kernel, z: Kernel)
    requires
        sweeps(c, z),
    ensures
        only_memory(c, z),
        z.calls == c.calls,
        z.known.ram == c.known.ram && z.known.started == c.known.started && z.known.ffa == c.known.ffa,
{
}

proof fn only_memory_keeps_calls(a: Kernel, b: Kernel)
    requires
        only_memory(a, b),
    ensures
        a.calls == b.calls && a.known.ram == b.known.ram,
{
}

proof fn still_can_sweep(a: Kernel, b: Kernel, core: usize)
    requires
        only_memory(a, b),
        can_sweep(a, core),
    ensures
        can_sweep(b, core),
{
    let u = choose|u: int| 0 <= u < THREADS && #[trigger] a.threads.threads[u].run == Run::Free;
    assert(b.threads.threads[u].run == Run::Free);
}

proof fn first_is_got(a: Kernel, z: Kernel, id: u64, ids: Seq<u64>)
    requires
        a.known.all.len() == MEMORIES,
        adopts(a, z, id),
    ensures
        gets(a, z, id, ids),
{
}

proof fn one_more_is_got(a: Kernel, b: Kernel, z: Kernel, id: u64, ids: Seq<u64>, i: int)
    requires
        a.known.all.len() == MEMORIES,
        gets(a, b, id, ids),
        0 <= i < ids.len() && ids[i] != NO_MEMORY,
        adopts(b, z, ids[i]),
    ensures
        gets(a, z, id, ids),
{
    only_memory_adds_up(a, b, z);
    assert(ids.contains(ids[i]));
    assert forall|o: int| 0 <= o < MEMORIES && a.known.all[o] is None implies (#[trigger] z.known.all[o] matches Some(r) ==> r.cookie == id || ids.contains(r.cookie) && r.cookie != NO_MEMORY) by {
        assert(b.known.all[o] matches Some(r) ==> r.cookie == id || ids.contains(r.cookie) && r.cookie != NO_MEMORY);
    }
    assert forall|o: int| 0 <= o < MEMORIES && a.known.all[o] is Some implies #[trigger] z.known.all[o] == a.known.all[o] by {
        assert(b.known.all[o] == a.known.all[o]);
    }
}

/// One share more does not move the message. If the message was not there, no other share is asked for.
proof fn still_looked(b: Kernel, z: Kernel, id: u64, at: u32, n: Seq<Moved>, ids: Seq<u64>, other: u64)
    requires
        between_steps(b),
        between_steps(z),
        adopts(b, z, other),
        looked(b.known, id, at, n, ids),
        ids.contains(other) && other != NO_MEMORY,
    ensures
        looked(z.known, id, at, n, ids),
{
    if named(b.known.all, id) is Some {
        let o = named(b.known.all, id)->0;
        assert(has_cookie(b.known.all, o, id));
        assert(z.known.all[o] == b.known.all[o]);
        assert(has_cookie(z.known.all, o, id));
        cookie_names_one(z.known.all, o, id);
    }
}

/// Nor does a share go, and there is no more room than before.
proof fn still_comes(b: Kernel, z: Kernel, sure: Sure, id: u64, other: u64)
    requires
        between_steps(b),
        between_steps(z),
        b.known.all.len() == MEMORIES && z.known.pieces.len() == MEMORIES,
        adopts(b, z, other),
        comes(b.known, sure, id),
    ensures
        comes(z.known, sure, id),
{
    if let Some(p) = sure(id) {
        if has_share(b.known, id, p) {
            let o = named(b.known.all, id)->0;
            assert(z.known.all[o] == b.known.all[o]);
            cookie_names_one(z.known.all, o, id);
        } else if room_for(z.known.pieces, p.len() as int) {
            less_room_after(b, z, other, p.len() as int);
        }
    }
}

proof fn less_room_after(b: Kernel, z: Kernel, other: u64, len: int)
    requires
        b.known.all.len() == MEMORIES && z.known.pieces.len() == MEMORIES,
        adopts(b, z, other),
        room_for(z.known.pieces, len),
    ensures
        room_for(b.known.pieces, len),
{
    if z.known != b.known {
        let (o, m) = choose|o: int, m: Registered| #[trigger] added(b.known, z.known, o, m) && m.cookie == other;
        room_grows(z.known.pieces, o, len);
    }
}

/// What the endpoint has at first.
proof fn first_is_true<M: Manager>(a: Kernel, m: &M)
    requires
        a.known.all.len() == MEMORIES,
        agrees(a.known, m),
    ensures
        is_true_to(a.known, sure_shares(a, m)),
{
    let sure = sure_shares(a, m);
    assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] a.known.all[o] matches Some(r) ==> (sure(r.cookie) matches Some(p) ==> r.pages == p)) by {
        assert(a.known.all[o] matches Some(r) ==> is_lent(r, m.held(r.cookie)));
    }
}

/// `adopt` was asked for a share, from `b` to `z`, and from `now` to `after`. If it can be had, the endpoint has it now. `n` are
/// those that came before, since `a` and `start`.
proof fn share_comes<M: Manager>(a: Kernel, start: &M, b: Kernel, now: &M, z: Kernel, after: &M, id: u64, n: int)
    requires
        0 <= n <= PARAMS,
        between_steps(a) && between_steps(b) && between_steps(z),
        few_shares(a) && has_free_thread(a),
        only_memory(a, b),
        adopts(b, z, id),
        agrees(a.known, start) && agrees(b.known, now) && agrees(z.known, after),
        forall|o: int| 0 <= o < MEMORIES && a.known.all[o] is Some ==> #[trigger] b.known.all[o] == a.known.all[o],
        pieces_fit(b.known) && z.known.pieces.len() == MEMORIES,
        taken(b.known).len() <= taken(a.known).len() + n,
        still_lends(start, now, n),
        is_true_to(b.known, sure_shares(a, start)),
        may_do(now, id) && now.held(id) is None ==> forall|o: int| #[trigger] has_cookie(z.known.all, o, id) ==> z.known.all[o]->0.pages == now.lends(id)->0,
        will_do(b.known, now, id) && now.held(id) is None ==> exists|o: int| #[trigger] has_cookie(z.known.all, o, id) && z.known.all[o]->0.pages == now.lends(id)->0,
    ensures
        comes(z.known, sure_shares(a, start), id),
        is_true_to(z.known, sure_shares(a, start)),
{
    let sure = sure_shares(a, start);
    let (k, l) = (b.known, z.known);
    assert(sure(id) == sure_share(a, start, id));
    page_has_room(a, b);
    if now.held(id) is Some {
        let o = choose|o: int| has_cookie(k.all, o, id);
        assert(has_cookie(k.all, o, id));
        assert(k.all[o] is Some);
        assert(l.all[o] == k.all[o]);
        assert(has_cookie(l.all, o, id));
        cookie_names_one(l.all, o, id);
        assert(is_lent(l.all[o]->0, after.held(id)));
    } else if start.held(id) is Some {
        let o = choose|o: int| has_cookie(a.known.all, o, id);
        assert(has_cookie(a.known.all, o, id));
        assert(a.known.all[o] is Some);
        assert(k.all[o] == a.known.all[o]);
        assert(is_lent(k.all[o]->0, now.held(id)));
        assert(false);
    } else if let Some(p) = sure(id) {
        assert(now.lends(id) == start.lends(id));
        assert(may_do(now, id));
        if p.len() == 1 || room_for(l.pieces, p.len() as int) {
            if p.len() != 1 {
                less_room_after(b, z, id, p.len() as int);
            }
            assert(will_do(k, now, id));
            let o = choose|o: int| #[trigger] has_cookie(l.all, o, id) && l.all[o]->0.pages == now.lends(id)->0;
            cookie_names_one(l.all, o, id);
            assert(l.all[o] is Some);
            assert(is_lent(l.all[o]->0, after.held(id)));
        }
    }
    assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] l.all[o] matches Some(r) ==> (sure(r.cookie) matches Some(p) ==> r.pages == p)) by {
        if l.all[o] is Some {
            let r = l.all[o]->0;
            if k.all[o] is Some {
                assert(l.all[o] == k.all[o]);
            } else {
                assert(has_cookie(l.all, o, id) && r.cookie == id);
                if now.held(id) is Some {
                    let q = choose|q: int| has_cookie(k.all, q, id);
                    assert(has_cookie(k.all, q, id));
                    assert(k.all[q] is Some);
                    assert(l.all[q] == k.all[q]);
                    cookie_names_one(l.all, q, id);
                    cookie_names_one(l.all, o, id);
                } else if sure(id) is Some && start.held(id) is None {
                    assert(now.lends(id) == start.lends(id));
                    assert(may_do(now, id));
                }
            }
        }
    }
}

fn refuse(w0: u32) -> (r: Next)
    ensures
        r matches Next::Return(w) && w@ == code(w0),
{
    let w = [w0, 0, 0, 0];
    assert(w@ =~= code(w0));
    Next::Return(w)
}

pub proof fn only_memory_adds_up(a: Kernel, b: Kernel, c: Kernel)
    requires
        only_memory(a, b),
        only_memory(b, c),
    ensures
        only_memory(a, c),
{
    assert forall|o: int| 0 <= o < MEMORIES && #[trigger] is_pinned(a.threads, o) implies c.known.all[o] == a.known.all[o] by {
        assert(is_pinned(b.threads, o));
    }
}

pub proof fn nothing_adopted(a: Kernel)
    ensures
        only_memory(a, a),
{
}

/// By FF-A a step changes no registration. So `agrees` holds after it.
pub proof fn step_keeps_shares(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        a.known.ffa,
        enters(a, core, x, f, z, m, next, spaces),
    ensures
        z.known == a.known,
{
}

/// The core and a thread are free.
pub open spec fn can_sweep(z: Kernel, core: usize) -> bool {
    core < CORES && z.threads.cores[core as int] is None && has_free_thread(z)
}

proof fn answered_call_leaves_a_thread(b: Kernel, core: usize, u: int, p: Pending, todo: Todo, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        leaves(b, core, p, todo, z, m, next, spaces),
        is_over(next),
        core < CORES,
        b.threads.cores.len() == CORES && b.threads.threads.len() == THREADS,
        0 <= u < THREADS && b.threads.cores[core as int] == Some(u as usize),
    ensures
        can_sweep(z, core),
{
    assert(z.threads.threads[u].run == Run::Free);
}

proof fn new_call_leaves_a_thread(a: Kernel, core: usize, x: [u64; 8], q: Asking, pages: Seq<Seq<u64>>, f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        a.threads.cores.len() == CORES && a.threads.threads.len() == THREADS,
        new_call(a, core, x, q, pages, f, z, m, next, spaces),
        is_over(next),
        core < CORES,
    ensures
        can_sweep(z, core),
{
    hide(begins);
    hide(leaves);
    let p = Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() };
    let pins = Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (p.own == Some(o) || names_memory(q, o)));
    let (u, t, todo, t2, v2) = choose|u: int, t: State, todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] starts(a, core, u, pins, t)
            &&& #[trigger] begins(t, a.calls, u, q, pages, has_rpc_room(x), todo, f, t2, v2)
            &&& only_its_own(t, a.calls, t2, v2, u)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m.skip(1), next, spaces)
        };
    assert(t2.cores[core as int] == Some(u as usize));
    answered_call_leaves_a_thread(Kernel { threads: t2, calls: v2, ..a }, core, u, p, todo, z, m.skip(1), next, spaces);
}

proof fn resumed_call_leaves_a_thread(a: Kernel, core: usize, u: int, f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        a.threads.cores.len() == CORES && a.threads.threads.len() == THREADS,
        resumed(a, core, u, f, z, m, next, spaces),
        is_over(next),
        core < CORES && 0 <= u < THREADS,
    ensures
        can_sweep(z, core),
{
    hide(goes_on);
    hide(leaves);
    let (todo, t2, v2) = choose|todo: Todo, t2: State, v2: Calls| #[trigger] resumes(a, core, u, f, todo, t2, v2) && leaves(
        Kernel { threads: t2, calls: v2, ..a }, core, a.pending[u]->0, todo, z, m, next, spaces);
    assert(t2.cores[core as int] == Some(u as usize));
    answered_call_leaves_a_thread(Kernel { threads: t2, calls: v2, ..a }, core, u, a.pending[u]->0, todo, z, m, next, spaces);
}

/// After the end of a call its thread is free, so there is one for `sweep`.
pub proof fn ended_call_leaves_a_thread(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, next, spaces),
        is_over(next),
        low(x[0]) == RETURN_FROM_RPC ==> next->Return_0@[0] == RETURN_OK,
        low(x[0]) != RETURN_FROM_RPC ==> can_sweep(a, core),
    ensures
        can_sweep(z, core),
{
    hide(new_call);
    hide(resumed);
    assert(a.threads.cores.len() == CORES && a.threads.threads.len() == THREADS) by {
        reveal(fits);
    }
    if low(x[0]) == RETURN_FROM_RPC {
        resumed_call_leaves_a_thread(a, core, index_of(low(x[3])), f, z, m, next, spaces);
    } else if can_start(a, core, x) && is_for_ta(a.known, x, m) {
        let q = choose|q: Asked| #[trigger] asks(a.known, m[0].words(), q) && match q {
            Asked::Answer { ret } => {
                &&& next matches Next::Return(r) && r@ == code(RETURN_OK) && z == a
                &&& m == seq![m[0], Moved::Write { page: message_place(a.known, x)->0.page, offset: message_place(a.known, x)->0.offset + 8, words: answer_words(m[0].words(), ret) }]
            },
            Asked::Call { request, pages } => new_call(a, core, x, request, pages, f, z, m, next, spaces),
        };
        if let Asked::Call { request, pages } = q {
            new_call_leaves_a_thread(a, core, x, request, pages, f, z, m, next, spaces);
        }
    } else {
        assert(z.threads.threads == a.threads.threads && z.threads.cores == a.threads.cores);
        let u = choose|u: int| 0 <= u < THREADS && #[trigger] a.threads.threads[u].run == Run::Free;
        assert(z.threads.threads[u].run == Run::Free);
    }
}

/// The same for a stop of S-EL0.
pub proof fn trap_keeps_shares(a: Kernel, core: usize, trap: Trap, f: Frame, g: Frame, z: Kernel, m: Seq<Moved>, done: Seq<Done>, next: Next, spaces: Spaces)
    requires
        between_steps(a),
        in_user(a, core),
        trapped(a, core, trap, f, g, z, m, done, next, spaces),
    ensures
        z.known == a.known,
        next matches Next::Return(w) && w@[0] == RETURN_OK ==> can_sweep(z, core),
{
    hide(traps);
    hide(leaves);
    let u = running_call(a, core);
    let (todo, t2, v2) = choose|todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] traps(a.threads, a.calls, u, trap, f, todo, g, t2, v2, done)
            &&& only_its_own(a.threads, a.calls, t2, v2, u)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, a.pending[u]->0, todo, z, m, next, spaces)
        };
    assert(z.known == a.known) by {
        reveal(leaves);
    }
    assert(a.threads.cores.len() == CORES && a.threads.threads.len() == THREADS) by {
        reveal(fits);
    }
    if next matches Next::Return(w) && w@[0] == RETURN_OK {
        assert(t2.cores[core as int] == Some(u as usize));
        answered_call_leaves_a_thread(Kernel { threads: t2, calls: v2, ..a }, core, u, a.pending[u]->0, todo, z, m, next, spaces);
    }
}

/// The answer of a step as `serve` gives it, in w3 to w7.
pub open spec fn told(w: Seq<u32>) -> Seq<u32> {
    if w[0] == RETURN_OK {
        seq![0, 0, 0, 0, 0]
    } else if w[0] == RETURN_RPC_FOREIGN_INTR {
        seq![0, 2, 0, 0, w[3]]
    } else if w[0] == RETURN_RPC_CMD {
        seq![0, 1, 0, 0, w[3]]
    } else if w[0] == RETURN_ETHREAD_LIMIT {
        seq![TEE_ERROR_BUSY, 0, 0, 0, 0]
    } else {
        seq![TEE_ERROR_BAD_PARAMETERS, 0, 0, 0, 0]
    }
}

pub fn tell(w: [u32; 4]) -> (r: [u32; 5])
    ensures
        r@ == told(w@),
{
    let r = if w[0] == RETURN_OK {
        [0, 0, 0, 0, 0]
    } else if w[0] == RETURN_RPC_FOREIGN_INTR {
        [0, 2, 0, 0, w[3]]
    } else if w[0] == RETURN_RPC_CMD {
        [0, 1, 0, 0, w[3]]
    } else if w[0] == RETURN_ETHREAD_LIMIT {
        [TEE_ERROR_BUSY, 0, 0, 0, 0]
    } else {
        [TEE_ERROR_BAD_PARAMETERS, 0, 0, 0, 0]
    };
    assert(r@ =~= told(w@));
    r
}

impl Adapter {
    /// The way to Linux that TF-A has.
    pub fn by_ffa(&self) -> (r: bool)
        ensures
            r == self.kernel().known.ffa,
    {
        self.ffa
    }

    /// A call uses this share.
    pub fn uses(&self, id: u64) -> (r: bool)
        requires
            self.whole(),
        ensures
            r == exists|o: int| has_cookie(self.kernel().known.all, o, id),
    {
        let ghost all = self.kernel().known.all;
        proof {
            self.registry.registry_is_sound();
        }
        match self.registry.find(id) {
            Some((o, _)) => {
                assert(has_cookie(all, o as int, id));
                true
            },
            None => false,
        }
    }

    /// What is normal memory, for the manager.
    pub fn memory(&self) -> (r: &RamMap)
        requires
            self.whole(),
        ensures
            r.wf(),
            r@ == self.kernel().known.ram,
    {
        &self.map
    }

    /// The kernel's page for copies.
    pub fn copied(&self) -> (r: &[u64; PAGE_WORDS])
        ensures
            r@ == self.copy_spec(),
    {
        &self.copy
    }

    pub open(crate) spec fn copy_spec(&self) -> Seq<u64> {
        self.copy@
    }

    /// Between two steps, for the manager: one copy of the first `words` words of a page of Linux. False, and nothing done, if it
    /// is no normal memory.
    pub fn read_page<G: Glue, H: Hardware>(&mut self, page: u64, words: usize, glue: &mut G, hw: Ghost<&H>) -> (r: bool)
        requires
            old(self).ready(hw@),
            old(self).kernel().known.started,
            words <= PAGE_WORDS,
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).ready(hw@),
            final(self).kernel() == old(self).kernel(),
            final(self).tables() == old(self).tables(),
            r == old(self).kernel().known.ram.normal(page),
            moves(
                old(glue).past(),
                final(glue).past(),
                old(self).window_spec().changes(),
                final(self).window_spec().changes(),
                if r { seq![Moved::Read { page, offset: 0, words: final(self).copy_spec().take(words as int) }] } else { Seq::empty() },
            ),
    {
        let ghost a = *self;
        let r = self.fetch(page, 0, words, glue);
        proof {
            self.fits_as(a);
            assert(self.threads() == a.threads());
        }
        r
    }

    /// The other way, for the list of partitions.
    pub fn write_page<G: Glue, H: Hardware>(&mut self, page: u64, words: &[u64; 3], glue: &mut G, hw: Ghost<&H>)
        requires
            old(self).ready(hw@),
            old(self).kernel().known.started,
            old(self).kernel().known.ram.normal(page),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).ready(hw@),
            final(self).kernel() == old(self).kernel(),
            final(self).tables() == old(self).tables(),
            moves(
                old(glue).past(),
                final(glue).past(),
                old(self).window_spec().changes(),
                final(self).window_spec().changes(),
                seq![Moved::Write { page, offset: 0, words: words@ }],
            ),
    {
        let ghost a = *self;
        self.copy[0] = words[0];
        self.copy[1] = words[1];
        self.copy[2] = words[2];
        assert(self.copy@.take(3) =~= words@);
        self.put(page, 0, 3, glue);
        proof {
            self.fits_as(a);
            assert(self.threads() == a.threads());
        }
    }

    /// The names of the memory that the message uses, from a copy of its own. This only says what to ask the manager for:
    /// the step makes another copy, and decides from that alone.
    fn look_ahead<G: Glue>(&mut self, id: u64, at: u32, glue: &mut G) -> (r: [u64; PARAMS])
        requires
            old(self).whole(),
            old(self).known().started,
            between_steps(old(self).kernel()),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).whole(),
            *final(self) == (Adapter { window: final(self).window, copy: final(self).copy, ..*old(self) }),
            exists|n: Seq<Moved>| #[trigger] looked(old(self).known(), id, at, n, r@) && moves(
                old(glue).past(),
                final(glue).past(),
                old(self).window.changes(),
                final(self).window.changes(),
                n,
            ),
    {
        let mut r = [NO_MEMORY; PARAMS];
        proof {
            nothing_moves(glue.past(), self.window.changes());
            self.registry.registry_is_sound();
        }
        let obj = match self.registry.find(id) {
            Some((obj, _)) => obj,
            None => {
                assert(looked(self.known(), id, at, Seq::empty(), r@));
                return r;
            },
        };
        proof {
            assert(self.known().all[obj as int] is Some);
            cookie_names_one(self.known().all, obj as int, id);
        }
        let place = match self.registry.locate(obj, at) {
            Some(place) => place,
            None => {
                assert(looked(self.known(), id, at, Seq::empty(), r@));
                return r;
            },
        };
        proof {
            place_is_good(self.known(), obj as int, at);
        }
        let left = place.room / 8;
        let words = if left < COPY_WORDS { left } else { COPY_WORDS };
        let ghost a = *self;
        let _read = self.fetch(place.page, place.offset, words, glue);
        assert(_read);
        proof {
            self.fits_as(a);
            assert(self.threads() == a.threads());
        }
        let skip = if low_half(self.copy[0]) == CMD_OPEN_SESSION { 2usize } else { 0 };
        let n = high_half(self.copy[3]);
        let mut i: usize = 0;
        while i < PARAMS
            invariant
                i <= PARAMS,
                skip <= 2,
                words <= COPY_WORDS,
                words >= 4,
                skip == skipped(self.copy@),
                n == high(self.copy@[3]),
                forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == handle_in(self.copy@.take(words as int), j),
                forall|j: int| i <= j < PARAMS ==> #[trigger] r@[j] == NO_MEMORY,
            decreases PARAMS - i,
        {
            let ghost whole = self.copy@.take(words as int);
            assert(whole[0] == self.copy@[0] && whole[3] == self.copy@[3]);
            let w = HEADER_WORDS + PARAM_WORDS * (skip + i);
            let kind = self.copy[w] % 0x100;
            if ((skip + i) as u32) < n && w + 4 <= words && 5 <= kind && kind <= 7 {
                r[i] = self.copy[w + 3];
            }
            i += 1;
        }
        proof {
            let n = seq![Moved::Read { page: place.page, offset: place.offset as int, words: self.copy@.take(words as int) }];
            assert(looked(a.known(), id, at, n, r@));
        }
        r
    }

    /// What `message`, `go_on` and `stopped` need and leave.
    pub open spec fn is_ready_with<H: Hardware, M: Manager>(&self, hw: &H, lender: &M) -> bool {
        &&& self.ready(hw) && self.kernel().known.started && self.kernel().known.ffa
        &&& lender.wf() && agrees(self.kernel().known, lender)
        &&& few_shares(self.kernel())
    }

    /// For `page_has_room`.
    proof fn pieces_do_fit(&self)
        requires
            self.whole(),
        ensures
            pieces_fit(self.known()),
    {
        self.registry.registry_is_sound();
        self.registry.pieces_are_sound();
        let k = self.known();
        assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] k.all[o] is Some <==> k.pieces[o] is Some) by {
            assert(k.all[o] == self.registry@[o]);
        }
        assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] k.pieces[o] matches Some(p) ==> p.len > 0 && 0 <= p.first && p.first + p.len <= end_for(p.len)) by {
            let m = k.all[o];
            assert(m == self.registry@[o]);
            assert(m is Some ==> good_range(m->0.offset, m->0.size));
        }
    }

    /// Gets the shares of a message: its own, and those that it names. False, and nothing done, if no thread is free for it.
    #[verifier::spinoff_prover]
    fn prepare<G: Glue, M: Manager>(&mut self, core: usize, id: u64, at: u32, glue: &mut G, lender: &mut M) -> (r: bool)
        requires
            old(self).whole(),
            old(self).known().started && old(self).known().ffa,
            between_steps(old(self).kernel()),
            few_shares(old(self).kernel()),
            old(lender).wf(),
            agrees(old(self).known(), old(lender)),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).whole(),
            final(self).known().started && final(self).known().ffa,
            between_steps(final(self).kernel()),
            final(lender).wf(),
            agrees(final(self).known(), final(lender)),
            final(lender).rest() == old(lender).rest(),
            r == can_sweep(old(self).kernel(), core),
            taken(final(self).known()).len() <= taken(old(self).known()).len() + 5,
            r ==> comes(final(self).known(), sure_shares(old(self).kernel(), old(lender)), id),
            !r ==> final(self).kernel() == old(self).kernel() && final(glue).past() == old(glue).past() && final(self).window == old(self).window,
            r ==> exists|n: Seq<Moved>, ids: Seq<u64>|
                {
                    &&& ids.len() == PARAMS && #[trigger] gets(old(self).kernel(), final(self).kernel(), id, ids)
                    &&& #[trigger] looked(final(self).known(), id, at, n, ids)
                    &&& forall|i: int| 0 <= i < PARAMS ==> comes(final(self).known(), sure_shares(old(self).kernel(), old(lender)), #[trigger] ids[i])
                    &&& moves(old(glue).past(), final(glue).past(), old(self).window.changes(), final(self).window.changes(), n)
                },
    {
        hide(between_steps);
        hide(only_memory);
        hide(moves);
        let ghost a = self.kernel();
        let ghost start = *lender;
        let ghost sure = sure_shares(a, &start);
        proof {
            self.registry.registry_is_sound();
            self.pieces_do_fit();
            first_is_true(a, &start);
        }
        if !self.adopt(core, id, lender) {
            return false;
        }
        let ghost k = *self;
        proof {
            one_more_is_taken(a, self.kernel(), id);
            nothing_adopted(a);
            self.pieces_do_fit();
            share_comes(a, &start, a, &start, self.kernel(), lender, id, 0);
        }
        let ids = self.look_ahead(id, at, glue);
        let ghost n = choose|n: Seq<Moved>| #[trigger] looked(k.known(), id, at, n, ids@) && moves(
            old(glue).past(),
            glue.past(),
            old(self).window.changes(),
            self.window.changes(),
            n,
        );
        proof {
            self.fits_as(k);
            assert(self.kernel() == k.kernel());
            first_is_got(a, self.kernel(), id, ids@);
        }
        let ghost window = self.window;
        let mut i: usize = 0;
        while i < PARAMS
            invariant
                i <= PARAMS,
                self.whole(),
                self.known().started && self.known().ffa,
                between_steps(self.kernel()),
                lender.wf(),
                agrees(self.known(), lender),
                lender.rest() == old(lender).rest(),
                ids@.len() == PARAMS,
                gets(a, self.kernel(), id, ids@),
                looked(self.known(), id, at, n, ids@),
                self.window == window,
                a.known.all.len() == MEMORIES,
                taken(self.known()).len() <= taken(a.known).len() + 1 + i,
                between_steps(a) && few_shares(a) && can_sweep(a, core),
                agrees(a.known, &start),
                sure == sure_shares(a, &start),
                still_lends(&start, lender, 1 + i),
                is_true_to(self.known(), sure),
                comes(self.known(), sure, id),
                forall|j: int| 0 <= j < i ==> comes(self.known(), sure, #[trigger] ids@[j]),
            decreases PARAMS - i,
        {
            if ids[i] != NO_MEMORY {
                let ghost b = self.kernel();
                let ghost now = *lender;
                proof {
                    self.registry.registry_is_sound();
                    self.pieces_do_fit();
                    still_can_sweep(a, b, core);
                }
                let _more = self.adopt(core, ids[i], lender);
                proof {
                    self.pieces_do_fit();
                    share_comes(a, &start, b, &now, self.kernel(), lender, ids@[i as int], 1 + i);
                    still_comes(b, self.kernel(), sure, id, ids@[i as int]);
                    assert forall|j: int| 0 <= j < i implies comes(self.known(), sure, #[trigger] ids@[j]) by {
                        still_comes(b, self.kernel(), sure, ids@[j], ids@[i as int]);
                    }
                    one_more_is_got(a, b, self.kernel(), id, ids@, i as int);
                    one_more_is_taken(b, self.kernel(), ids@[i as int]);
                    still_looked(b, self.kernel(), id, at, n, ids@, ids@[i as int]);
                }
            }
            i += 1;
        }
        true
    }

    /// A call: the message lies at byte `at` of the share `id`.
    #[verifier::spinoff_prover]
    pub fn message<G: Glue, H: Hardware, M: Manager>(
        &mut self,
        core: usize,
        id: u64,
        at: u32,
        frame: &mut Frame,
        glue: &mut G,
        hw: &mut H,
        lender: &mut M,
    ) -> (r: Next)
        requires
            old(self).is_ready_with(old(hw), old(lender)),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).is_ready_with(final(hw), final(lender)),
            final(lender).rest() == old(lender).rest(),
            final(self).kernel().known.ram == old(self).kernel().known.ram,
            if can_sweep(old(self).kernel(), core) {
                messaged(
                    old(self).kernel(),
                    sure_shares(old(self).kernel(), old(lender)),
                    core,
                    id,
                    at,
                    *final(frame),
                    final(self).kernel(),
                    since(old(glue).past(), final(glue).past()),
                    r,
                    final(self).tables(),
                )
            } else {
                &&& r matches Next::Return(w) && w@ == code(RETURN_ETHREAD_LIMIT)
                &&& final(self).kernel() == old(self).kernel() && since(old(glue).past(), final(glue).past()).len() == 0
            },
            step_keeps(old(self).kernel(), final(self).kernel(), core, r, *final(frame), old(hw).log(), final(hw).log()),
            moves_nothing(added_log(old(hw).log(), final(hw).log())),
            goes_on_from(old(glue).past(), final(glue).past()),
            synced(old(glue).past(), final(glue).past()),
            in_step(old(glue).past(), final(glue).past(), old(self).window_spec().changes(), final(self).window_spec().changes()),
    {
        hide(enters);
        hide(between_steps);
        hide(sweeps);
        hide(only_memory);
        hide(none_is_idle);
        hide(synced);
        hide(in_step);
        hide(looked);
        hide(step_keeps);
        hide(few_shares);
        hide(has_share);
        hide(comes);
        let ghost a = self.kernel();
        let ghost sure = sure_shares(a, lender);
        let ghost past = glue.past();
        let ghost changes = self.window.changes();
        if !self.prepare(core, id, at, glue, lender) {
            proof {
                nothing_moves(past, changes);
                quiet_step(a, core, *frame, hw.log());
            }
            return refuse(RETURN_ETHREAD_LIMIT);
        }
        let ghost b = self.kernel();
        let ghost middle = glue.past();
        let ghost before = self.window.changes();
        let ghost log = hw.log();
        let ghost (n, ids) = choose|n: Seq<Moved>, ids: Seq<u64>|
            {
                &&& ids.len() == PARAMS && #[trigger] gets(a, b, id, ids)
                &&& #[trigger] looked(b.known, id, at, n, ids)
                &&& forall|i: int| 0 <= i < PARAMS ==> comes(b.known, sure, #[trigger] ids[i])
                &&& moves(past, middle, changes, before, n)
            };
        proof {
            still_can_sweep(a, b, core);
            only_memory_keeps_calls(a, b);
        }
        let x = [CALL_WITH_REGD_ARG as u64, id / 0x1_0000_0000, id % 0x1_0000_0000, at as u64, 0, 0, 0, 0];
        assert(x@ =~= call_of(id, at));
        let r = self.enter(core, x, frame, glue, hw);
        let ghost c = self.kernel();
        let ghost m = since(middle, glue.past());
        let ghost spaces = self.tables();
        proof {
            step_keeps_shares(b, core, x, *frame, c, m, r, spaces);
            step_leaves_order(b, c, core, r, *frame, log, hw.log());
            what_was_moved(middle, glue.past(), before, self.window.changes());
            moves_add_up(past, middle, glue.past(), changes, before, self.window.changes(), n, m);
            assert(since(past, glue.past()) =~= n + m);
        }
        let over = match r {
            Next::Return(w) => w[0] != RETURN_RPC_FOREIGN_INTR && w[0] != RETURN_RPC_CMD,
            Next::User { .. } => false,
        };
        if over {
            proof {
                ended_call_leaves_a_thread(b, core, x, *frame, c, m, r, spaces);
            }
            self.sweep(core, lender);
            proof {
                swept_is_plain(c, self.kernel());
                few_are_left(self.kernel());
            }
        } else {
            proof {
                nothing_adopted(c);
                call_names_its_share(b.known, id, at, x);
                let u = message_opens_one(b, core, x, *frame, c, m, r, spaces);
                still_few(a, b, c, Some(u));
            }
        }
        proof {
            let z = self.kernel();
            assert(in_three(a, sure, b, c, z, core, id, at, *frame, n, m, r, spaces));
            assert(messaged(a, sure, core, id, at, *frame, z, n + m, r, spaces));
            free_cores_agree(b, c, core, r, *frame, log, hw.log());
            step_keeps_in_three(a, b, c, z, core, r, *frame, log, hw.log());
        }
        r
    }

    /// Linux resumes a call.
    #[verifier::spinoff_prover]
    pub fn go_on<G: Glue, H: Hardware, M: Manager>(&mut self, core: usize, ticket: u32, frame: &mut Frame, glue: &mut G, hw: &mut H, lender: &mut M) -> (r: Next)
        requires
            old(self).is_ready_with(old(hw), old(lender)),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).is_ready_with(final(hw), final(lender)),
            final(lender).rest() == old(lender).rest(),
            final(self).kernel().known.ram == old(self).kernel().known.ram,
            resumed_by(old(self).kernel(), core, ticket, *final(frame), final(self).kernel(), since(old(glue).past(), final(glue).past()), r, final(self).tables()),
            step_keeps(old(self).kernel(), final(self).kernel(), core, r, *final(frame), old(hw).log(), final(hw).log()),
            moves_nothing(added_log(old(hw).log(), final(hw).log())),
            goes_on_from(old(glue).past(), final(glue).past()),
            synced(old(glue).past(), final(glue).past()),
            in_step(old(glue).past(), final(glue).past(), old(self).window_spec().changes(), final(self).window_spec().changes()),
    {
        hide(enters);
        hide(between_steps);
        hide(sweeps);
        hide(only_memory);
        hide(none_is_idle);
        hide(synced);
        hide(in_step);
        hide(step_keeps);
        hide(few_shares);
        let ghost a = self.kernel();
        let ghost past = glue.past();
        let ghost log = hw.log();
        let x = [RETURN_FROM_RPC as u64, 0, 0, ticket as u64, 0, 0, 0, 0];
        assert(x@ =~= resume_of(ticket));
        let r = self.enter(core, x, frame, glue, hw);
        let ghost c = self.kernel();
        let ghost m = since(past, glue.past());
        let ghost spaces = self.tables();
        proof {
            step_keeps_shares(a, core, x, *frame, c, m, r, spaces);
            step_leaves_order(a, c, core, r, *frame, log, hw.log());
        }
        let done = match r {
            Next::Return(w) => w[0] == RETURN_OK,
            Next::User { .. } => false,
        };
        if done {
            proof {
                ended_call_leaves_a_thread(a, core, x, *frame, c, m, r, spaces);
            }
            self.sweep(core, lender);
            proof {
                swept_is_plain(c, self.kernel());
                few_are_left(self.kernel());
            }
        } else {
            proof {
                nothing_adopted(c);
                resume_closes_none(a, core, x, *frame, c, m, r, spaces);
                still_few(a, a, c, None);
            }
        }
        proof {
            let z = self.kernel();
            nothing_adopted(a);
            assert(resumed_by(a, core, ticket, *frame, z, m, r, spaces));
            free_cores_agree(a, c, core, r, *frame, log, hw.log());
            step_keeps_in_three(a, a, c, z, core, r, *frame, log, hw.log());
        }
        r
    }

    /// S-EL0 has stopped, as in `trap`.
    #[verifier::spinoff_prover]
    pub fn stopped<G: Glue, H: Hardware, M: Manager>(&mut self, core: usize, trap: Trap, frame: &mut Frame, glue: &mut G, hw: &mut H, lender: &mut M) -> (r: Next)
        requires
            old(self).is_ready_with(old(hw), old(lender)),
            in_user(old(self).kernel(), core),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).is_ready_with(final(hw), final(lender)),
            final(lender).rest() == old(lender).rest(),
            final(self).kernel().known.ram == old(self).kernel().known.ram,
            stopped_by(old(self).kernel(), core, trap, *old(frame), *final(frame), final(self).kernel(), since(old(glue).past(), final(glue).past()),
                added_log(old(hw).log(), final(hw).log()), r, final(self).tables()),
            step_keeps(old(self).kernel(), final(self).kernel(), core, r, *final(frame), old(hw).log(), final(hw).log()),
            goes_on_from(old(glue).past(), final(glue).past()),
            synced(old(glue).past(), final(glue).past()),
            in_step(old(glue).past(), final(glue).past(), old(self).window_spec().changes(), final(self).window_spec().changes()),
    {
        hide(trapped);
        hide(between_steps);
        hide(sweeps);
        hide(only_memory);
        hide(none_is_idle);
        hide(synced);
        hide(in_step);
        hide(step_keeps);
        hide(few_shares);
        let ghost a = self.kernel();
        let ghost f = *frame;
        let ghost past = glue.past();
        let ghost log = hw.log();
        let r = self.trap(core, trap, frame, glue, hw);
        let ghost c = self.kernel();
        let ghost m = since(past, glue.past());
        let ghost spaces = self.tables();
        proof {
            trap_keeps_shares(a, core, trap, f, *frame, c, m, added_log(log, hw.log()), r, spaces);
            step_leaves_order(a, c, core, r, *frame, log, hw.log());
        }
        let done = match r {
            Next::Return(w) => w[0] == RETURN_OK,
            Next::User { .. } => false,
        };
        if done {
            self.sweep(core, lender);
            proof {
                swept_is_plain(c, self.kernel());
                few_are_left(self.kernel());
            }
        } else {
            proof {
                nothing_adopted(c);
                trap_closes_none(a, core, trap, f, *frame, c, m, added_log(log, hw.log()), r, spaces);
                still_few(a, a, c, None);
            }
        }
        proof {
            let z = self.kernel();
            nothing_adopted(a);
            assert(stopped_by(a, core, trap, f, *frame, z, m, added_log(log, hw.log()), r, spaces));
            free_cores_agree(a, c, core, r, *frame, log, hw.log());
            step_keeps_in_three(a, a, c, z, core, r, *frame, log, hw.log());
        }
        r
    }
}

} // verus!
