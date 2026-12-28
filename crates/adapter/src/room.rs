//! By FF-A a message always finds room for the memory in which it lies. Only for proofs.
//!
//! A call brings at most five shares: that of its message, and one for each parameter. While a call goes on they stay, and
//! when one ends, all go back that no call uses. So there are at most five for each open call, `few_shares`. With a free
//! thread at most seven calls are open, which makes 35 shares, and `KEPT` places are only for single pages.
use crate::asks::*;
use crate::config::*;
use crate::facts::*;
use crate::ffa::*;
use crate::lend::*;
use crate::message::*;
use crate::outcome::*;
use crate::registry::*;
use crate::serve::*;
use crate::smc::*;
use crate::step::*;
use verusty_calls::calls::{Calls, Param, Request, *};
use verusty_calls::rules::*;
use verusty_core::invariant::inv;
use verusty_core::model::*;
use verusty_space::hardware::Done;
use verusty_space::spaces::Spaces;
use verusty_space::user::*;
use vstd::prelude::*;
use vstd::set_lib::*;

verus! {

/// Places of the registry that are taken.
pub open spec fn taken(k: Known) -> Set<int> {
    set_int_range(0, MEMORIES as int).filter(|o: int| k.all[o] is Some)
}

/// Threads that have a call.
pub open spec fn open_calls(a: Kernel) -> Set<int> {
    set_int_range(0, THREADS as int).filter(|u: int| a.calls.work[u] is Some)
}

/// True between two steps by FF-A. Five are the message and its `PARAMS` parameters.
pub open spec fn few_shares(a: Kernel) -> bool {
    taken(a.known).len() <= 5 * open_calls(a).len()
}

pub proof fn none_taken(a: Kernel)
    requires
        forall|o: int| 0 <= o < MEMORIES ==> #[trigger] a.known.all[o] is None,
    ensures
        few_shares(a),
{
    assert(taken(a.known) =~= Set::empty());
}

proof fn open_is_bounded(a: Kernel)
    ensures
        open_calls(a).len() <= THREADS,
{
    lemma_int_range(0, THREADS as int);
    lemma_len_subset(open_calls(a), set_int_range(0, THREADS as int));
}

/// One share comes at a time.
pub proof fn one_more_is_taken(a: Kernel, z: Kernel, id: u64)
    requires
        a.known.all.len() == MEMORIES,
        adopts(a, z, id),
    ensures
        taken(z.known).len() <= taken(a.known).len() + 1,
{
    if z.known != a.known {
        let (o, m) = choose|o: int, m: Registered| #[trigger] added(a.known, z.known, o, m) && m.cookie == id;
        assert(taken(z.known) =~= taken(a.known).insert(o));
    }
}

/// The step of a call that goes on: nothing went back, and one more call may be open.
pub proof fn still_few(a: Kernel, b: Kernel, c: Kernel, new: Option<int>)
    requires
        few_shares(a),
        b.calls == a.calls,
        c.known == b.known,
        taken(b.known).len() <= taken(a.known).len() + if new is Some { 5int } else { 0 },
        forall|v: int| 0 <= v < THREADS && #[trigger] b.calls.work[v] is Some ==> c.calls.work[v] is Some,
        new matches Some(u) ==> 0 <= u < THREADS && b.calls.work[u] is None && c.calls.work[u] is Some,
    ensures
        few_shares(c),
{
    match new {
        Some(u) => lemma_len_subset(open_calls(a).insert(u), open_calls(c)),
        None => lemma_len_subset(open_calls(a), open_calls(c)),
    }
}

/// Memory that the calls of the first `n` threads use.
spec fn used_below(a: Kernel, n: int) -> Set<int> {
    set_int_range(0, MEMORIES as int).filter(|o: int| exists|u: int| 0 <= u < n && #[trigger] a.threads.threads[u].pins[o])
}

spec fn open_below(a: Kernel, n: int) -> Set<int> {
    set_int_range(0, n).filter(|u: int| a.calls.work[u] is Some)
}

/// The memory of one call: of its message, and of the first `n` parameters.
spec fn memory_of(p: Pending, q: Request, n: int) -> Set<int>
    decreases n,
{
    if n <= 0 {
        match p.own {
            Some(o) => Set::empty().insert(o),
            None => Set::empty(),
        }
    } else {
        match q.param(n - 1) {
            Param::Memory { obj, .. } => memory_of(p, q, n - 1).insert(obj as int),
            _ => memory_of(p, q, n - 1),
        }
    }
}

proof fn memory_of_is_small(p: Pending, q: Request, n: int)
    requires
        0 <= n <= PARAMS,
    ensures
        memory_of(p, q, n).len() <= n + 1,
        p.own matches Some(o) ==> memory_of(p, q, n).contains(o),
        forall|i: int| 0 <= i < n ==> (#[trigger] q.param(i) matches Param::Memory { obj, .. } ==> memory_of(p, q, n).contains(obj as int)),
    decreases n,
{
    if n > 0 {
        memory_of_is_small(p, q, n - 1);
    }
}

proof fn few_are_used(a: Kernel, n: int)
    requires
        between_steps(a),
        0 <= n <= THREADS,
    ensures
        used_below(a, n).len() <= 5 * open_below(a, n).len(),
    decreases n,
{
    lemma_int_range(0, MEMORIES as int);
    lemma_int_range(0, n);
    assert(used_below(a, n).subset_of(set_int_range(0, MEMORIES as int)));
    assert(open_below(a, n).subset_of(set_int_range(0, n)));
    if n == 0 {
        assert(used_below(a, n) =~= Set::empty());
    } else {
        let u = n - 1;
        few_are_used(a, u);
        lemma_int_range(0, u);
        assert(open_below(a, u).subset_of(set_int_range(0, u)));
        assert(call_fits(a, u));
        match a.calls.work[u] {
            None => {
                assert forall|o: int| 0 <= o < MEMORIES implies !#[trigger] a.threads.threads[u].pins[o] by {
                    assert(!a.threads.holds(u, o));
                }
                assert(used_below(a, n) =~= used_below(a, u));
                assert(open_below(a, n) =~= open_below(a, u));
            },
            Some(w) => {
                let p = a.pending[u]->0;
                let mine = memory_of(p, w.request, PARAMS as int);
                memory_of_is_small(p, w.request, PARAMS as int);
                assert forall|o: int| used_below(a, n).contains(o) implies #[trigger] used_below(a, u).union(mine).contains(o) by {
                    let v = choose|v: int| 0 <= v < n && #[trigger] a.threads.threads[v].pins[o];
                    if v == u {
                        if p.own != Some(o) {
                            assert(names_memory(w.request, o));
                        }
                    }
                }
                lemma_len_subset(used_below(a, n), used_below(a, u).union(mine));
                lemma_len_union(used_below(a, u), mine);
                assert(open_below(a, n) =~= open_below(a, u).insert(u));
            },
        }
    }
}

/// After `sweep`.
pub proof fn few_are_left(a: Kernel)
    requires
        between_steps(a),
        none_is_idle(a),
    ensures
        few_shares(a),
{
    few_are_used(a, THREADS as int);
    assert(open_below(a, THREADS as int) =~= open_calls(a));
    assert forall|o: int| taken(a.known).contains(o) implies used_below(a, THREADS as int).contains(o) by {
        assert(is_pinned(a.threads, o));
    }
    lemma_len_subset(taken(a.known), used_below(a, THREADS as int));
}

/// Each entry has its piece of the pool, as `pieces_are_sound` says.
pub open spec fn pieces_fit(k: Known) -> bool {
    &&& k.all.len() == MEMORIES && k.pieces.len() == MEMORIES
    &&& forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] k.all[o] is Some <==> k.pieces[o] is Some)
    &&& forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] k.pieces[o] matches Some(p) ==> p.len > 0 && 0 <= p.first && p.first + p.len <= end_for(p.len))
    &&& longs(k.pieces) <= MEMORIES - KEPT
}

/// With a free thread one page more has room, and also after a message has brought four shares.
pub proof fn page_has_room(a: Kernel, z: Kernel)
    requires
        few_shares(a),
        between_steps(a),
        has_free_thread(a),
        taken(z.known).len() <= taken(a.known).len() + PARAMS,
        pieces_fit(z.known),
    ensures
        room_for(z.known.pieces, 1),
        exists|o: int| 0 <= o < MEMORIES && #[trigger] z.known.all[o] is None,
{
    open_is_bounded(a);
    let u = choose|u: int| 0 <= u < THREADS && #[trigger] a.threads.threads[u].run == Run::Free;
    assert(call_fits(a, u));
    lemma_int_range(0, THREADS as int);
    lemma_len_subset(open_calls(a).insert(u), set_int_range(0, THREADS as int));
    assert(!open_calls(a).contains(u));
    assert(open_calls(a).len() <= THREADS - 1);
    assert(taken(z.known).len() < KEPT);
    singles_are_taken(z.known.pieces, z.known);
    single_page_has_room(z.known);
}

proof fn singles_are_taken(pieces: Pieces, k: Known)
    requires
        pieces.len() <= MEMORIES,
        forall|o: int| 0 <= o < pieces.len() && #[trigger] pieces[o] is Some ==> k.all[o] is Some,
    ensures
        singles(pieces) <= taken(k).len(),
{
    singles_below(pieces, k);
    lemma_len_subset(taken(k).filter(|o: int| o < pieces.len()), taken(k));
}

proof fn singles_below(pieces: Pieces, k: Known)
    requires
        pieces.len() <= MEMORIES,
        forall|o: int| 0 <= o < pieces.len() && #[trigger] pieces[o] is Some ==> k.all[o] is Some,
    ensures
        singles(pieces) <= taken(k).filter(|o: int| o < pieces.len()).len(),
    decreases pieces.len(),
{
    if pieces.len() > 0 {
        let before = pieces.drop_last();
        let last = pieces.len() - 1;
        assert forall|o: int| 0 <= o < before.len() && #[trigger] before[o] is Some implies k.all[o] is Some by {
            assert(before[o] == pieces[o]);
        }
        singles_below(before, k);
        let (s, t) = (taken(k).filter(|o: int| o < before.len()), taken(k).filter(|o: int| o < pieces.len()));
        if pieces[last] is Some {
            assert(t =~= s.insert(last));
        } else {
            lemma_len_subset(s, t);
        }
    }
}

/// So whoever counts what the endpoint has, by name, finds fewer than `KEPT` too.
pub proof fn fewer_than_kept(a: Kernel, ids: Set<u64>)
    requires
        few_shares(a),
        between_steps(a),
        has_free_thread(a),
        forall|id: u64| #[trigger] ids.contains(id) ==> exists|o: int| has_cookie(a.known.all, o, id),
    ensures
        ids.len() < KEPT,
{
    open_is_bounded(a);
    let u = choose|u: int| 0 <= u < THREADS && #[trigger] a.threads.threads[u].run == Run::Free;
    assert(call_fits(a, u));
    lemma_int_range(0, THREADS as int);
    lemma_len_subset(open_calls(a).insert(u), set_int_range(0, THREADS as int));
    assert(!open_calls(a).contains(u));
    let name = |o: int| a.known.all[o]->0.cookie;
    let names = taken(a.known).map(name);
    assert forall|id: u64| #[trigger] ids.contains(id) implies names.contains(id) by {
        let o = choose|o: int| has_cookie(a.known.all, o, id);
        assert(has_cookie(a.known.all, o, id));
        assert(taken(a.known).contains(o) && name(o) == id);
        taken(a.known).lemma_map_contains(name, id);
    }
    lemma_map_size_bound(taken(a.known), names, name);
    lemma_len_subset(ids, names);
}

// ---- Which calls are open after a step

/// A message whose call goes on has opened one.
pub proof fn message_opens_one(b: Kernel, core: usize, x: [u64; 8], f: Frame, c: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces) -> (u: int)
    requires
        between_steps(b),
        can_sweep(b, core),
        enters(b, core, x, f, c, m, r, spaces),
        low(x[0]) != RETURN_FROM_RPC,
        !is_over(r),
    ensures
        0 <= u < THREADS && b.calls.work[u] is None && c.calls.work[u] is Some,
        forall|v: int| 0 <= v < THREADS && #[trigger] b.calls.work[v] is Some ==> c.calls.work[v] is Some,
{
    hide(new_call);
    let q = choose|q: Asked| #[trigger] asks(b.known, m[0].words(), q) && match q {
        Asked::Answer { ret } => {
            &&& r matches Next::Return(r) && r@ == code(RETURN_OK) && c == b
            &&& m == seq![m[0], Moved::Write { page: message_place(b.known, x)->0.page, offset: message_place(b.known, x)->0.offset + 8, words: answer_words(m[0].words(), ret) }]
        },
        Asked::Call { request, pages } => new_call(b, core, x, request, pages, f, c, m, r, spaces),
    };
    new_call_opens_one(b, core, x, q->request, q->pages, f, c, m, r, spaces)
}

proof fn new_call_opens_one(a: Kernel, core: usize, x: [u64; 8], q: Request, pages: Seq<Seq<u64>>, f: Frame, z: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces) -> (u: int)
    requires
        between_steps(a),
        new_call(a, core, x, q, pages, f, z, m, r, spaces),
        !is_over(r),
    ensures
        0 <= u < THREADS && a.calls.work[u] is None && z.calls.work[u] is Some,
        forall|v: int| 0 <= v < THREADS && #[trigger] a.calls.work[v] is Some ==> z.calls.work[v] is Some,
{
    hide(begins);
    let p = Pending { place: message_place(a.known, x)->0, own: own_memory(a.known, x), copied: m[0].words() };
    let pins = Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (p.own == Some(o) || names_memory(q, o)));
    let (u, t, todo, t2, v2) = choose|u: int, t: State, todo: Todo, t2: State, v2: Calls|
        {
            &&& #[trigger] starts(a, core, u, pins, t)
            &&& #[trigger] begins(t, a.calls, u, q, pages, has_rpc_room(x), todo, f, t2, v2)
            &&& only_its_own(t, a.calls, t2, v2, u)
            &&& leaves(Kernel { threads: t2, calls: v2, ..a }, core, p, todo, z, m.skip(1), r, spaces)
        };
    assert(call_fits(a, u));
    beginning_has_stage(t, a.calls, u, q, pages, has_rpc_room(x), todo, f, t2, v2);
    assert forall|v: int| 0 <= v < THREADS && #[trigger] a.calls.work[v] is Some implies z.calls.work[v] is Some by {
        assert(v != u ==> same_or_told(a.calls, v2, v));
    }
    u
}

/// A resume that is not the end keeps all calls open.
pub proof fn resume_closes_none(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, r: Next, spaces: Spaces)
    requires
        between_steps(a),
        enters(a, core, x, f, z, m, r, spaces),
        low(x[0]) == RETURN_FROM_RPC,
        !(r matches Next::Return(w) && w@[0] == RETURN_OK),
    ensures
        forall|v: int| 0 <= v < THREADS && #[trigger] a.calls.work[v] is Some ==> z.calls.work[v] is Some,
{
    if a.known.started && !in_user(a, core) && core < CORES && a.threads.ticket_fits(low(x[3])) {
        let u = index_of(low(x[3]));
        assert(call_fits(a, u));
        let (todo, t2, v2) = choose|todo: Todo, t2: State, v2: Calls| #[trigger] resumes(a, core, u, f, todo, t2, v2) && leaves(
            Kernel { threads: t2, calls: v2, ..a },
            core,
            a.pending[u]->0,
            todo,
            z,
            m,
            r,
            spaces,
        );
        assert(todo is Finish ==> (r matches Next::Return(w) && w@ == code(RETURN_OK)));
        assert(v2.work[u] is Some);
        assert forall|v: int| 0 <= v < THREADS && #[trigger] a.calls.work[v] is Some implies z.calls.work[v] is Some by {
            assert(v != u ==> same_or_told(a.calls, v2, v));
        }
    }
}

/// Nor does a stop of S-EL0.
pub proof fn trap_closes_none(a: Kernel, core: usize, trap: Trap, f: Frame, g: Frame, z: Kernel, m: Seq<Moved>, done: Seq<Done>, r: Next, spaces: Spaces)
    requires
        between_steps(a),
        in_user(a, core),
        trapped(a, core, trap, f, g, z, m, done, r, spaces),
        !(r matches Next::Return(w) && w@[0] == RETURN_OK),
    ensures
        forall|v: int| 0 <= v < THREADS && #[trigger] a.calls.work[v] is Some ==> z.calls.work[v] is Some,
{
    let u = running_call(a, core);
    let (todo, t2, v2) = choose|todo: Todo, t2: State, v2: Calls| #[trigger] traps(a.threads, a.calls, u, trap, f, todo, g, t2, v2, done) && only_its_own(
        a.threads,
        a.calls,
        t2,
        v2,
        u,
    ) && leaves(Kernel { threads: t2, calls: v2, ..a }, core, a.pending[u]->0, todo, z, m, r, spaces);
    assert(todo is Finish ==> (r matches Next::Return(w) && w@ == code(RETURN_OK)));
    assert(v2.work[u] is Some);
    assert forall|v: int| 0 <= v < THREADS && #[trigger] a.calls.work[v] is Some implies z.calls.work[v] is Some by {
        assert(v != u ==> same_or_told(a.calls, v2, v));
    }
}

} // verus!
