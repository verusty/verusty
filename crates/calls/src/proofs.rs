//! Why the steps of `tas` keep `fits`: what is the same for all of them. Only proofs.
use crate::calls::*;
use crate::events::*;
use crate::jobs::*;
use crate::rules::*;
use verusty_core::invariant::*;
use verusty_core::model::*;
use verusty_space::hardware::Done;
use verusty_space::spaces::*;
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

// ---- The spaces and the log of the hardware

/// What a step promises about spaces and pages.
pub open spec fn hw_good(a: World, b: World, log: Seq<Done>, now: Seq<Done>) -> bool {
    &&& b.placed_as(a) && b.ready == a.ready
    &&& log.is_prefix_of(now)
    &&& flushed_after_removal(a, b, now.skip(log.len() as int))
    &&& cleared_when_freed(a, b, now.skip(log.len() as int))
    &&& memory_stays(a, b, now.skip(log.len() as int))
    &&& free_pages_are_clear(b, now)
}

/// Pages stay clear while the hardware only touches pages that somebody owns.
pub proof fn clear_stays(a: World, b: World, log: Seq<Done>, d: Done)
    requires
        a.ready == b.ready,
        a.own == b.own,
        free_pages_are_clear(a, log),
        forall|p: int| #[trigger] touches(d, p) ==> !a.is_free(p),
    ensures
        free_pages_are_clear(b, log.push(d)),
{
    if b.ready {
        assert forall|p: int| #[trigger] b.is_free(p) implies is_clear(log.push(d), p) by {
            assert(a.is_free(p)) by {
                assert forall|s: int| 0 <= s < SPACES implies !#[trigger] a.owns(s, p) by {
                    assert(!b.owns(s, p));
                }
            }
            let i = choose|i: int| 0 <= i < log.len() && #[trigger] log[i] == (Done::Cleared { page: p }) && forall|j: int|
                i < j < log.len() ==> !#[trigger] touches(log[j], p);
            let n = log.push(d);
            assert(n[i] == (Done::Cleared { page: p }));
            assert forall|j: int| i < j < n.len() implies !#[trigger] touches(n[j], p) by {
                if j < log.len() {
                    assert(n[j] == log[j]);
                }
            }
        }
    }
}

pub proof fn nothing_done(w: World, log: Seq<Done>)
    requires
        free_pages_are_clear(w, log),
    ensures
        hw_good(w, w, log, log),
{
    assert forall|s: int| 0 <= s < SPACES implies #[trigger] grows(w, w, s) by {}
}

/// Entries only came: no flush is needed.
pub proof fn grown_is_good(a: World, b: World, log: Seq<Done>, now: Seq<Done>)
    requires
        b.placed_as(a) && b.ready == a.ready,
        log.is_prefix_of(now),
        forall|s: int| 0 <= s < SPACES ==> #[trigger] grows(a, b, s),
        free_pages_are_clear(b, now),
        a.sound(),
        now == log && b.own == a.own && b.program == a.program || forall|s: int| 0 <= s < SPACES ==> #[trigger] a.program[s] is None,
    ensures
        hw_good(a, b, log, now),
{
    let added = now.skip(log.len() as int);
    assert(cleared_when_freed(a, b, added)) by {
        assert forall|page: int| #[trigger] b.is_free(page) && !a.is_free(page) implies is_clear(added, page) by {
            let s = choose|s: int| 0 <= s < SPACES && #[trigger] a.owns(s, page);
            assert(a.space_is_sound(s));
            assert(b.owns(s, page));
        }
    }
}

/// Entries that went were flushed, and after that some only came in a space that had not lost any.
pub proof fn same_flush(a: World, b: World, s: int)
    requires
        forall|va: u64| #[trigger] a.reach(s, va) == b.reach(s, va),
    ensures
        a.flush_of(s) == b.flush_of(s),
{
    let f = |va: u64| a.reach(s, va);
    let g = |va: u64| b.reach(s, va);
    assert forall|va: u64| #[trigger] f(va) == g(va) by {
        assert(a.reach(s, va) == b.reach(s, va));
    }
    assert(f =~= g);
}

/// Both spaces end, one after the other.
pub proof fn both_end(a: World, log: Seq<Done>)
    requires
        a.sound(),
        free_pages_are_clear(a.ended(TA as int).ended(SERVICE as int), log + a.end_of(TA as int) + a.ended(TA as int).end_of(SERVICE as int)),
    ensures
        hw_good(a, a.ended(TA as int).ended(SERVICE as int), log, log + a.end_of(TA as int) + a.ended(TA as int).end_of(SERVICE as int)),
{
    let b = a.ended(TA as int);
    let c = b.ended(SERVICE as int);
    let now = log + a.end_of(TA as int) + b.end_of(SERVICE as int);
    let new = now.skip(log.len() as int);
    assert(new =~= a.end_of(TA as int) + b.end_of(SERVICE as int));
    assert(log.is_prefix_of(now));
    assert(a.space_is_sound(TA as int) && a.space_is_sound(SERVICE as int));
    assert forall|va: u64| #[trigger] b.reach(TA as int, va) == c.reach(TA as int, va) by {}
    same_flush(b, c, TA as int);
    assert(new[0] == c.flush_of(TA as int));
    assert(new[a.end_of(TA as int).len() as int] == b.end_of(SERVICE as int)[0]);
    assert(new.contains(c.flush_of(SERVICE as int)));
    assert(cleared_when_freed(a, c, new)) by {
        assert forall|page: int| #[trigger] c.is_free(page) && !a.is_free(page) implies is_clear(new, page) by {
            let s = choose|s: int| 0 <= s < SPACES && #[trigger] a.owns(s, page);
            let j = choose|j: int| 0 <= j < a.own[s].len() && a.own[s][j] == page;
            let n = if s == TA { 1 + j } else { a.end_of(TA as int).len() + 1 + j };
            assert(b.own[SERVICE as int] == a.own[SERVICE as int]);
            assert(new[n] == (Done::Cleared { page }));
            assert forall|k: int| n < k < new.len() implies !#[trigger] touches(new[k], page) by {
                let m = a.end_of(TA as int).len();
                if k < m {
                    assert(new[k] == a.end_of(TA as int)[k]);
                } else {
                    assert(new[k] == b.end_of(SERVICE as int)[k - m]);
                }
            }
        }
    }
}

pub proof fn unshare_is_good(a: World, log: Seq<Done>)
    requires
        a.sound(),
        free_pages_are_clear(a, log),
    ensures
        hw_good(a, a.unshared(TA as int), log, log.push(a.unshared(TA as int).flush_of(TA as int))),
{
    let b = a.unshared(TA as int);
    let d = b.flush_of(TA as int);
    clear_stays(a, b, log, d);
    assert(a.space_is_sound(TA as int) && a.space_is_sound(SERVICE as int));
    let new = log.push(d).skip(log.len() as int);
    assert(new[0] == d);
    assert(grows(a, b, SERVICE as int));
    same_owners(a, b);
}

/// Nobody lost a page.
pub proof fn same_owners(a: World, b: World)
    requires
        a.own == b.own,
    ensures
        forall|page: int| #[trigger] b.is_free(page) ==> a.is_free(page),
{
    assert forall|page: int| #[trigger] b.is_free(page) implies a.is_free(page) by {
        assert forall|s: int| 0 <= s < SPACES implies !#[trigger] a.owns(s, page) by {
            assert(!b.owns(s, page));
        }
    }
}

/// The numbers from `n` on, among the first `m`.
proof fn count_from(f: spec_fn(int) -> bool, n: int, m: nat)
    requires
        0 <= n,
        forall|p: int| 0 <= p < m ==> (#[trigger] f(p) <==> p >= n),
    ensures
        Seq::new(m, |p: int| p).filter(f) =~= Seq::new((if m > n { m - n } else { 0 }) as nat, |i: int| n + i),
    decreases m,
{
    reveal(Seq::filter);
    let s = Seq::new(m, |p: int| p);
    if m > 0 {
        let k = (m - 1) as nat;
        assert(s.drop_last() =~= Seq::new(k, |p: int| p));
        count_from(f, n, k);
        assert(s.last() == m - 1);
        assert(f(m - 1) <==> m - 1 >= n);
    }
}

/// With no space in use, there is enough memory for one, and then for the other.
pub proof fn enough_pages(a: World, p: Program, q: Program)
    requires
        a.sound(),
        a.program[TA as int] is None,
        a.program[SERVICE as int] is None,
        p.own() + q.own() <= SECURE_PAGES,
    ensures
        a.free().len() >= p.own(),
        a.built(TA as int, p).free().len() >= q.own(),
{
    assert(a.space_is_sound(TA as int) && a.space_is_sound(SERVICE as int));
    let f = |x: int| a.is_free(x);
    assert forall|x: int| 0 <= x < SECURE_PAGES implies (#[trigger] f(x) <==> x >= 0) by {}
    count_from(f, 0, SECURE_PAGES as nat);
    let b = a.built(TA as int, p);
    let n = p.own();
    let g = |x: int| b.is_free(x);
    assert(b.own[TA as int] =~= Seq::new(n as nat, |i: int| i));
    assert forall|x: int| 0 <= x < SECURE_PAGES implies (#[trigger] g(x) <==> x >= n) by {
        if x < n {
            assert(b.own[TA as int][x] == x);
            assert(b.owns(TA as int, x));
        } else {
            assert(!b.owns(TA as int, x) && !b.owns(SERVICE as int, x));
        }
    }
    count_from(g, n, SECURE_PAGES as nat);
}

pub proof fn built_grows(a: World, p: Program, q: Program)
    requires
        a.sound(),
        a.program[TA as int] is None,
        a.program[SERVICE as int] is None,
    ensures
        forall|s: int| 0 <= s < SPACES ==> #[trigger] grows(a, a.built(TA as int, p).built(SERVICE as int, q), s),
{
}

/// Whether the TA sees the parameters.
pub open spec fn has_params(entry: u64) -> bool {
    entry == ENTER_OPEN || entry == ENTER_INVOKE
}

/// The first `n` places as this call has them, and nothing in the others.
pub open spec fn shown(a: World, w: Work, n: int) -> World {
    World { shared: a.shared.update(TA as int, Seq::new(PLACES as nat, |i: int| if i < n { share_of(w, i) } else { None })), ..a }
}

pub open spec fn nothing_shared(a: World) -> bool {
    forall|i: int| 0 <= i < PLACES ==> #[trigger] a.shared[TA as int][i] is None
}

pub proof fn nothing_shown(a: World, w: Work)
    requires
        a.sound(),
        nothing_shared(a),
    ensures
        shown(a, w, 0) == a,
{
    assert(a.space_is_sound(TA as int));
    assert(shown(a, w, 0).shared[TA as int] =~= a.shared[TA as int]);
    assert(shown(a, w, 0).shared =~= a.shared);
}

pub proof fn shown_grows(a: World, w: Work, n: int)
    requires
        a.sound(),
        nothing_shared(a),
    ensures
        forall|s: int| 0 <= s < SPACES ==> #[trigger] grows(a, shown(a, w, n), s),
{
    assert(a.space_is_sound(TA as int));
}

/// Growth after growth.
pub proof fn grows_twice(a: World, b: World, c: World)
    requires
        forall|s: int| 0 <= s < SPACES ==> #[trigger] grows(a, b, s),
        forall|s: int| 0 <= s < SPACES ==> #[trigger] grows(b, c, s),
    ensures
        forall|s: int| 0 <= s < SPACES ==> #[trigger] grows(a, c, s),
{
    assert forall|s: int| 0 <= s < SPACES implies #[trigger] grows(a, c, s) by {
        assert(grows(a, b, s) && grows(b, c, s));
        assert forall|va: u64| !(#[trigger] a.reach(s, va) is Nothing) implies c.reach(s, va) == a.reach(s, va) by {
            assert(b.reach(s, va) == a.reach(s, va));
        }
    }
}

/// The buffers lie in their registrations.
pub open spec fn sizes_ready(q: Request, pages: Seq<Seq<u64>>) -> bool {
    pages.len() == PARAMS && forall|i: int| 0 <= i < PARAMS ==> (#[trigger] q.param(i) matches Param::Memory { offset, size, .. } ==> offset + size
        <= pages[i].len() * PAGE)
}

pub open spec fn as_obj(o: Option<usize>) -> Option<int> {
    match o {
        Some(o) => Some(o as int),
        None => None,
    }
}

pub open spec fn as_end(e: Option<(Reply, Ghost<(End, u32)>)>) -> Option<(End, u32)> {
    match e {
        Some(e) => Some(e.1@),
        None => None,
    }
}

// ---- The table and the calls

/// If nobody else is in the TA, nobody else holds anything of it.
pub proof fn empty_is_alone(t: State, v: Calls, me: int)
    requires
        fits(t, v),
        0 <= me < THREADS,
        t.objs[INSTANCE as int].inside is None || t.objs[INSTANCE as int].inside == Some(me as usize),
    ensures
        alone(t, me),
        forall|u: int| 0 <= u < THREADS && u != me ==> !#[trigger] v.is_inside(u),
{
    assert forall|u: int| 0 <= u < THREADS && u != me implies !#[trigger] v.is_inside(u) by {
        assert(thread_fits(t, v, u));
    }
    assert forall|u: int, o: int| 0 <= u < THREADS && u != me && MEMORIES <= o < OBJECTS implies !#[trigger] t.threads[u].pins[o] by {
        assert(thread_fits(t, v, u));
        assert(!v.is_inside(u));
    }
}

/// Everything that a thread in the TA relies on is still there.
pub open spec fn ta_kept(t: State, z: State) -> bool {
    &&& z.objs[INSTANCE as int] == t.objs[INSTANCE as int]
    &&& forall|o: int| MEMORIES <= o < INSTANCE && (#[trigger] t.objs[o]).parent is Some ==> z.objs[o] == t.objs[o]
}

pub open spec fn is_kept_waiting(z: State, y: Calls, u: int) -> bool {
    y.work[u] matches Some(w) && w.stage == (Stage::Waits { told: false }) ==> z.objs[INSTANCE as int].inside is Some || exists|x: int|
        0 <= x < THREADS && #[trigger] has_to_wake(y, x, u)
}

/// A step of `me` need only care for its own thread, the sessions, the instance, and those who wait.
pub proof fn rest_fits(t: State, v: Calls, z: State, y: Calls, me: int)
    requires
        fits(t, v),
        quiet(t, z, me),
        shaped(z),
        0 <= me < THREADS,
        y.work.len() == THREADS && y.sessions.len() == SESSIONS && y.world.sound(),
        forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] same_or_told(v, y, u),
        ta_kept(t, z) || t.objs[INSTANCE as int].inside is None || t.objs[INSTANCE as int].inside == Some(me as usize),
        forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] is_kept_waiting(z, y, u),
        thread_fits(z, y, me),
        forall|o: int| MEMORIES <= o < INSTANCE ==> #[trigger] session_fits(z, y, o),
        instance_fits(z, y),
    ensures
        fits(z, y),
{
    assert forall|u: int| 0 <= u < THREADS implies #[trigger] thread_fits(z, y, u) by {
        if u != me {
            assert(thread_fits(t, v, u));
            assert(same_or_told(v, y, u));
            assert(is_kept_waiting(z, y, u));
            assert(z.threads[u] == t.threads[u]);
            if v.is_inside(u) {
                let w = v.work[u]->0;
                if let Some(o) = w.stage->session {
                    assert(t.objs[o].parent is Some);
                    assert(z.objs[o] == t.objs[o]);
                }
            }
        }
    }
}

/// `y` differs from `v` only in the call of `me`.
pub proof fn step_from_parts(t: State, v: Calls, z: State, y: Calls, me: int, todo: Todo, f: Frame, log: Seq<Done>, now: Seq<Done>)
    requires
        fits(t, v),
        inv(z),
        fits(z, y),
        quiet(t, z, me),
        0 <= me < THREADS,
        y.built_in == v.built_in,
        hw_good(v.world, y.world, log, now),
        ta_kept(t, z) && y.world == v.world && (forall|o: int| MEMORIES <= o < INSTANCE && (#[trigger] t.objs[o]).parent is Some ==> y.sessions[o - MEMORIES]
            == v.sessions[o - MEMORIES]) || t.objs[INSTANCE as int].inside is None || t.objs[INSTANCE as int].inside == Some(me as usize),
        forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] same_or_told(v, y, u) && (y.work[u] != v.work[u] ==> todo == (Todo::Wake { thread: u as usize })),
        todo is Run ==> is_user(f.pstate) && y.is_inside(me),
        other_sessions_stay(t, v, z, y, me),
        starts_fresh(t, v, z, y, log, now),
    ensures
        step_is_good(t, v, z, y, me, todo, f, log, now),
{
    assert forall|u: int| 0 <= u < THREADS && u != me && #[trigger] y.work[u] != v.work[u] implies todo == (Todo::Wake { thread: u as usize }) by {
        assert(same_or_told(v, y, u));
    }
    assert(transport_stays(t, z)) by {
        assert forall|u: int| 0 <= u < THREADS implies (#[trigger] t.threads[u]).run == z.threads[u].run && t.threads[u].serial == z.threads[u].serial by {
            if u != me {
                assert(z.threads[u] == t.threads[u]);
            }
        }
        assert forall|u: int, o: int| 0 <= u < THREADS && 0 <= o < MEMORIES implies #[trigger] t.threads[u].pins[o] == z.threads[u].pins[o] by {
            if u != me {
                assert(z.threads[u] == t.threads[u]);
            } else {
                assert(z.threads[me].pins[o] == t.threads[me].pins[o]);
            }
        }
    }
}

/// The thread is out of the TA and has them all on its list.
pub proof fn all_on_the_list(z: State, v: Calls, y: Calls, me: int)
    requires
        0 <= me < THREADS,
        v.work.len() == THREADS && y.work.len() == THREADS,
        forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] y.work[u] == v.work[u],
        y.work[me] matches Some(w) && w.stage matches Stage::Tells { left, .. } && left == waiting(v),
    ensures
        forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] is_kept_waiting(z, y, u),
{
    assert forall|u: int| 0 <= u < THREADS && u != me implies #[trigger] is_kept_waiting(z, y, u) by {
        if y.work[u] matches Some(w) && w.stage == (Stage::Waits { told: false }) {
            assert(y.work[u] == v.work[u]);
            assert(waiting(v).contains(u));
            assert(has_to_wake(y, me, u));
        }
    }
}

/// `me` tells one, or answers.
pub proof fn telling_fits(t: State, v: Calls, y: Calls, me: int, todo: Todo)
    requires
        fits(t, v),
        0 <= me < THREADS,
        v.work[me] matches Some(w) && tells(y, me, w, todo),
        y == (Calls { work: y.work, ..v }),
        y.work.len() == THREADS,
        forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] same_or_told(v, y, u) && (y.work[u] != v.work[u] ==> todo == (Todo::Wake { thread: u as usize })),
    ensures
        fits(t, y),
{
    let w = v.work[me]->0;
    assert(thread_fits(t, v, me));
    assert forall|u: int| 0 <= u < THREADS && u != me implies #[trigger] is_kept_waiting(t, y, u) by {
        if y.work[u] matches Some(x) && x.stage == (Stage::Waits { told: false }) {
            assert(same_or_told(v, y, u));
            assert(y.work[u] == v.work[u]);
            assert(thread_fits(t, v, u));
            if t.objs[INSTANCE as int].inside is None {
                let x = choose|x: int| 0 <= x < THREADS && #[trigger] has_to_wake(v, x, u);
                if x == me {
                    assert(todo is Wake);
                    assert(todo->Wake_thread as int != u);
                } else {
                    assert(same_or_told(v, y, x));
                }
                assert(has_to_wake(y, x, u));
            }
        }
    }
    assert(!v.is_inside(me));
    assert(shared_now(t, y) =~= shared_now(t, v)) by {
        if let Some(u) = t.objs[INSTANCE as int].inside {
            assert(v.is_inside(u as int));
            assert(same_or_told(v, y, u as int));
        }
    }
    if let Some(u) = t.objs[INSTANCE as int].inside {
        assert(v.is_inside(u as int));
        assert(same_or_told(v, y, u as int));
    }
    assert forall|o: int| MEMORIES <= o < INSTANCE implies #[trigger] session_fits(t, y, o) by {
        assert(session_fits(t, v, o));
    }
    assert(thread_fits(t, y, me));
    rest_fits(t, v, t, y, me);
}

/// What the TA sees while `w` is in it.
pub open spec fn sees(w: Work) -> Seq<Option<Shared>> {
    Seq::new(PLACES as nat, |i: int| if w.stage matches Stage::Inside { entry, .. } && has_params(entry) { share_of(w, i) } else { None })
}

/// `me` is in the TA after the step, and the spaces are as its work asks.
pub proof fn inside_fits(t: State, v: Calls, z: State, y: Calls, me: int)
    requires
        fits(t, v),
        quiet(t, z, me),
        shaped(z),
        0 <= me < THREADS,
        t.objs[INSTANCE as int].inside is None || t.objs[INSTANCE as int].inside == Some(me as usize),
        z.objs[INSTANCE as int].inside == Some(me as usize),
        z.objs[INSTANCE as int].phase != Phase::Free,
        y.work.len() == THREADS && y.sessions.len() == SESSIONS && y.world.sound(),
        forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] y.work[u] == v.work[u],
        y.is_inside(me),
        y.built_in == v.built_in && y.world.placed_as(v.world) && y.world.ready,
        y.world.program[TA as int] == Some(v.built_in.ta) && y.world.program[SERVICE as int] == Some(v.built_in.service),
        y.world.shared[TA as int] =~= sees(y.work[me]->0),
        forall|i: int| 0 <= i < PLACES ==> #[trigger] y.world.shared[SERVICE as int][i] is None,
        y.instance matches Some(h) && z.names(h, Kind::Instance),
        thread_fits(z, y, me),
        forall|o: int| MEMORIES <= o < INSTANCE ==> #[trigger] session_fits(z, y, o),
    ensures
        fits(z, y),
{
    assert(shared_now(z, y) =~= sees(y.work[me]->0));
    rest_fits(t, v, z, y, me);
}

/// The start of a request, if it goes into the TA. As in `lets_in`.
pub open spec fn goes_in(y: Calls, thread: int, q: Request, pages: Seq<Seq<u64>>, entry: u64, session: Option<int>, todo: Todo, f: Frame) -> bool {
    &&& todo == (Todo::Run { space: TA })
    &&& y.work[thread] == Some(entered(q, pages, entry, session, None))
    &&& ta_entered(y, thread, f)
}

/// With nobody in the TA it lives or is not there, and sees nothing of Linux.
pub proof fn empty_ta(t: State, v: Calls)
    requires
        fits(t, v),
        t.objs[INSTANCE as int].inside is None,
    ensures
        nothing_shared(v.world),
        t.objs[INSTANCE as int].phase == Phase::Free <==> v.instance is None,
        t.objs[INSTANCE as int].phase == Phase::Free || t.objs[INSTANCE as int].phase == Phase::Live,
{
    assert forall|i: int| 0 <= i < PLACES implies #[trigger] v.world.shared[TA as int][i] is None by {
        assert(shared_now(t, v)[i] is None);
    }
}

/// Only the call of `me` changes, and it stays where it was: in the TA, or out of it.
pub proof fn own_work_fits(t: State, v: Calls, y: Calls, me: int)
    requires
        fits(t, v),
        0 <= me < THREADS,
        y == v.at(me, y.work[me]),
        thread_fits(t, y, me),
        y.is_inside(me) == v.is_inside(me),
        y.is_inside(me) ==> sees(y.work[me]->0) =~= sees(v.work[me]->0),
        !(v.work[me] matches Some(w) && w.stage is Tells),
    ensures
        fits(t, y),
{
    assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(t, y, k) by {
        assert(session_fits(t, v, k));
    }
    if let Some(u) = t.objs[INSTANCE as int].inside {
        assert(v.is_inside(u as int));
        assert(y.is_inside(u as int));
        assert(shared_now(t, v) =~= sees(v.work[u as int]->0));
        assert(shared_now(t, y) =~= sees(y.work[u as int]->0));
    }
    assert(shared_now(t, y) =~= shared_now(t, v));
    assert forall|u: int| 0 <= u < THREADS && u != me implies #[trigger] is_kept_waiting(t, y, u) by {
        assert(thread_fits(t, v, u));
        if t.objs[INSTANCE as int].inside is None && exists|x: int| 0 <= x < THREADS && #[trigger] has_to_wake(v, x, u) {
            let x = choose|x: int| 0 <= x < THREADS && #[trigger] has_to_wake(v, x, u);
            assert(has_to_wake(y, x, u));
        }
    }
    rest_fits(t, v, t, y, me);
}

/// `me` has left the TA, which lives on or is gone, and it has all who wait on its list.
pub proof fn outside_fits(t: State, v: Calls, z: State, y: Calls, me: int)
    requires
        fits(t, v),
        quiet(t, z, me),
        shaped(z),
        0 <= me < THREADS,
        t.objs[INSTANCE as int].inside == Some(me as usize),
        z.objs[INSTANCE as int].inside is None,
        forall|o: int| MEMORIES <= o < OBJECTS ==> !#[trigger] z.threads[me].pins[o],
        y.work.len() == THREADS && y.sessions.len() == SESSIONS && y.world.sound(),
        forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] y.work[u] == v.work[u],
        y.work[me] matches Some(w) && w.stage matches Stage::Tells { left, .. } && left == waiting(v) && w.request == v.work[me]->0.request && w.pages
            == v.work[me]->0.pages,
        y.built_in == v.built_in,
        instance_rests(z, y),
        y.world.placed_as(v.world) && y.world.ready,
        forall|o: int| MEMORIES <= o < INSTANCE ==> #[trigger] session_fits(z, y, o),
    ensures
        fits(z, y),
{
    assert(v.is_inside(me));
    assert(thread_fits(t, v, me));
    all_on_the_list(z, v, y, me);
    assert(y.world.space_is_sound(TA as int) && y.world.space_is_sound(SERVICE as int));
    assert(shared_now(z, y) =~= y.world.shared[TA as int]) by {
        assert forall|i: int| 0 <= i < PLACES implies y.world.shared[TA as int][i] is None by {}
    }
    assert forall|x: int| #[trigger] waiting(v).contains(x) implies 0 <= x < THREADS && x != me by {}
    assert(z.threads[me].run == t.threads[me].run);
    assert(params_ready(z, me, y.work[me]->0.request, y.work[me]->0.pages)) by {
        let q = y.work[me]->0.request;
        let pages = y.work[me]->0.pages;
        assert forall|i: int| 0 <= i < PARAMS implies match #[trigger] q.param(i) {
            Param::Memory { obj, offset, size, .. } => obj < MEMORIES && z.threads[me].pins[obj as int] && offset + size <= pages[i].len() * PAGE,
            _ => true,
        } by {
            if let Param::Memory { obj, .. } = q.param(i) {
                assert(t.threads[me].pins[obj as int]);
            }
        }
    }
    rest_fits(t, v, z, y, me);
}

/// The instance with nobody in it.
pub open spec fn instance_rests(z: State, y: Calls) -> bool {
    &&& nothing_shared(y.world)
    &&& forall|i: int| 0 <= i < PLACES ==> #[trigger] y.world.shared[SERVICE as int][i] is None
    &&& match y.instance {
        Some(h) => z.names(h, Kind::Instance) && z.objs[INSTANCE as int].phase == Phase::Live && y.world.program[TA as int] == Some(y.built_in.ta)
            && y.world.program[SERVICE as int] == Some(y.built_in.service),
        None => z.objs[INSTANCE as int].phase == Phase::Free && y.world.program[TA as int] is None && y.world.program[SERVICE as int] is None,
    }
}

/// The hardware did one thing that changes no table and touches no free page.
pub proof fn one_more(w: World, log: Seq<Done>, d: Done)
    requires
        free_pages_are_clear(w, log),
        forall|p: int| #[trigger] touches(d, p) ==> !w.is_free(p),
        !(d is Cleared || d is Filled),
    ensures
        hw_good(w, w, log, log.push(d)),
        log.push(d).skip(log.len() as int) == seq![d],
{
    clear_stays(w, w, log, d);
    assert(log.push(d).skip(log.len() as int) =~= seq![d]);
    assert forall|s: int| 0 <= s < SPACES implies #[trigger] grows(w, w, s) by {}
}

/// What `traps` says of a system call that neither ends the entry nor the TA.
pub open spec fn stayed(v: Calls, me: int, c: Frame, todo: Todo, g: Frame, y: Calls, done: Seq<Done>) -> bool {
    v.work[me]->0.stage matches Stage::Inside { entry, session, end, calling, .. } && (todo matches Todo::Run { space } && exists|s: Stay|
        {
            &&& #[trigger] stays(v, calling, c, g, s)
            &&& space == s.space
            &&& done == s.done
            &&& y == v.stage(me, Stage::Inside { entry, session, end, calling: s.calling, stopped: None })
        })
}

} // verus!
