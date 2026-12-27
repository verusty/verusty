//! What the model guarantees. docs/THREADS.md lists these theorems in plain words.
//!
//! Those about an `Execution` hold for every order of events on any number of cores. Those about one
//! `step` start from any state with `inv`, and `reachable_states_are_sound` says that every
//! reachable state is one.
use crate::invariant::*;
use crate::model::*;
use vstd::prelude::*;

verus! {

/// Every reachable state satisfies the invariant.
pub proof fn reachable_states_are_sound(x: Execution, n: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
    ensures
        inv(x.states[n]),
    decreases n,
{
    if n == 0 {
        init_has_inv(x.states[0]);
    } else {
        reachable_states_are_sound(x, n - 1);
        assert(x.step_at(n - 1));
        step_keeps_inv(x.states[n - 1], x.events[n - 1], x.outs[n - 1], x.states[n]);
    }
}

/// An execution goes on with any further step. `Execution` says nothing else about its events.
pub proof fn execution_goes_on(x: Execution, e: Event, out: Out, z: State) -> (y: Execution)
    requires
        x.valid(),
        step(x.states.last(), e, out, z),
    ensures
        y.valid(),
        y == (Execution { states: x.states.push(z), events: x.events.push(e), outs: x.outs.push(out) }),
{
    let y = Execution { states: x.states.push(z), events: x.events.push(e), outs: x.outs.push(out) };
    assert forall|i: int| 0 <= i < y.events.len() implies y.step_at(i) by {
        if i < x.events.len() {
            assert(x.step_at(i));
        }
    }
    y
}

// ---- 1. Cores and threads ----

/// No thread runs on two cores, no core runs two threads, and cores and threads agree on who runs
/// where.
pub proof fn one_core_one_thread(x: Execution, n: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
    ensures
        ({
            let s = x.states[n];
            &&& forall|c: int, d: int| 0 <= c < s.cores.len() && 0 <= d < s.cores.len() && #[trigger] s.cores[c] is Some
                && s.cores[c] == #[trigger] s.cores[d] ==> c == d
            &&& forall|c: int, t: usize| 0 <= c < s.cores.len() ==> (#[trigger] s.cores[c] == Some(t) <==> s.is_thread(
                t as int,
            ) && (#[trigger] s.threads[t as int]).run == Run::Running(c as usize))
        }),
{
    reachable_states_are_sound(x, n);
}

// ---- 2. Resuming ----

/// A resume succeeds only for a thread that is suspended, with the ticket of this suspension. The
/// thread then runs on that core with all it held before, and learns the reason for which it stopped.
/// Linux does not state one, and could not change it.
pub proof fn only_suspended_threads_resume(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
        out is Resumed,
    ensures
        e matches Event::Resume { core, ticket, answer } && {
            let t = out->Resumed_thread as int;
            &&& s.cores[core as int] is None
            &&& s.is_thread(t)
            &&& s.threads[t].run == Run::Suspended(out->Resumed_reason)
            &&& ticket == number(t, s.threads[t].serial)
            &&& z.threads[t].run == Run::Running(core)
            &&& z.threads[t].pins == s.threads[t].pins
            &&& z.objs == s.objs
        },
{
}

/// Of two resumes with one ticket, one after the other from any cores, the first wins and the
/// second is refused and changes nothing. Whoever gets the lock first is the first.
pub proof fn competing_resumes_have_one_winner(s: State, a: Event, b: Event, out_a: Out, out_b: Out, y: State, z: State)
    requires
        inv(s),
        a is Resume,
        b is Resume,
        a->Resume_ticket == b->Resume_ticket,
        s.ticket_fits(a->Resume_ticket),
        a.core() < s.cores.len(),
        b.core() < s.cores.len(),
        s.cores[a.core()] is None,
        s.cores[b.core()] is None,
        step(s, a, out_a, y),
        step(y, b, out_b, z),
    ensures
        out_a is Resumed,
        out_b is Refused,
        z == y,
{
}

/// A valid resume is not refused: with the right ticket, on a core that runs nothing, it succeeds.
pub proof fn valid_resume_succeeds(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
        e matches Event::Resume { core, ticket, answer } && {
            &&& core < s.cores.len()
            &&& s.cores[core as int] is None
            &&& s.ticket_fits(ticket)
        },
    ensures
        out is Resumed,
        out->Resumed_thread == index_of(e->Resume_ticket),
{
}

/// Index and serial number together use the whole of the 32-bit register. So 2^22 below is the best
/// that this register allows.
pub proof fn numbers_fill_the_register()
    ensures
        SERIALS * INDEXES == 0x1_0000_0000,
        SERIALS == 4_194_304,
{
}

/// The serial number of a slot counts how often it was resumed.
pub proof fn serial_counts_resumes(x: Execution, t: int, n: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
        x.states[0].is_thread(t),
    ensures
        x.states[n].is_thread(t),
        x.states[n].threads[t].serial == x.resumes(t, n),
    decreases n,
{
    if n > 0 {
        serial_counts_resumes(x, t, n - 1);
        reachable_states_are_sound(x, n - 1);
        assert(x.step_at(n - 1));
        only_a_resume_counts(x.states[n - 1], x.events[n - 1], x.outs[n - 1], x.states[n], t);
    }
}

proof fn only_a_resume_counts(s: State, e: Event, out: Out, z: State, t: int)
    requires
        inv(s),
        step(s, e, out, z),
        s.is_thread(t),
    ensures
        z.is_thread(t),
        z.threads[t].serial == s.threads[t].serial + if out matches Out::Resumed { thread, .. } && thread == t { 1int } else { 0 },
{
}

/// A ticket works once. If it works again, then the slot was resumed at least 2^22 times from
/// the first use on, that one included: 32 bits cannot tell more suspensions apart.
pub proof fn ticket_works_once(x: Execution, i: int, j: int)
    requires
        x.valid(),
        0 <= i < j < x.events.len(),
        x.events[i] is Resume,
        x.events[j] is Resume,
        x.events[i]->Resume_ticket == x.events[j]->Resume_ticket,
        x.outs[i] is Resumed,
        x.outs[j] is Resumed,
    ensures
        x.resumes(x.outs[j]->Resumed_thread as int, j) >= x.resumes(x.outs[j]->Resumed_thread as int, i) + SERIALS,
{
    let t = x.outs[i]->Resumed_thread as int;
    reachable_states_are_sound(x, i);
    reachable_states_are_sound(x, j);
    assert(x.step_at(i));
    assert(x.step_at(j));
    assert(x.outs[j]->Resumed_thread == t);
    sizes_stay(x, 0, i);
    serial_counts_resumes(x, t, i);
    serial_counts_resumes(x, t, i + 1);
    serial_counts_resumes(x, t, j);
    resumes_grow(x, t, i + 1, j);
    same_number_far_apart(t, x.resumes(t, i), x.resumes(t, j));
}

/// Two serial numbers that give one number to Linux are equal or at least 2^22 apart.
pub proof fn same_number_far_apart(index: int, a: nat, b: nat)
    requires
        number(index, a) == number(index, b),
        a < b,
    ensures
        b >= a + SERIALS,
{
}

proof fn resumes_grow(x: Execution, t: int, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        x.resumes(t, i) <= x.resumes(t, j),
    decreases j,
{
    if i < j {
        resumes_grow(x, t, i, j - 1);
    }
}

/// Numbers of threads, objects and cores never change, nor does the kind of an object.
pub proof fn sizes_stay(x: Execution, i: int, j: int)
    requires
        x.valid(),
        0 <= i <= j < x.states.len(),
    ensures
        x.states[j].cores.len() == x.states[i].cores.len(),
        x.states[j].threads.len() == x.states[i].threads.len(),
        x.states[j].objs.len() == x.states[i].objs.len(),
        forall|o: int| x.states[i].is_obj(o) ==> (#[trigger] x.states[j].objs[o]).kind == x.states[i].objs[o].kind,
    decreases j - i,
{
    if i < j {
        sizes_stay(x, i, j - 1);
        assert(x.step_at(j - 1));
    }
}

// ---- 3. What a thread uses stays ----

/// Whatever a thread uses exists, and only a running or suspended thread uses anything.
pub proof fn held_objects_exist(x: Execution, n: int, t: int, o: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
        x.states[n].holds(t, o),
    ensures
        x.states[n].objs[o].phase != Phase::Free,
        x.states[n].threads[t].run != Run::Free,
{
    reachable_states_are_sound(x, n);
}

/// An object is released only by the event `Release`, from a running thread that is its only user,
/// and only after it was closing. In particular no suspended thread uses it.
pub proof fn release_only_by_last_user(s: State, e: Event, out: Out, z: State, o: int)
    requires
        inv(s),
        step(s, e, out, z),
        s.is_obj(o),
        s.objs[o].phase != Phase::Free,
        z.objs[o].phase == Phase::Free || z.objs[o].serial != s.objs[o].serial,
    ensures
        e matches Event::Release { obj, .. } && obj == o,
        out is Released,
        s.objs[o].phase == Phase::Closing,
        z.objs[o].phase == Phase::Free,
        z.objs[o].serial == s.objs[o].serial + 1,
        s.cores[e.core()] matches Some(t) && s.threads[t as int].run is Running && forall|u: int| #[trigger]
            s.holds(u, o) <==> u == t,
        !s.has_child(o),
        forall|u: int| !#[trigger] z.holds(u, o),
{
    let t = s.cores[e.core()]->Some_0;
    assert(s.holds(t as int, o));
    assert forall|u: int| #[trigger] s.holds(u, o) <==> u == t by {}
    if s.has_child(o) {
        let k = choose|k: int| #[trigger] s.is_child(k, o);
        assert(s.objs[k].parent == Some(o as usize));
        assert(s.objs[o].phase == Phase::Live) by {
            reveal(parents_live);
        }
    }
    assert forall|u: int| !#[trigger] z.holds(u, o) by {
        assert(u != t ==> !s.holds(u, o));
    }
}

/// Between two moments, if a thread used the object all the time, it is still the same object: it
/// was not released, nor released and made again.
pub proof fn held_object_stays_the_same(x: Execution, t: int, o: int, i: int, j: int)
    requires
        x.valid(),
        0 <= i <= j < x.states.len(),
        forall|n: int| i <= n <= j ==> (#[trigger] x.states[n]).holds(t, o),
    ensures
        x.states[j].objs[o].serial == x.states[i].objs[o].serial,
        x.releases(o, j) == x.releases(o, i),
    decreases j - i,
{
    if i < j {
        held_object_stays_the_same(x, t, o, i, j - 1);
        reachable_states_are_sound(x, j - 1);
        let (s, z) = (x.states[j - 1], x.states[j]);
        assert(x.step_at(j - 1));
        assert(s.holds(t, o) && z.holds(t, o));
        if z.objs[o].serial != s.objs[o].serial {
            release_only_by_last_user(s, x.events[j - 1], x.outs[j - 1], z, o);
        }
    }
}

/// While a thread is suspended nothing about it changes, whatever other cores do. Only a successful
/// resume of this thread ends that. So all it held when it stopped is there when it goes on.
pub proof fn suspended_thread_is_untouched(s: State, e: Event, out: Out, z: State, t: int)
    requires
        inv(s),
        step(s, e, out, z),
        s.is_thread(t),
        s.threads[t].run is Suspended,
        !(out matches Out::Resumed { thread, .. } && thread == t),
    ensures
        z.threads[t] == s.threads[t],
        forall|o: int| #[trigger] s.holds(t, o) ==> z.objs[o].phase != Phase::Free && z.objs[o].serial == s.objs[o].serial,
{
    step_keeps_inv(s, e, out, z);
    assert(e is Enter || e is Resume || (s.cores.len() > e.core() && s.cores[e.core()] is Some ==> s.cores[e.core()]->Some_0
        != t));
    assert(z.threads[t] == s.threads[t]);
    assert forall|o: int| #[trigger] s.holds(t, o) implies z.objs[o].phase != Phase::Free && z.objs[o].serial
        == s.objs[o].serial by {
        assert(s.objs.len() == z.objs.len());
        assert(z.holds(t, o));
        if z.objs[o].serial != s.objs[o].serial {
            release_only_by_last_user(s, e, out, z, o);
        }
    }
}

/// A session that names an instance keeps it alive.
pub proof fn session_keeps_instance(x: Execution, n: int, k: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
        x.states[n].is_obj(k),
        x.states[n].objs[k].parent is Some,
    ensures
        ({
            let s = x.states[n];
            let p = s.objs[k].parent->Some_0 as int;
            &&& s.objs[k].kind == Kind::Session
            &&& s.is_obj(p)
            &&& s.objs[p].kind == Kind::Instance
            &&& s.objs[p].phase == Phase::Live
        }),
{
    reachable_states_are_sound(x, n);
    reveal(parents_live);
}

// ---- 4. Closing ----

/// Once an object is closing, no thread that did not use it gets in, until it is released.
pub proof fn closing_admits_nobody(x: Execution, t: int, o: int, i: int, j: int)
    requires
        x.valid(),
        0 <= i <= j < x.states.len(),
        x.states[i].is_obj(o),
        x.states[i].objs[o].phase == Phase::Closing,
        x.releases(o, j) == x.releases(o, i),
    ensures
        x.states[j].is_obj(o),
        x.states[j].objs[o].phase == Phase::Closing,
        x.states[j].holds(t, o) ==> x.states[i].holds(t, o),
    decreases j - i,
{
    if i < j {
        releases_grow(x, o, i, j - 1);
        closing_admits_nobody(x, t, o, i, j - 1);
        reachable_states_are_sound(x, j - 1);
        assert(x.step_at(j - 1));
        closing_step(x.states[j - 1], x.events[j - 1], x.outs[j - 1], x.states[j], o);
    }
}

/// One step on a closing object: it stays closing and only loses users, or its last user releases
/// it. It is never left without a user, so the last one cannot leave without the release.
pub proof fn closing_step(s: State, e: Event, out: Out, z: State, o: int)
    requires
        inv(s),
        step(s, e, out, z),
        s.is_obj(o),
        s.objs[o].phase == Phase::Closing,
    ensures
        forall|t: int| #[trigger] z.holds(t, o) ==> s.holds(t, o),
        (e matches Event::Release { obj, .. } && obj == o && out is Released) || {
            &&& z.objs[o].phase == Phase::Closing
            &&& z.objs[o].serial == s.objs[o].serial
            &&& held(z, o)
        },
{
    if out is Pinned && e is PinInstance {
        // Only a live instance is found through a session.
        assert(s.objs[e->PinInstance_session as int].parent != Some(o as usize)) by {
            reveal(parents_live);
        }
    }
    if !(e matches Event::Release { obj, .. } && obj == o && out is Released) {
        assert(z.is_obj(o) && z.objs[o].phase == Phase::Closing && z.objs[o].serial == s.objs[o].serial);
        assert(held(z, o)) by {
            step_keeps_inv(s, e, out, z);
            reveal(nothing_stranded);
        }
    }
}

proof fn releases_grow(x: Execution, o: int, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        x.releases(o, i) <= x.releases(o, j),
        x.releases(o, j) <= x.releases(o, j + 1),
    decreases j,
{
    if i < j {
        releases_grow(x, o, i, j - 1);
    }
}

/// The serial number of an object is the number of its releases. As every use of an index has its
/// own serial number, each object is released at most once, and a new one can only be made at an
/// index after the release of the old one.
pub proof fn released_exactly_once(x: Execution, o: int, n: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
        x.states[0].is_obj(o),
    ensures
        x.states[n].is_obj(o),
        x.states[n].objs[o].serial == x.releases(o, n),
    decreases n,
{
    if n > 0 {
        released_exactly_once(x, o, n - 1);
        reachable_states_are_sound(x, n - 1);
        assert(x.step_at(n - 1));
    }
}

/// The handle in an event that uses or closes an object by its handle.
pub open spec fn handle_in(e: Event) -> Option<u32> {
    match e {
        Event::Pin { handle, .. } => Some(handle),
        Event::Close { handle, .. } => Some(handle),
        _ => None,
    }
}

/// A handle that was given out for an earlier object at an index is refused, unless 2^22 objects
/// were released there since.
pub proof fn stale_handle_is_refused(s: State, e: Event, out: Out, z: State, o: int, old_serial: nat)
    requires
        inv(s),
        step(s, e, out, z),
        s.is_obj(o),
        old_serial < s.objs[o].serial < old_serial + SERIALS,
        handle_in(e) matches Some(h) && h == number(o, old_serial),
    ensures
        out is Refused,
        z == s,
{
    let handle = handle_in(e)->Some_0;
    assert(index_of(handle) == o);
    if handle == number(o, s.objs[o].serial) {
        same_number_far_apart(o, old_serial, s.objs[o].serial);
    }
}

/// After somebody closed an object, a second close and every new use of the same handle is refused.
pub proof fn closing_object_refuses(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
        handle_in(e) matches Some(h) && s.is_obj(index_of(h)) && s.objs[index_of(h)].phase == Phase::Closing,
    ensures
        out is Refused,
        z == s,
{
}

/// The only user of a closing object stays its only user until it releases it. So it may clear the
/// object away outside of the lock.
pub proof fn sole_user_stays_sole(s: State, e: Event, out: Out, z: State, t: int, o: int)
    requires
        inv(s),
        step(s, e, out, z),
        s.is_obj(o),
        s.objs[o].phase == Phase::Closing,
        forall|u: int| #[trigger] s.holds(u, o) <==> u == t,
    ensures
        (e matches Event::Release { obj, .. } && obj == o && out is Released) || {
            &&& z.objs[o].phase == Phase::Closing
            &&& forall|u: int| #[trigger] z.holds(u, o) <==> u == t
        },
{
    closing_step(s, e, out, z, o);
    if !(e matches Event::Release { obj, .. } && obj == o && out is Released) {
        let u = choose|u: int| #[trigger] z.holds(u, o);
        assert(s.holds(u, o));
        assert(z.holds(t, o));
    }
}

/// An object that is still being made has exactly one user, its maker.
pub proof fn new_objects_are_private(x: Execution, n: int, o: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
        x.states[n].is_obj(o),
        x.states[n].objs[o].phase == Phase::New,
    ensures
        exists|t: int| #[trigger] x.states[n].holds(t, o),
        forall|t: int, u: int| #[trigger] x.states[n].holds(t, o) && #[trigger] x.states[n].holds(u, o) ==> t == u,
{
    reachable_states_are_sound(x, n);
    reveal(nothing_stranded);
    reveal(new_private);
}

/// When a TA crashes, no session leads to it any more: its instance is closing, and
/// `PinInstance` of any of its sessions answers that the target is dead.
pub proof fn crash_cuts_all_sessions(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
        out is Killed,
    ensures
        ({
            let o = e->Kill_obj as int;
            &&& z.objs[o].phase == Phase::Closing
            &&& forall|k: int| !#[trigger] z.is_child(k, o)
            &&& forall|k: int| s.is_child(k, o) ==> (#[trigger] z.objs[k]).parent is None && z.objs[k].phase == s.objs[k].phase
        }),
{
    let o = e->Kill_obj as int;
    assert(s.objs[o].parent is None) by {
        reveal(parents_live);
    }
    assert forall|k: int| !#[trigger] z.is_child(k, o) by {
        assert(z.is_child(k, o) ==> s.is_child(k, o));
    }
}

/// Who waits for others to leave a closing object is told to go on: when the last other user leaves,
/// the answer names the one who is left.
pub proof fn waiting_closer_is_woken(s: State, e: Event, out: Out, z: State, t: usize, o: int)
    requires
        inv(s),
        step(s, e, out, z),
        s.holds(t as int, o),
        s.objs[o].phase == Phase::Closing,
        s.held_by_other(t as int, o),
        !z.held_by_other(t as int, o),
        z.holds(t as int, o),
    ensures
        e matches Event::Unpin { obj, .. } && obj == o,
        out == (Out::Unpinned { wake: Some(t) }),
{
    let u = choose|u: int| u != t && #[trigger] s.holds(u, o);
    assert(!z.holds(u, o));
    assert(z.holds(t as int, o));
    assert(forall|v: int| #[trigger] z.holds(v, o) <==> v == t);
}

/// A live object ends only on purpose: a session or registration when somebody closes it, an
/// instance when it crashes or when its last user leaves. It is then closing, not free.
pub proof fn live_object_stays(s: State, e: Event, out: Out, z: State, o: int)
    requires
        inv(s),
        step(s, e, out, z),
        s.is_obj(o),
        s.objs[o].phase == Phase::Live,
        z.objs[o].phase != Phase::Live,
    ensures
        z.objs[o].phase == Phase::Closing,
        z.objs[o].serial == s.objs[o].serial,
        subject(s, e, out) == o,
        s.objs[o].kind == Kind::Instance ==> out is Killed || out is Last && !s.has_child(o),
        s.objs[o].kind != Kind::Instance ==> out == (Out::CloseBegun { obj: o as usize }),
{
}

// ---- One call in a TA ----

/// Whoever is inside a TA uses it, is running or suspended, and the TA is not free.
pub proof fn thread_inside_holds_the_ta(x: Execution, n: int, o: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
        x.states[n].is_obj(o),
        x.states[n].objs[o].inside is Some,
    ensures
        ({
            let s = x.states[n];
            let t = s.objs[o].inside->Some_0 as int;
            &&& s.holds(t, o)
            &&& s.threads[t].run != Run::Free
            &&& s.objs[o].kind == Kind::Instance
            &&& s.objs[o].phase != Phase::Free
        }),
{
    reachable_states_are_sound(x, n);
}

/// While thread `t` is inside a TA, only `t` itself changes anything about the TA, and only by
/// leaving it, by its crash, or by completing it. So a call that was suspended inside finds its TA as
/// it left it: nobody else was inside, and it did not crash meanwhile.
pub proof fn ta_belongs_to_the_call_inside(s: State, e: Event, out: Out, z: State, t: usize, o: int)
    requires
        inv(s),
        step(s, e, out, z),
        s.is_obj(o),
        s.objs[o].inside == Some(t),
        z.objs[o] != s.objs[o],
    ensures
        s.threads[t as int].run == Run::Running(e.core() as usize),
        ({
            ||| e matches Event::LeaveTa { obj, .. } && obj == o && out is Left && z.objs[o].inside is None
            ||| e matches Event::Kill { obj, .. } && obj == o && out is Killed && z.objs[o].inside is None
            ||| e matches Event::Publish { obj, .. } && obj == o && out is Published && z.objs[o].inside == Some(t)
        }),
{
    assert(s.holds(t as int, o));
    events_change_only_their_own(s, e, out, z);
    // An instance has no parent that could be taken away.
    assert(s.objs[o].parent is None) by {
        reveal(parents_live);
    }
    assert(subject(s, e, out) == o);
    let c = e.core();
    let u = s.cores[c]->Some_0;
    assert(thread_step(s, c, u as int, e, out, z));
    if e is Publish {
        // A new TA has one user.
        assert(s.holds(u as int, o));
        assert(u == t) by {
            reveal(new_private);
        }
    }
}

/// Two calls are never inside one TA. If one thread is inside at some time and another one later,
/// then the first left or crashed in between, by an event of its own.
pub proof fn one_call_inside_a_ta(x: Execution, o: int, t: usize, u: usize, i: int, j: int) -> (n: int)
    requires
        x.valid(),
        0 <= i <= j < x.states.len(),
        x.states[i].is_obj(o),
        x.states[i].objs[o].inside == Some(t),
        x.states[j].objs[o].inside == Some(u),
        t != u,
    ensures
        i <= n < j,
        x.states[n].cores[x.events[n].core()] == Some(t),
        x.states[n + 1].objs[o].inside is None,
        x.outs[n] is Left || x.outs[n] is Killed,
    decreases j - i,
{
    assert(i < j);
    assert(x.step_at(i));
    reachable_states_are_sound(x, i);
    sizes_stay(x, i, i + 1);
    if x.states[i + 1].objs[o].inside == Some(t) {
        one_call_inside_a_ta(x, o, t, u, i + 1, j)
    } else {
        ta_belongs_to_the_call_inside(x.states[i], x.events[i], x.outs[i], x.states[i + 1], t, o);
        i
    }
}

/// Nobody goes into a TA that crashed, or that has made its last call. What remains is to clear its
/// memory away.
pub proof fn ended_ta_is_never_entered(s: State, e: Event, out: Out, z: State, o: int)
    requires
        inv(s),
        step(s, e, out, z),
        s.is_obj(o),
        s.objs[o].phase == Phase::Closing,
        s.objs[o].inside is None,
    ensures
        z.objs[o].inside is None,
{
}

/// The memory of a TA is released only when nobody is inside.
pub proof fn ta_is_released_from_outside(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
        out is Released,
    ensures
        s.objs[e->Release_obj as int].inside is None,
{
}

/// Whoever finds a TA occupied and waits is found by the thread that comes out. While `t` waits it
/// stays a user of the TA. So whoever asks for `Others`, each time from the next number on, gets to
/// `t` and never beyond it.
pub proof fn waiting_caller_is_found(s: State, e: Event, out: Out, z: State, t: int)
    requires
        inv(s),
        step(s, e, out, z),
        out is Other,
        e->Others_from <= t,
        s.cores[e.core()] != Some(t as usize),
        s.holds(t, e->Others_obj as int),
    ensures
        out->Other_user matches Some(u) && u <= t && s.holds(u as int, e->Others_obj as int),
{
}

// ---- 5. Hostile events ----

/// Every event, with any arguments, in every sound state, has an answer. The model never gets stuck.
/// For the code, the same follows from the type of `Table::step`, which accepts every event.
pub proof fn every_event_is_answered(s: State, e: Event)
    requires
        inv(s),
    ensures
        exists|out: Out, z: State| #[trigger] step(s, e, out, z),
{
    let c = e.core();
    if c >= s.cores.len() {
        assert(step(s, e, Out::Refused(Refusal::BadCore), s));
    } else {
        match e {
            Event::Enter { .. } => {
                if s.cores[c] is Some {
                    assert(step(s, e, Out::Refused(Refusal::CoreBusy), s));
                } else if forall|t: int| s.is_thread(t) ==> #[trigger] s.threads[t].run != Run::Free {
                    assert(step(s, e, Out::Refused(Refusal::NoThread), s));
                } else {
                    let t = choose|t: int| s.is_thread(t) && #[trigger] s.threads[t].run == Run::Free;
                    let z = s.set_core(c, Some(t as usize)).set_run(t, Run::Running(c as usize));
                    assert(step(s, e, Out::Started { thread: t as usize }, z));
                }
            },
            Event::Resume { ticket, answer, .. } => {
                let t = index_of(ticket);
                if s.cores[c] is Some {
                    assert(step(s, e, Out::Refused(Refusal::CoreBusy), s));
                } else if !s.ticket_fits(ticket) {
                    assert(step(s, e, Out::Refused(Refusal::BadTicket), s));
                } else {
                    let reason = s.threads[t].run->Suspended_0;
                    let seen = if reason is Rpc { Some(answer) } else { None };
                    let z = State {
                        cores: s.cores.update(c, Some(t as usize)),
                        threads: s.threads.update(
                            t,
                            Thread { run: Run::Running(c as usize), serial: s.threads[t].serial + 1, ..s.threads[t] },
                        ),
                        ..s
                    };
                    assert(step(s, e, Out::Resumed { thread: t as usize, reason, answer: seen }, z));
                }
            },
            _ => match s.cores[c] {
                None => assert(step(s, e, Out::Refused(Refusal::CoreIdle), s)),
                Some(t) => {
                    let (out, z) = thread_event_is_answered(s, c, t as int, e);
                    assert(step(s, e, out, z));
                },
            },
        }
    }
}

/// There is always an answer to who must be woken.
proof fn who_wakes(s: State, o: int) -> (wake: Option<usize>)
    requires
        sizes(s),
    ensures
        wakes(s, o, wake),
{
    if s.objs[o].phase == Phase::Closing && exists|u: int|
        #[trigger] s.holds(u, o) && forall|v: int| v != u ==> !#[trigger] s.holds(v, o) {
        let u = choose|u: int| #[trigger] s.holds(u, o) && forall|v: int| v != u ==> !#[trigger] s.holds(v, o);
        Some(u as usize)
    } else {
        None
    }
}

/// There is always an answer to who else uses an object. `n` is the number of threads left to try.
proof fn first_user(s: State, t: int, o: int, from: int, n: int) -> (next: Option<usize>)
    requires
        sizes(s),
        0 <= from <= usize::MAX,
        from + n >= s.threads.len(),
    ensures
        next_user(s, t, o, from, next),
    decreases n,
{
    if n <= 0 || from >= s.threads.len() {
        None
    } else if from != t && s.holds(from, o) {
        Some(from as usize)
    } else {
        first_user(s, t, o, from + 1, n - 1)
    }
}

proof fn thread_event_is_answered(s: State, c: int, t: int, e: Event) -> (r: (Out, State))
    requires
        inv(s),
        s.is_thread(t),
        !(e is Enter || e is Resume),
    ensures
        thread_step(s, c, t, e, r.0, r.1),
{
    let no = |why: Refusal| (Out::Refused(why), s);
    match e {
        Event::Suspend { reason, .. } => (
            Out::Suspended { ticket: number(t, s.threads[t].serial) as u32 },
            s.set_core(c, None).set_run(t, Run::Suspended(reason)),
        ),
        Event::Exit { .. } => if exists|o: int| #[trigger] s.holds(t, o) {
            no(Refusal::HoldsPins)
        } else {
            (Out::Exited, s.set_core(c, None).set_run(t, Run::Free))
        },
        Event::Create { kind, parent, .. } => {
            let good_parent = match parent {
                None => kind != Kind::Session,
                Some(p) => kind == Kind::Session && s.holds(t, p as int) && s.objs[p as int].kind == Kind::Instance
                    && s.objs[p as int].phase == Phase::Live,
            };
            if !good_parent {
                no(Refusal::BadInstance)
            } else if forall|o: int| s.is_obj(o) && s.objs[o].kind == kind ==> #[trigger] s.objs[o].phase != Phase::Free {
                no(Refusal::NoObject)
            } else {
                let o = choose|o: int| s.is_obj(o) && s.objs[o].kind == kind && #[trigger] s.objs[o].phase == Phase::Free;
                (
                    Out::Created { obj: o as usize, handle: number(o, s.objs[o].serial) as u32 },
                    s.set_pin(t, o, true).set_obj(o, Object { phase: Phase::New, parent, ..s.objs[o] }),
                )
            }
        },
        Event::Publish { obj, .. } => if !s.holds(t, obj as int) {
            no(Refusal::NotHeld)
        } else if s.objs[obj as int].phase != Phase::New {
            no(Refusal::WrongPhase)
        } else {
            (Out::Published, s.set_phase(obj as int, Phase::Live))
        },
        Event::Pin { kind, handle, .. } => {
            let o = index_of(handle);
            if !s.names(handle, kind) {
                no(Refusal::BadHandle)
            } else if s.holds(t, o) {
                no(Refusal::AlreadyHeld)
            } else if s.objs[o].phase == Phase::New {
                no(Refusal::NotReady)
            } else if s.objs[o].phase == Phase::Closing {
                no(Refusal::Ended)
            } else {
                (Out::Pinned { obj: o as usize }, s.set_pin(t, o, true))
            }
        },
        Event::PinInstance { session, .. } => if !s.holds(t, session as int) {
            no(Refusal::NotHeld)
        } else if s.objs[session as int].kind != Kind::Session {
            no(Refusal::WrongKind)
        } else {
            match s.objs[session as int].parent {
                None => no(Refusal::TargetDead),
                Some(o) => if s.holds(t, o as int) {
                    no(Refusal::AlreadyHeld)
                } else {
                    (Out::Pinned { obj: o }, s.set_pin(t, o as int, true))
                },
            }
        },
        Event::EnterTa { obj, .. } => {
            let at = s.objs[obj as int];
            if !s.holds(t, obj as int) {
                no(Refusal::NotHeld)
            } else if at.kind != Kind::Instance {
                no(Refusal::WrongKind)
            } else if at.inside == Some(t as usize) {
                no(Refusal::Inside)
            } else if at.phase == Phase::Closing {
                no(Refusal::Ended)
            } else if at.inside is Some {
                no(Refusal::Occupied)
            } else {
                (Out::Entered, s.set_inside(obj as int, Some(t as usize)))
            }
        },
        Event::LeaveTa { obj, .. } => if !s.holds(t, obj as int) {
            no(Refusal::NotHeld)
        } else if s.objs[obj as int].inside != Some(t as usize) {
            no(Refusal::NotInside)
        } else {
            (Out::Left, s.set_inside(obj as int, None))
        },
        Event::Unpin { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                no(Refusal::NotHeld)
            } else if s.objs[o].inside == Some(t as usize) {
                no(Refusal::Inside)
            } else if stays_without(s, t, o) {
                let z = s.set_pin(t, o, false);
                (Out::Unpinned { wake: who_wakes(z, o) }, z)
            } else {
                let last_call = s.objs[o].phase == Phase::Live;
                let inside = if last_call { Some(t as usize) } else { None };
                (Out::Last { inside: last_call }, s.set_phase(o, Phase::Closing).set_inside(o, inside))
            }
        },
        Event::Close { kind, handle, .. } => {
            let o = index_of(handle);
            if kind == Kind::Instance {
                no(Refusal::WrongKind)
            } else if !s.names(handle, kind) {
                no(Refusal::BadHandle)
            } else if s.holds(t, o) {
                no(Refusal::AlreadyHeld)
            } else if s.objs[o].phase == Phase::New {
                no(Refusal::NotReady)
            } else if s.objs[o].phase == Phase::Closing {
                no(Refusal::Ended)
            } else {
                (Out::CloseBegun { obj: o as usize }, s.set_pin(t, o, true).set_phase(o, Phase::Closing))
            }
        },
        Event::Kill { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                no(Refusal::NotHeld)
            } else if s.objs[o].kind != Kind::Instance {
                no(Refusal::WrongKind)
            } else if s.objs[o].inside != Some(t as usize) {
                no(Refusal::NotInside)
            } else {
                (Out::Killed, s.cut_children(o).set_phase(o, Phase::Closing).set_inside(o, None))
            }
        },
        Event::Look { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                no(Refusal::NotHeld)
            } else {
                (Out::Seen { phase: s.objs[o].phase, sole: !s.held_by_other(t, o) && !s.has_child(o) }, s)
            }
        },
        Event::Others { obj, from, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                no(Refusal::NotHeld)
            } else {
                (Out::Other { user: first_user(s, t, o, from as int, s.threads.len() as int) }, s)
            }
        },
        Event::Release { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                no(Refusal::NotHeld)
            } else if s.objs[o].phase != Phase::Closing {
                no(Refusal::WrongPhase)
            } else if s.held_by_other(t, o) {
                no(Refusal::InUse)
            } else if s.objs[o].inside == Some(t as usize) {
                no(Refusal::Inside)
            } else if s.objs[o].parent matches Some(p) && !s.holds(t, p as int) {
                no(Refusal::BadInstance)
            } else {
                (
                    Out::Released,
                    s.set_pin(t, o, false).set_obj(
                        o,
                        Object { phase: Phase::Free, serial: s.objs[o].serial + 1, parent: None, ..s.objs[o] },
                    ),
                )
            }
        },
        _ => no(Refusal::BadCore),
    }
}

/// A refused event changes nothing.
pub proof fn refused_changes_nothing(s: State, e: Event, out: Out, z: State)
    requires
        step(s, e, out, z),
        out is Refused,
    ensures
        z == s,
{
}

/// The thread that an event is about: the one that starts, resumes, or runs on this core.
pub open spec fn actor(s: State, e: Event, out: Out) -> int {
    match out {
        Out::Started { thread } => thread as int,
        Out::Resumed { thread, .. } => thread as int,
        _ => match s.cores[e.core()] {
            Some(t) => t as int,
            None => -1,
        },
    }
}

/// The object that an event is about, or -1.
pub open spec fn subject(s: State, e: Event, out: Out) -> int {
    match e {
        Event::Create { .. } => if out is Created { out->Created_obj as int } else { -1 },
        Event::Publish { obj, .. } => obj as int,
        Event::Pin { handle, .. } => index_of(handle),
        Event::PinInstance { .. } => if out is Pinned { out->Pinned_obj as int } else { -1 },
        Event::EnterTa { obj, .. } => obj as int,
        Event::LeaveTa { obj, .. } => obj as int,
        Event::Unpin { obj, .. } => obj as int,
        Event::Close { handle, .. } => index_of(handle),
        Event::Kill { obj, .. } => obj as int,
        Event::Release { obj, .. } => obj as int,
        _ => -1,
    }
}

/// An event changes nothing beyond its own core, one thread and one object, except that a crash
/// takes the instance away from its sessions. The thread is one that ran on this core, was free, or
/// was suspended and had the right ticket. In particular no event changes what another thread holds
/// or where it runs.
pub proof fn events_change_only_their_own(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
    ensures
        z.cores.len() == s.cores.len() && z.threads.len() == s.threads.len() && z.objs.len() == s.objs.len(),
        forall|c: int| 0 <= c < s.cores.len() && c != e.core() ==> #[trigger] z.cores[c] == s.cores[c],
        !(out is Refused) ==> forall|t: int| s.is_thread(t) && t != actor(s, e, out) ==> #[trigger] z.threads[t] == s.threads[t],
        !(out is Refused) ==> s.is_thread(actor(s, e, out)) && match s.threads[actor(s, e, out)].run {
            Run::Free => out is Started,
            Run::Suspended(_) => out is Resumed,
            Run::Running(c) => c == e.core(),
        },
        // -1 if the event is about no object.
        forall|k: int| s.is_obj(k) && k != subject(s, e, out) ==> #[trigger] z.objs[k] == s.objs[k] || out is Killed
            && s.is_child(k, subject(s, e, out)) && z.objs[k] == (Object { parent: None, ..s.objs[k] }),
        forall|t: int, k: int| k != subject(s, e, out) ==> #[trigger] z.holds(t, k) == s.holds(t, k),
{
}

/// What Linux passes with a resume reaches the thread only if it asked for something. After an
/// interrupt it is dropped.
pub proof fn interrupted_thread_sees_no_answer(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
        out is Resumed,
    ensures
        out->Resumed_answer is Some <==> out->Resumed_reason is Rpc,
        out->Resumed_answer matches Some(a) ==> a == e->Resume_answer,
{
}

/// `u` uses `o`, and nobody else does.
pub open spec fn is_only_user(s: State, u: usize, o: int) -> bool {
    s.holds(u as int, o) && forall|v: int| #[trigger] s.holds(v, o) ==> v == u
}

/// The answer is the truth. For each answer that is not a refusal: what was true before, and what is
/// true now. `t` is the thread that runs on this core. For refusals see `cause`.
pub open spec fn truthful(s: State, e: Event, out: Out, z: State) -> bool {
    let t = actor(s, e, out);
    match out {
        Out::Refused(_) => z == s,
        Out::Started { thread } => {
            &&& s.threads[thread as int].run == Run::Free
            &&& z.threads[thread as int].run == Run::Running(e.core() as usize)
            &&& forall|o: int| !#[trigger] z.holds(thread as int, o)
        },
        Out::Resumed { thread, .. } => z.threads[thread as int].run == Run::Running(e.core() as usize),
        // The ticket fits, and Linux may use it at once. The thread stopped for the reason it stated.
        Out::Suspended { ticket } => {
            &&& ticket != 0 && index_of(ticket) == t && z.ticket_fits(ticket)
            &&& z.cores[e.core()] is None
            &&& z.threads[t].run == Run::Suspended(e->Suspend_reason)
        },
        Out::Exited => z.threads[t].run == Run::Free && z.cores[e.core()] is None,
        // The handle names the new object.
        Out::Created { obj, handle } => {
            &&& handle != 0 && index_of(handle) == obj
            &&& z.names(handle, e->Create_kind)
            &&& z.objs[obj as int].phase == Phase::New
            &&& z.objs[obj as int].parent == e->Create_parent
            &&& s.objs[obj as int].phase == Phase::Free
            &&& z.holds(t, obj as int)
        },
        Out::Published => s.holds(t, e->Publish_obj as int) && z.objs[e->Publish_obj as int].phase == Phase::Live,
        // The object is the one that was named, of the right kind, and was live.
        Out::Pinned { obj } => {
            &&& s.is_obj(obj as int)
            &&& s.objs[obj as int].phase == Phase::Live
            &&& z.holds(t, obj as int)
            &&& match e {
                Event::Pin { kind, handle, .. } => s.names(handle, kind) && index_of(handle) == obj,
                _ => s.holds(t, e->PinInstance_session as int) && s.is_child(e->PinInstance_session as int, obj as int),
            }
        },
        Out::Entered => {
            let o = e->EnterTa_obj as int;
            &&& s.holds(t, o)
            &&& s.objs[o].kind == Kind::Instance
            &&& s.objs[o].phase == Phase::Live || s.objs[o].phase == Phase::New
            &&& s.objs[o].inside is None
            &&& z.objs[o].inside == Some(t as usize)
        },
        Out::Left => s.objs[e->LeaveTa_obj as int].inside == Some(t as usize) && z.objs[e->LeaveTa_obj as int].inside is None,
        // `wake` names the only user of a closing object, if there is one.
        Out::Unpinned { wake } => {
            let o = e->Unpin_obj as int;
            &&& s.holds(t, o)
            &&& !z.holds(t, o)
            &&& forall|u: usize| #[trigger] is_only_user(z, u, o) && z.objs[o].phase == Phase::Closing <==> wake == Some(u)
        },
        // The thread is inside only for the last call into a TA that is whole.
        Out::Last { inside } => {
            &&& inside <==> z.objs[e->Unpin_obj as int].inside == Some(t as usize)
            &&& inside <==> z.objs[e->Unpin_obj as int].inside is Some
            &&& inside <==> s.objs[e->Unpin_obj as int].phase == Phase::Live
            &&& inside ==> s.objs[e->Unpin_obj as int].kind == Kind::Instance
            &&& forall|u: int| #[trigger] z.holds(u, e->Unpin_obj as int) <==> u == t
            &&& z.objs[e->Unpin_obj as int].phase == Phase::Closing
        },
        Out::CloseBegun { obj } => {
            &&& s.names(e->Close_handle, e->Close_kind) && index_of(e->Close_handle) == obj
            &&& s.objs[obj as int].phase == Phase::Live
            &&& s.objs[obj as int].kind != Kind::Instance
            &&& z.objs[obj as int].phase == Phase::Closing
            &&& z.holds(t, obj as int)
        },
        Out::Killed => {
            &&& s.holds(t, e->Kill_obj as int)
            &&& s.objs[e->Kill_obj as int].kind == Kind::Instance
            &&& s.objs[e->Kill_obj as int].inside == Some(t as usize)
            &&& z.objs[e->Kill_obj as int].phase == Phase::Closing
            &&& z.objs[e->Kill_obj as int].inside is None
        },
        Out::Seen { phase, sole } => {
            let o = e->Look_obj as int;
            &&& z == s
            &&& s.holds(t, o)
            &&& phase == s.objs[o].phase
            &&& sole <==> !s.has_child(o) && forall|u: int| #[trigger] s.holds(u, o) ==> u == t
        },
        Out::Other { user } => {
            let o = e->Others_obj as int;
            &&& z == s
            &&& s.holds(t, o)
            &&& match user {
                Some(u) => {
                    &&& u >= e->Others_from
                    &&& u != t
                    &&& s.holds(u as int, o)
                    &&& forall|v: int| e->Others_from <= v < u && #[trigger] s.holds(v, o) ==> v == t
                },
                None => forall|v: int| e->Others_from <= v && #[trigger] s.holds(v, o) ==> v == t,
            }
        },
        Out::Released => s.holds(t, e->Release_obj as int) && z.objs[e->Release_obj as int].phase == Phase::Free,
    }
}

/// Every answer is true, as `truthful` spells out. In particular a thread changes only objects that
/// it holds, tickets and handles work and are never 0, and a handle leads to an object of the kind
/// that was asked for.
#[verifier::rlimit(20)]
pub proof fn answers_are_true(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
    ensures
        truthful(s, e, out, z),
{
    if out is Pinned && e is PinInstance {
        assert(s.objs[out->Pinned_obj as int].phase == Phase::Live && s.is_obj(out->Pinned_obj as int)) by {
            reveal(parents_live);
        }
    }
    if out is Started || out is Last {
        assert forall|u: int, o: int| #[trigger] z.holds(u, o) implies s.holds(u, o) by {}
    }
}

/// What a refusal says about the state, for the events that can get it. Everything else is `false`:
/// such a refusal does not occur.
pub open spec fn cause(s: State, e: Event, why: Refusal) -> bool {
    let c = e.core();
    let t = s.cores[c]->Some_0 as int;
    let from_linux = e is Enter || e is Resume;
    if why == Refusal::BadCore {
        c >= s.cores.len()
    } else if why == Refusal::CoreBusy {
        from_linux && s.cores[c] is Some
    } else if why == Refusal::CoreIdle {
        !from_linux && s.cores[c] is None
    } else {
        match e {
            Event::Enter { .. } => why == Refusal::NoThread && forall|u: int|
                s.is_thread(u) ==> (#[trigger] s.threads[u]).run != Run::Free,
            Event::Resume { ticket, .. } => why == Refusal::BadTicket && !s.ticket_fits(ticket),
            _ => thread_cause(s, t, e, why),
        }
    }
}

/// The same for an event of thread `t`.
pub open spec fn thread_cause(s: State, t: int, e: Event, why: Refusal) -> bool {
    match e {
        Event::Suspend { .. } => false,
        Event::Exit { .. } => why == Refusal::HoldsPins && exists|o: int| #[trigger] s.holds(t, o),
        Event::Create { kind, parent, .. } => match why {
            Refusal::BadInstance => (parent is Some) != (kind == Kind::Session) || !{
                let p = parent->Some_0 as int;
                s.holds(t, p) && s.objs[p].kind == Kind::Instance && s.objs[p].phase == Phase::Live
            },
            Refusal::NoObject => forall|o: int|
                s.is_obj(o) && (#[trigger] s.objs[o]).kind == kind ==> s.objs[o].phase != Phase::Free,
            _ => false,
        },
        Event::Publish { obj, .. } => match why {
            Refusal::NotHeld => !s.holds(t, obj as int),
            Refusal::WrongPhase => s.objs[obj as int].phase != Phase::New,
            _ => false,
        },
        Event::Pin { kind, handle, .. } => handle_refused(s, t, kind, handle, why),
        Event::Close { kind, handle, .. } => if why == Refusal::WrongKind {
            kind == Kind::Instance
        } else {
            handle_refused(s, t, kind, handle, why)
        },
        Event::PinInstance { session, .. } => match why {
            Refusal::NotHeld => !s.holds(t, session as int),
            Refusal::WrongKind => s.objs[session as int].kind != Kind::Session,
            Refusal::TargetDead => s.objs[session as int].parent is None,
            Refusal::AlreadyHeld => s.objs[session as int].parent matches Some(p) && s.holds(t, p as int),
            _ => false,
        },
        Event::EnterTa { obj, .. } => match why {
            Refusal::NotHeld => !s.holds(t, obj as int),
            Refusal::WrongKind => s.objs[obj as int].kind != Kind::Instance,
            Refusal::Ended => s.objs[obj as int].phase == Phase::Closing,
            Refusal::Inside => s.objs[obj as int].inside == Some(t as usize),
            Refusal::Occupied => s.objs[obj as int].inside matches Some(u) && u != t && s.holds(u as int, obj as int),
            _ => false,
        },
        Event::LeaveTa { obj, .. } => match why {
            Refusal::NotHeld => !s.holds(t, obj as int),
            Refusal::NotInside => s.objs[obj as int].inside != Some(t as usize),
            _ => false,
        },
        Event::Unpin { obj, .. } => match why {
            Refusal::NotHeld => !s.holds(t, obj as int),
            Refusal::Inside => s.objs[obj as int].inside == Some(t as usize),
            _ => false,
        },
        Event::Kill { obj, .. } => match why {
            Refusal::NotHeld => !s.holds(t, obj as int),
            Refusal::WrongKind => s.objs[obj as int].kind != Kind::Instance,
            Refusal::NotInside => s.objs[obj as int].inside != Some(t as usize),
            _ => false,
        },
        Event::Look { obj, .. } => why == Refusal::NotHeld && !s.holds(t, obj as int),
        Event::Others { obj, .. } => why == Refusal::NotHeld && !s.holds(t, obj as int),
        Event::Release { obj, .. } => match why {
            Refusal::NotHeld => !s.holds(t, obj as int),
            Refusal::WrongPhase => s.objs[obj as int].phase != Phase::Closing,
            Refusal::InUse => exists|u: int| u != t && #[trigger] s.holds(u, obj as int),
            Refusal::Inside => s.objs[obj as int].inside == Some(t as usize),
            Refusal::BadInstance => s.objs[obj as int].parent matches Some(p) && !s.holds(t, p as int),
            _ => false,
        },
        Event::Enter { .. } | Event::Resume { .. } => false,
    }
}

/// Why a handle does not lead to an object that can be used.
pub open spec fn handle_refused(s: State, t: int, kind: Kind, handle: u32, why: Refusal) -> bool {
    let o = index_of(handle);
    match why {
        Refusal::BadHandle => !s.names(handle, kind),
        Refusal::AlreadyHeld => s.holds(t, o),
        Refusal::NotReady => s.objs[o].phase == Phase::New,
        Refusal::Ended => s.objs[o].phase == Phase::Closing,
        _ => false,
    }
}

/// A refusal states a true cause. As `cause` allows few refusals for each event, this also says that
/// nothing else is refused: `Exit` only if the thread holds something, `Suspend` never.
pub proof fn refusals_have_a_cause(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
        out is Refused,
    ensures
        cause(s, e, out->Refused_0),
{
    if e.core() < s.cores.len() && !(e is Enter || e is Resume) && s.cores[e.core()] is Some {
        thread_refusals_have_a_cause(s, e.core(), s.cores[e.core()]->Some_0 as int, e, out, z);
    }
}

proof fn thread_refusals_have_a_cause(s: State, c: int, t: int, e: Event, out: Out, z: State)
    requires
        inv(s),
        s.is_thread(t),
        thread_step(s, c, t, e, out, z),
        out is Refused,
    ensures
        thread_cause(s, t, e, out->Refused_0),
        !(out->Refused_0 is BadCore || out->Refused_0 is CoreBusy || out->Refused_0 is CoreIdle),
{
}

// ---- 6. Nothing leaks ----

/// A free slot holds nothing.
pub proof fn free_slot_holds_nothing(x: Execution, n: int, t: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
        x.states[n].is_thread(t),
        x.states[n].threads[t].run == Run::Free,
    ensures
        forall|o: int| !#[trigger] x.states[n].holds(t, o),
{
    reachable_states_are_sound(x, n);
}

/// Whatever must be cleared away has somebody who will: a new or closing object has a user, and a
/// live instance has a user or a session.
pub proof fn nothing_is_forgotten(x: Execution, n: int, o: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
        x.states[n].is_obj(o),
    ensures
        ({
            let s = x.states[n];
            &&& s.objs[o].phase == Phase::New || s.objs[o].phase == Phase::Closing ==> held(s, o)
            &&& s.objs[o].phase == Phase::Live && s.objs[o].kind == Kind::Instance ==> held(s, o) || s.has_child(o)
        }),
{
    reachable_states_are_sound(x, n);
    reveal(nothing_stranded);
}

/// When all slots are free, all that is left are complete registrations, complete sessions, and
/// instances that have a session.
pub proof fn idle_system_holds_no_remains(x: Execution, n: int, o: int)
    requires
        x.valid(),
        0 <= n < x.states.len(),
        forall|t: int| x.states[n].is_thread(t) ==> (#[trigger] x.states[n].threads[t]).run == Run::Free,
        x.states[n].is_obj(o),
    ensures
        x.states[n].objs[o].phase == Phase::Free || x.states[n].objs[o].phase == Phase::Live,
        x.states[n].objs[o].phase == Phase::Live && x.states[n].objs[o].kind == Kind::Instance ==> x.states[n].has_child(o),
{
    nothing_is_forgotten(x, n, o);
    reachable_states_are_sound(x, n);
}

// ---- 7. Useful events succeed ----

/// A new call starts whenever a slot is free and the core runs nothing.
pub proof fn call_starts_if_a_slot_is_free(s: State, core: usize, t: int, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Enter { core }, out, z),
        core < s.cores.len(),
        s.cores[core as int] is None,
        s.is_thread(t),
        s.threads[t].run == Run::Free,
    ensures
        out is Started,
{
}

/// A live object can be used by its handle.
pub proof fn live_object_can_be_used(s: State, core: usize, t: usize, o: int, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Pin { core, kind: s.objs[o].kind, handle: number(o, s.objs[o].serial) as u32 }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.is_obj(o),
        s.objs[o].phase == Phase::Live,
        !s.holds(t as int, o),
    ensures
        out == (Out::Pinned { obj: o as usize }),
        z.holds(t as int, o),
{
}

/// The last user of a closing object can release it. For a session of a live instance it must hold
/// the instance too, and `PinInstance` gives it that.
pub proof fn last_user_can_release(s: State, core: usize, t: usize, o: usize, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Release { core, obj: o }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.is_obj(o as int),
        s.objs[o as int].phase == Phase::Closing,
        forall|u: int| #[trigger] s.holds(u, o as int) <==> u == t,
        s.objs[o as int].inside is None,
        s.objs[o as int].parent matches Some(p) ==> s.holds(t as int, p as int),
    ensures
        out == Out::Released,
        z.objs[o as int].phase == Phase::Free,
{
    assert(s.holds(t as int, o as int));
}

/// A thread that uses a session can always use its instance too, or learns that it is dead.
pub proof fn instance_of_session_can_be_used(s: State, core: usize, t: usize, k: usize, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::PinInstance { core, session: k }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.holds(t as int, k as int),
        s.objs[k as int].kind == Kind::Session,
    ensures
        match s.objs[k as int].parent {
            None => out == Out::Refused(Refusal::TargetDead),
            Some(p) => z.holds(t as int, p as int),
        },
{
    reveal(parents_live);
}

/// A thread can always stop. This is never refused.
pub proof fn thread_can_always_stop(s: State, core: usize, t: usize, reason: Reason, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Suspend { core, reason }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
    ensures
        out is Suspended,
        z.threads[t as int].run == Run::Suspended(reason),
{
}

/// A call that holds nothing can end.
pub proof fn call_can_end(s: State, core: usize, t: usize, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Exit { core }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        forall|o: int| !#[trigger] s.holds(t as int, o),
    ensures
        out is Exited,
{
}

/// If an object of the kind is free, a new one can be made, for a session in any live instance that
/// the thread uses. The maker can then complete it.
pub proof fn object_can_be_made(s: State, core: usize, t: usize, kind: Kind, parent: Option<usize>, free: int, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Create { core, kind, parent }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.is_obj(free),
        s.objs[free].kind == kind,
        s.objs[free].phase == Phase::Free,
        match parent {
            None => kind != Kind::Session,
            Some(p) => {
                &&& kind == Kind::Session
                &&& s.holds(t as int, p as int)
                &&& s.objs[p as int].kind == Kind::Instance
                &&& s.objs[p as int].phase == Phase::Live
            },
        },
    ensures
        out is Created,
{
}

/// Its maker can complete a new object.
pub proof fn new_object_can_be_completed(s: State, core: usize, t: usize, o: usize, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Publish { core, obj: o }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.holds(t as int, o as int),
        s.objs[o as int].phase == Phase::New,
    ensures
        out is Published,
{
}

/// A live session or registration can be closed by its handle, by a thread that does not use it.
pub proof fn live_object_can_be_closed(s: State, core: usize, t: usize, o: int, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Close { core, kind: s.objs[o].kind, handle: number(o, s.objs[o].serial) as u32 }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.is_obj(o),
        s.objs[o].kind != Kind::Instance,
        s.objs[o].phase == Phase::Live,
        !s.holds(t as int, o),
    ensures
        out == (Out::CloseBegun { obj: o as usize }),
{
}

/// A user can enter a TA that has not ended and that nobody is in, and leave it again.
pub proof fn free_ta_can_be_entered(s: State, core: usize, t: usize, o: usize, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::EnterTa { core, obj: o }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.holds(t as int, o as int),
        s.objs[o as int].kind == Kind::Instance,
        s.objs[o as int].phase != Phase::Closing,
        s.objs[o as int].inside is None,
    ensures
        out is Entered,
        forall|out2: Out, y: State| #[trigger] step(z, Event::LeaveTa { core, obj: o }, out2, y) ==> out2 is Left,
{
    assert(z.holds(t as int, o as int));
}

/// Whoever is inside a TA can always leave it, also after a suspension and after the last call.
pub proof fn ta_can_be_left(s: State, core: usize, t: usize, o: usize, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::LeaveTa { core, obj: o }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.is_obj(o as int),
        s.objs[o as int].inside == Some(t),
    ensures
        out is Left,
        z.objs[o as int].inside is None,
{
}

/// The crash of a TA can always be reported by the thread inside, in every phase of the TA.
pub proof fn crash_is_accepted(s: State, core: usize, t: usize, o: usize, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Kill { core, obj: o }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.is_obj(o as int),
        s.objs[o as int].inside == Some(t),
    ensures
        out is Killed,
{
    assert(s.holds(t as int, o as int));
}

/// A user that is not inside can leave an object, or learns that it is the last.
pub proof fn user_can_leave(s: State, core: usize, t: usize, o: usize, out: Out, z: State)
    requires
        inv(s),
        step(s, Event::Unpin { core, obj: o }, out, z),
        core < s.cores.len(),
        s.cores[core as int] == Some(t),
        s.holds(t as int, o as int),
        s.objs[o as int].inside != Some(t),
    ensures
        out is Unpinned || out is Last,
{
}

} // verus!
