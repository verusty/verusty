//! What is true in every reachable state, and the proof that every step keeps it.
use crate::model::*;
use vstd::prelude::*;

verus! {

pub open spec fn sizes(s: State) -> bool {
    &&& s.cores.len() <= usize::MAX
    &&& s.threads.len() < INDEXES
    &&& s.objs.len() < INDEXES
    &&& forall|t: int| s.is_thread(t) ==> (#[trigger] s.threads[t]).pins.len() == s.objs.len()
}

/// Cores and threads agree on who runs where.
pub open spec fn placed(s: State) -> bool {
    &&& forall|c: int| 0 <= c < s.cores.len() ==> (#[trigger] s.cores[c] matches Some(t) ==> {
        &&& s.is_thread(t as int)
        &&& s.threads[t as int].run == Run::Running(c as usize)
    })
    &&& forall|t: int| s.is_thread(t) ==> ((#[trigger] s.threads[t]).run matches Run::Running(c) ==> {
        &&& c < s.cores.len()
        &&& s.cores[c as int] == Some(t as usize)
    })
}

/// Some thread uses `o`.
pub open spec fn held(s: State, o: int) -> bool {
    exists|t: int| #[trigger] s.holds(t, o)
}

/// Only threads in use hold objects, and only objects in use are held.
pub open spec fn pins_live(s: State) -> bool {
    forall|t: int, o: int| #[trigger] s.holds(t, o) ==> s.threads[t].run != Run::Free && s.objs[o].phase != Phase::Free
}

/// Every object that must be cleared away one day has somebody who will do it.
#[verifier::opaque]
pub open spec fn nothing_stranded(s: State) -> bool {
    forall|o: int| s.is_obj(o) ==> match (#[trigger] s.objs[o]).phase {
        Phase::Free => true,
        Phase::New | Phase::Closing => held(s, o),
        Phase::Live => s.objs[o].kind == Kind::Instance ==> held(s, o) || s.has_child(o),
    }
}

/// Only its maker holds a new object.
#[verifier::opaque]
pub open spec fn new_private(s: State) -> bool {
    forall|t: int, u: int, o: int| #[trigger] s.holds(t, o) && #[trigger] s.holds(u, o) && s.objs[o].phase == Phase::New ==> t == u
}

/// Only sessions have an instance, and it is alive.
#[verifier::opaque]
pub open spec fn parents_live(s: State) -> bool {
    forall|k: int| s.is_obj(k) ==> ((#[trigger] s.objs[k]).parent matches Some(p) ==> {
        &&& s.objs[k].kind == Kind::Session
        &&& s.objs[k].phase != Phase::Free
        &&& s.is_obj(p as int)
        &&& s.objs[p as int].kind == Kind::Instance
        &&& s.objs[p as int].phase == Phase::Live
    })
}

/// Whoever is inside a TA also holds it.
pub open spec fn insides_held(s: State) -> bool {
    forall|o: int| s.is_obj(o) ==> ((#[trigger] s.objs[o]).inside matches Some(t) ==> {
        &&& s.objs[o].kind == Kind::Instance
        &&& s.holds(t as int, o)
    })
}

pub open spec fn inv(s: State) -> bool {
    &&& sizes(s)
    &&& placed(s)
    &&& pins_live(s)
    &&& nothing_stranded(s)
    &&& new_private(s)
    &&& parents_live(s)
    &&& insides_held(s)
}

pub proof fn init_has_inv(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
    reveal(nothing_stranded);
    reveal(new_private);
    reveal(parents_live);
    assert forall|t: int, o: int| !#[trigger] s.holds(t, o) by {}
}

/// The parts about objects depend only on who holds what and on the objects.
proof fn same_pins(s: State, z: State)
    requires
        inv(s),
        sizes(z),
        z.objs == s.objs,
        z.threads.len() == s.threads.len(),
        forall|t: int| s.is_thread(t) ==> (#[trigger] z.threads[t]).pins == s.threads[t].pins,
        forall|t: int, o: int| #[trigger] s.holds(t, o) ==> z.threads[t].run != Run::Free,
    ensures
        pins_live(z),
        nothing_stranded(z),
        new_private(z),
        parents_live(z),
        insides_held(z),
{
    reveal(nothing_stranded);
    reveal(new_private);
    reveal(parents_live);
    assert forall|t: int, o: int| #[trigger] z.holds(t, o) == s.holds(t, o) by {}
    assert forall|o: int| z.is_obj(o) implies held(z, o) == held(s, o) by {
        if held(s, o) {
            let t = choose|t: int| #[trigger] s.holds(t, o);
            assert(z.holds(t, o));
        }
    }
    assert forall|o: int| #[trigger] z.has_child(o) == s.has_child(o) by {
        if s.has_child(o) {
            let k = choose|k: int| #[trigger] s.is_child(k, o);
            assert(z.is_child(k, o));
        }
        if z.has_child(o) {
            let k = choose|k: int| #[trigger] z.is_child(k, o);
            assert(s.is_child(k, o));
        }
    }
}

/// If `k` had a user, it still has one, unless its only user was `t` and left.
proof fn still_held(s: State, z: State, t: int, o: int, pinned: bool, k: int)
    requires
        object_change(s, z, t, o, pinned),
        s.is_obj(k),
        held(s, k),
        k != o || pinned || s.held_by_other(t, o),
    ensures
        held(z, k),
{
    if k == o && pinned {
        assert(z.holds(t, o));
    } else if k == o {
        let u = choose|u: int| u != t && #[trigger] s.holds(u, o);
        assert(z.holds(u, k));
    } else {
        let u = choose|u: int| #[trigger] s.holds(u, k);
        assert(z.holds(u, k));
    }
}

/// Thread `t`, which runs, changes object `o`, and afterwards holds it or not. This covers every
/// event that touches an object, and says what such an event must respect.
spec fn object_change(s: State, z: State, t: int, o: int, pinned: bool) -> bool {
    &&& s.is_thread(t)
    &&& s.is_obj(o)
    &&& s.threads[t].run is Running
    &&& z.cores == s.cores
    &&& z.threads.len() == s.threads.len()
    &&& forall|u: int| s.is_thread(u) ==> {
        &&& (#[trigger] z.threads[u]).run == s.threads[u].run
        &&& z.threads[u].pins.len() == s.objs.len()
    }
    &&& forall|u: int, k: int| #[trigger] z.holds(u, k) == if u == t && k == o { pinned } else { s.holds(u, k) }
    // Other objects keep all but perhaps their instance.
    &&& z.objs.len() == s.objs.len()
    &&& forall|k: int| s.is_obj(k) && k != o ==> {
        &&& (#[trigger] z.objs[k]).kind == s.objs[k].kind
        &&& z.objs[k].phase == s.objs[k].phase
        &&& z.objs[k].inside == s.objs[k].inside
        &&& z.objs[k].parent == s.objs[k].parent || z.objs[k].parent is None && s.objs[k].parent == Some(o as usize)
            && z.objs[o].phase == Phase::Closing
    }
    // The object itself: somebody is left who will clear it away.
    &&& match z.objs[o].phase {
        Phase::Free => !pinned && !s.held_by_other(t, o),
        Phase::New => pinned && !s.held_by_other(t, o),
        Phase::Live => z.objs[o].kind == Kind::Instance ==> pinned || s.held_by_other(t, o) || s.has_child(o),
        Phase::Closing => pinned || s.held_by_other(t, o),
    }
    &&& z.objs[o].kind == s.objs[o].kind
    // Only the thread itself goes inside, and nobody leaves the object from inside.
    &&& (z.objs[o].inside matches Some(u) ==> {
        &&& z.objs[o].kind == Kind::Instance
        &&& if u == t { pinned } else { s.objs[o].inside == Some(u) }
    })
    // An instance that ends has no session.
    &&& s.objs[o].phase == Phase::Live && z.objs[o].phase != Phase::Live ==> forall|k: int| !#[trigger] z.is_child(k, o)
    &&& (z.objs[o].parent matches Some(p) ==> {
        &&& p != o
        &&& z.objs[o].kind == Kind::Session
        &&& z.objs[o].phase != Phase::Free
        &&& s.is_obj(p as int)
        &&& s.objs[p as int].kind == Kind::Instance
        &&& s.objs[p as int].phase == Phase::Live
    })
    // An instance that loses a session has another user.
    &&& (s.objs[o].parent matches Some(p) ==> z.objs[o].parent == Some(p) || s.holds(t, p as int))
}

proof fn change_strands_nothing(s: State, z: State, t: int, o: int, pinned: bool)
    requires
        inv(s),
        object_change(s, z, t, o, pinned),
    ensures
        nothing_stranded(z),
{
    reveal(nothing_stranded);
    reveal(parents_live);
    assert forall|k: int| z.is_obj(k) implies match (#[trigger] z.objs[k]).phase {
        Phase::Free => true,
        Phase::New | Phase::Closing => held(z, k),
        Phase::Live => z.objs[k].kind == Kind::Instance ==> held(z, k) || z.has_child(k),
    } by {
        assert(s.is_obj(k) && s.objs[k].kind == z.objs[k].kind);
        if held(s, k) && (k != o || pinned || s.held_by_other(t, o)) {
            still_held(s, z, t, o, pinned, k);
        } else if k == o && pinned {
            assert(z.holds(t, o));
        } else if k == o && s.held_by_other(t, o) {
            let u = choose|u: int| u != t && #[trigger] s.holds(u, o);
            assert(z.holds(u, k));
        } else if s.has_child(k) && z.objs[k].phase == Phase::Live && z.objs[k].kind == Kind::Instance {
            let j = choose|j: int| #[trigger] s.is_child(j, k);
            assert(s.objs[j].parent == Some(k as usize));
            if j == o {
                assert(z.is_child(j, k) || z.holds(t, k));
            } else {
                assert(z.objs[j].kind == s.objs[j].kind);
                assert(z.is_child(j, k));
            }
        }
    }
}

/// For one object. With the statement about all of them in sight the prover goes from parent to parent, and needs 2 GB.
proof fn change_keeps_parent(s: State, z: State, t: int, o: int, pinned: bool, k: int)
    requires
        inv(s),
        object_change(s, z, t, o, pinned),
        z.is_obj(k),
    ensures
        z.objs[k].parent matches Some(p) ==> {
            &&& z.objs[k].kind == Kind::Session
            &&& z.objs[k].phase != Phase::Free
            &&& z.is_obj(p as int)
            &&& z.objs[p as int].kind == Kind::Instance
            &&& z.objs[p as int].phase == Phase::Live
        },
{
    parent_is_live(s, k);
    if z.objs[k].parent is Some {
        let p = z.objs[k].parent->Some_0 as int;
        if k != o {
            assert(s.objs[k].parent == z.objs[k].parent);
            if p == o {
                assert(z.is_child(k, o));
            }
        }
    }
}

proof fn change_keeps_parents(s: State, z: State, t: int, o: int, pinned: bool)
    requires
        inv(s),
        object_change(s, z, t, o, pinned),
    ensures
        parents_live(z),
{
    hide(inv);
    hide(object_change);
    reveal(parents_live);
    assert forall|k: int| z.is_obj(k) implies ((#[trigger] z.objs[k]).parent matches Some(p) ==> {
        &&& z.objs[k].kind == Kind::Session
        &&& z.objs[k].phase != Phase::Free
        &&& z.is_obj(p as int)
        &&& z.objs[p as int].kind == Kind::Instance
        &&& z.objs[p as int].phase == Phase::Live
    }) by {
        change_keeps_parent(s, z, t, o, pinned, k);
    }
}

proof fn change_keeps_privacy(s: State, z: State, t: int, o: int, pinned: bool)
    requires
        inv(s),
        object_change(s, z, t, o, pinned),
    ensures
        new_private(z),
        pins_live(z),
{
    reveal(new_private);
    assert forall|a: int, b: int, k: int| #[trigger] z.holds(a, k) && #[trigger] z.holds(b, k) && z.objs[k].phase
        == Phase::New implies a == b by {
        if k == o {
            assert(a != t ==> s.holds(a, o));
            assert(b != t ==> s.holds(b, o));
        } else {
            assert(s.holds(a, k) && s.holds(b, k));
        }
    }
    assert forall|u: int, k: int| #[trigger] z.holds(u, k) implies z.threads[u].run != Run::Free && z.objs[k].phase
        != Phase::Free by {
        assert(!(u == t && k == o) ==> s.holds(u, k));
    }
}

proof fn change_keeps_inv(s: State, z: State, t: int, o: int, pinned: bool)
    requires
        inv(s),
        object_change(s, z, t, o, pinned),
    ensures
        inv(z),
{
    change_strands_nothing(s, z, t, o, pinned);
    change_keeps_parents(s, z, t, o, pinned);
    change_keeps_privacy(s, z, t, o, pinned);
    assert forall|k: int| z.is_obj(k) implies ((#[trigger] z.objs[k]).inside matches Some(u) ==> {
        &&& z.objs[k].kind == Kind::Instance
        &&& z.holds(u as int, k)
    }) by {
        if let Some(u) = z.objs[k].inside {
            assert(s.is_obj(k) && s.objs[k].kind == z.objs[k].kind);
            assert(z.holds(u as int, k) || s.holds(u as int, k));
        }
    }
}

/// The main lemma: every step keeps the invariant.
pub proof fn step_keeps_inv(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
    ensures
        inv(z),
{
    let c = e.core();
    if out is Refused || z == s {
        assert(z == s);
    } else {
        match e {
            Event::Enter { .. } | Event::Resume { .. } | Event::Suspend { .. } | Event::Exit { .. } | Event::Look { .. } | Event::Others { .. } => {
                same_pins(s, z);
            },
            _ => {
                let t = s.cores[c]->Some_0 as int;
                assert(s.is_thread(t));
                match e {
                    Event::Create { .. } => create_keeps_inv(s, c, t, e, out, z),
                    Event::Unpin { .. } => unpin_keeps_inv(s, c, t, e, out, z),
                    Event::Close { .. } => close_keeps_inv(s, c, t, e, out, z),
                    Event::Kill { .. } => kill_keeps_inv(s, c, t, e, out, z),
                    Event::Release { .. } => release_keeps_inv(s, c, t, e, out, z),
                    _ => pin_keeps_inv(s, c, t, e, out, z),
                }
            },
        }
    }
}

/// `parents_live` for one object. Revealing it all makes the proofs below slow.
pub proof fn parent_is_live(s: State, k: int)
    requires
        inv(s),
        s.is_obj(k),
    ensures
        s.objs[k].parent matches Some(p) ==> {
            &&& p != k
            &&& s.objs[k].kind == Kind::Session
            &&& s.objs[k].phase != Phase::Free
            &&& s.is_obj(p as int)
            &&& s.objs[p as int].kind == Kind::Instance
            &&& s.objs[p as int].phase == Phase::Live
        },
{
    reveal(parents_live);
}

proof fn create_keeps_inv(s: State, c: int, t: int, e: Event, out: Out, z: State)
    requires
        inv(s),
        s.is_thread(t),
        s.threads[t].run is Running,
        thread_step(s, c, t, e, out, z),
        !(out is Refused),
        e is Create,
    ensures
        inv(z),
{
    let o = out->Created_obj as int;
    parent_is_live(s, o);
    assert(forall|u: int| !#[trigger] s.holds(u, o));
    assert(object_change(s, z, t, o, true));
    change_keeps_inv(s, z, t, o, true);
}

proof fn pin_keeps_inv(s: State, c: int, t: int, e: Event, out: Out, z: State)
    requires
        inv(s),
        s.is_thread(t),
        s.threads[t].run is Running,
        thread_step(s, c, t, e, out, z),
        !(out is Refused),
        e is Pin || e is PinInstance || e is Publish || e is EnterTa || e is LeaveTa,
    ensures
        inv(z),
{
    let o = match e {
        Event::Publish { obj, .. } => obj as int,
        Event::Pin { handle, .. } => index_of(handle),
        Event::EnterTa { obj, .. } => obj as int,
        Event::LeaveTa { obj, .. } => obj as int,
        _ => {
            parent_is_live(s, e->PinInstance_session as int);
            s.objs[e->PinInstance_session as int].parent->Some_0 as int
        },
    };
    parent_is_live(s, o);
    if s.objs[o].phase == Phase::New {
        reveal(new_private);
        assert(s.holds(t, o));
    }
    assert(object_change(s, z, t, o, true));
    change_keeps_inv(s, z, t, o, true);
}

proof fn unpin_keeps_inv(s: State, c: int, t: int, e: Event, out: Out, z: State)
    requires
        inv(s),
        s.is_thread(t),
        s.threads[t].run is Running,
        thread_step(s, c, t, e, out, z),
        !(out is Refused),
        e is Unpin,
    ensures
        inv(z),
{
    let o = e->Unpin_obj as int;
    assert(s.holds(t, o));
    parent_is_live(s, o);
    if s.has_child(o) {
        let k = choose|k: int| #[trigger] s.is_child(k, o);
        parent_is_live(s, k);
        assert(s.objs[k].parent == Some(o as usize));
        assert(s.objs[o].phase == Phase::Live);
    }
    if out is Last {
        assert forall|k: int| !#[trigger] z.is_child(k, o) by {
            assert(!s.is_child(k, o));
        }
    } else if s.objs[o].phase == Phase::New {
        reveal(new_private);
        let u = choose|u: int| u != t && #[trigger] s.holds(u, o);
        assert(s.holds(u, o));
    }
    assert(object_change(s, z, t, o, out is Last));
    change_keeps_inv(s, z, t, o, out is Last);
}

proof fn close_keeps_inv(s: State, c: int, t: int, e: Event, out: Out, z: State)
    requires
        inv(s),
        s.is_thread(t),
        s.threads[t].run is Running,
        thread_step(s, c, t, e, out, z),
        !(out is Refused),
        e is Close,
    ensures
        inv(z),
{
    let o = index_of(e->Close_handle);
    // Only instances have sessions, and Linux cannot close an instance.
    assert forall|k: int| !#[trigger] s.is_child(k, o) by {
        reveal(parents_live);
        if s.is_child(k, o) {
            assert(s.objs[k].parent == Some(o as usize));
        }
    }
    assert forall|k: int| !#[trigger] z.is_child(k, o) by {
        assert(!s.is_child(k, o));
    }
    assert(s.objs[o].parent matches Some(p) ==> p != o && s.is_obj(p as int) && s.objs[p as int].kind == Kind::Instance
        && s.objs[p as int].phase == Phase::Live && s.objs[o].kind == Kind::Session) by {
        reveal(parents_live);
    }
    assert(object_change(s, z, t, o, true));
    change_keeps_inv(s, z, t, o, true);
}

proof fn kill_keeps_inv(s: State, c: int, t: int, e: Event, out: Out, z: State)
    requires
        inv(s),
        s.is_thread(t),
        s.threads[t].run is Running,
        thread_step(s, c, t, e, out, z),
        !(out is Refused),
        e is Kill,
    ensures
        inv(z),
{
    let o = e->Kill_obj as int;
    assert(s.objs[o].parent is None) by {
        reveal(parents_live);
    }
    assert(!s.is_child(o, o));
    assert forall|k: int| !#[trigger] z.is_child(k, o) by {
        assert(z.is_child(k, o) ==> s.is_child(k, o));
    }
    assert(object_change(s, z, t, o, true));
    change_keeps_inv(s, z, t, o, true);
}

proof fn release_keeps_inv(s: State, c: int, t: int, e: Event, out: Out, z: State)
    requires
        inv(s),
        s.is_thread(t),
        s.threads[t].run is Running,
        thread_step(s, c, t, e, out, z),
        !(out is Refused),
        e is Release,
    ensures
        inv(z),
{
    let o = e->Release_obj as int;
    parent_is_live(s, o);
    assert(object_change(s, z, t, o, false));
    change_keeps_inv(s, z, t, o, false);
}

} // verus!
