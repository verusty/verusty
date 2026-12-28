//! The events of the core that a step of this crate uses, one function for each. Each asks for what makes a refusal
//! impossible, and says exactly how the table changes. So the steps above never have to handle a refusal.
use crate::calls::*;
#[cfg(verus_only)]
use verusty_core::invariant::*;
use verusty_core::model::*;
use vstd::prelude::*;

verus! {

pub open spec fn shaped(t: State) -> bool {
    &&& t.cores.len() == CORES && t.threads.len() == THREADS && t.objs.len() == OBJECTS
    &&& forall|u: int| 0 <= u < THREADS ==> (#[trigger] t.threads[u]).pins.len() == OBJECTS
    &&& forall|o: int| 0 <= o < OBJECTS ==> (#[trigger] t.objs[o]).kind == kind_at(o)
}

pub open spec fn runs(t: State, core: usize, me: usize) -> bool {
    core < CORES && me < THREADS && t.cores[core as int] == Some(me)
}

/// Nobody but `me` uses `o`.
pub open spec fn unused(t: State, me: int, o: int) -> bool {
    forall|u: int| 0 <= u < THREADS && u != me ==> !(#[trigger] t.threads[u]).pins[o]
}

/// Nobody but `me` uses a session or the instance. So it is whenever nobody else is in the TA, since whoever waits holds
/// nothing.
pub open spec fn alone(t: State, me: int) -> bool {
    forall|u: int, o: int| 0 <= u < THREADS && u != me && MEMORIES <= o < OBJECTS ==> !#[trigger] t.threads[u].pins[o]
}

/// What `me` did was only about sessions, the instance, and its own pins of them.
pub open spec fn quiet(t: State, z: State, me: int) -> bool {
    &&& z.cores == t.cores && z.threads.len() == t.threads.len() && z.objs.len() == t.objs.len()
    &&& forall|o: int| 0 <= o < MEMORIES ==> #[trigger] z.objs[o] == t.objs[o]
    &&& forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] z.threads[u] == t.threads[u]
    &&& z.threads[me].run == t.threads[me].run && z.threads[me].serial == t.threads[me].serial
    &&& forall|o: int| 0 <= o < MEMORIES ==> #[trigger] z.threads[me].pins[o] == t.threads[me].pins[o]
}

/// The table is as `z`, and all is still as the next event needs it.
pub open spec fn becomes(old: &Threads, new: &Threads, core: usize, me: usize, z: State) -> bool {
    &&& new@ == z
    &&& new.wf() && inv(z) && shaped(z) && runs(z, core, me)
    &&& quiet(old@, z, me as int)
    &&& alone(old@, me as int) ==> alone(z, me as int)
}

pub open spec fn ready(t: &Threads, core: usize, me: usize) -> bool {
    t.wf() && shaped(t@) && runs(t@, core, me)
}

/// An instance has no sessions.
pub open spec fn no_sessions(t: State) -> bool {
    forall|k: int| MEMORIES <= k < INSTANCE ==> (#[trigger] t.objs[k]).parent is None
}

pub open spec fn some_free(t: State) -> bool {
    exists|o: int| MEMORIES <= o < INSTANCE && #[trigger] t.objs[o].phase == Phase::Free
}

/// A new object, held by its maker.
pub open spec fn made(t: State, me: int, o: int, parent: Option<usize>) -> State {
    t.set_pin(me, o, true).set_obj(o, Object { phase: Phase::New, parent, ..t.objs[o] })
}

pub open spec fn released(t: State, me: int, o: int) -> State {
    t.set_pin(me, o, false).set_obj(o, Object { phase: Phase::Free, serial: t.objs[o].serial + 1, parent: None, ..t.objs[o] })
}

/// A number leads back to its index.
pub proof fn number_names(o: int, serial: nat, h: u32)
    requires
        0 <= o < INDEXES - 1,
        h == number(o, serial),
    ensures
        index_of(h) == o,
{
    let high = serial % (SERIALS as nat);
    assert((high * 1024 + o + 1) % 1024 == o + 1) by (nonlinear_arith)
        requires
            0 <= o < 1023,
            high >= 0,
    ;
}

pub proof fn pin_twice(t: State, me: int, o: int)
    requires
        0 <= me < t.threads.len(),
        0 <= o < t.threads[me].pins.len(),
        !t.threads[me].pins[o],
    ensures
        t.set_pin(me, o, true).set_pin(me, o, false) == t,
{
    let z = t.set_pin(me, o, true).set_pin(me, o, false);
    assert(z.threads[me].pins =~= t.threads[me].pins);
    assert(z.threads =~= t.threads);
}

/// Only sessions have a parent, and it is the instance, which is live.
pub proof fn parent_is_instance(t: State, k: int)
    requires
        inv(t),
        shaped(t),
        0 <= k < OBJECTS,
        t.objs[k].parent is Some,
    ensures
        t.objs[k].parent == Some(INSTANCE),
        MEMORIES <= k < INSTANCE,
        t.objs[INSTANCE as int].phase == Phase::Live,
{
    reveal(parents_live);
    assert(t.is_obj(k));
}

pub proof fn nobody_else(t: State, me: int, o: int)
    requires
        shaped(t),
        unused(t, me, o),
    ensures
        !t.held_by_other(me, o),
{
}

pub fn create_instance(table: &mut Threads, core: usize, me: usize) -> (handle: u32)
    requires
        ready(old(table), core, me),
        old(table)@.objs[INSTANCE as int].phase == Phase::Free,
    ensures
        becomes(old(table), final(table), core, me, made(old(table)@, me as int, INSTANCE as int, None)),
        final(table)@.names(handle, Kind::Instance),
{
    let ghost t = table@;
    let out = table.step(Event::Create { core, kind: Kind::Instance, parent: None });
    proof {
        table.wf_gives_inv();
        assert(t.is_obj(INSTANCE as int) && t.objs[INSTANCE as int].kind == Kind::Instance);
    }
    match out {
        Out::Created { obj, handle } => {
            proof {
                assert(kind_at(obj as int) == Kind::Instance);
                number_names(obj as int, t.objs[obj as int].serial, handle);
            }
            handle
        },
        _ => {
            assert(false);
            0
        },
    }
}

pub fn create_session(table: &mut Threads, core: usize, me: usize) -> (r: (usize, u32))
    requires
        ready(old(table), core, me),
        some_free(old(table)@),
        old(table)@.objs[INSTANCE as int].phase == Phase::Live,
        old(table)@.threads[me as int].pins[INSTANCE as int],
    ensures
        MEMORIES <= r.0 < INSTANCE,
        old(table)@.objs[r.0 as int].phase == Phase::Free,
        becomes(old(table), final(table), core, me, made(old(table)@, me as int, r.0 as int, Some(INSTANCE))),
        final(table)@.names(r.1, Kind::Session) && index_of(r.1) == r.0,
        r.1 == number(r.0 as int, old(table)@.objs[r.0 as int].serial),
{
    let ghost t = table@;
    let out = table.step(Event::Create { core, kind: Kind::Session, parent: Some(INSTANCE) });
    proof {
        table.wf_gives_inv();
        assert(t.holds(me as int, INSTANCE as int));
        assert(t.objs[INSTANCE as int].kind == Kind::Instance);
        let o = choose|o: int| MEMORIES <= o < INSTANCE && #[trigger] t.objs[o].phase == Phase::Free;
        assert(t.is_obj(o) && t.objs[o].kind == Kind::Session);
    }
    match out {
        Out::Created { obj, handle } => {
            proof {
                assert(kind_at(obj as int) == Kind::Session);
                number_names(obj as int, t.objs[obj as int].serial, handle);
            }
            (obj, handle)
        },
        _ => {
            assert(false);
            (MEMORIES, 0)
        },
    }
}

pub fn publish(table: &mut Threads, core: usize, me: usize, o: usize)
    requires
        ready(old(table), core, me),
        MEMORIES <= o < OBJECTS,
        old(table)@.threads[me as int].pins[o as int],
        old(table)@.objs[o as int].phase == Phase::New,
    ensures
        becomes(old(table), final(table), core, me, old(table)@.set_phase(o as int, Phase::Live)),
{
    let ghost t = table@;
    let out = table.step(Event::Publish { core, obj: o });
    proof {
        table.wf_gives_inv();
        assert(t.holds(me as int, o as int));
    }
}

/// Uses a session or the instance.
pub fn pin(table: &mut Threads, core: usize, me: usize, kind: Kind, handle: u32) -> (o: usize)
    requires
        ready(old(table), core, me),
        old(table)@.names(handle, kind),
        MEMORIES <= index_of(handle) < OBJECTS,
        !old(table)@.threads[me as int].pins[index_of(handle)],
        old(table)@.objs[index_of(handle)].phase == Phase::Live,
    ensures
        o == index_of(handle),
        becomes(old(table), final(table), core, me, old(table)@.set_pin(me as int, o as int, true)),
{
    let out = table.step(Event::Pin { core, kind, handle });
    proof {
        table.wf_gives_inv();
    }
    match out {
        Out::Pinned { obj } => obj,
        _ => {
            assert(false);
            0
        },
    }
}

/// Uses the instance of session `k`, which this thread holds.
pub fn pin_instance(table: &mut Threads, core: usize, me: usize, k: usize)
    requires
        ready(old(table), core, me),
        MEMORIES <= k < INSTANCE,
        old(table)@.threads[me as int].pins[k as int],
        old(table)@.objs[k as int].parent == Some(INSTANCE),
        !old(table)@.threads[me as int].pins[INSTANCE as int],
    ensures
        becomes(old(table), final(table), core, me, old(table)@.set_pin(me as int, INSTANCE as int, true)),
{
    let ghost t = table@;
    let out = table.step(Event::PinInstance { core, session: k });
    proof {
        table.wf_gives_inv();
        assert(t.holds(me as int, k as int));
        assert(t.objs[k as int].kind == Kind::Session);
    }
}

pub fn enter_ta(table: &mut Threads, core: usize, me: usize)
    requires
        ready(old(table), core, me),
        old(table)@.threads[me as int].pins[INSTANCE as int],
        old(table)@.objs[INSTANCE as int].phase == Phase::New || old(table)@.objs[INSTANCE as int].phase == Phase::Live,
        old(table)@.objs[INSTANCE as int].inside is None,
    ensures
        becomes(old(table), final(table), core, me, old(table)@.set_inside(INSTANCE as int, Some(me))),
{
    let ghost t = table@;
    let out = table.step(Event::EnterTa { core, obj: INSTANCE });
    proof {
        table.wf_gives_inv();
        assert(t.holds(me as int, INSTANCE as int));
        assert(t.objs[INSTANCE as int].kind == Kind::Instance);
    }
}

pub fn leave_ta(table: &mut Threads, core: usize, me: usize)
    requires
        ready(old(table), core, me),
        old(table)@.objs[INSTANCE as int].inside == Some(me),
    ensures
        old(table)@.threads[me as int].pins[INSTANCE as int],
        becomes(old(table), final(table), core, me, old(table)@.set_inside(INSTANCE as int, None)),
{
    let ghost t = table@;
    proof {
        table.wf_gives_inv();
        assert(t.is_obj(INSTANCE as int));
        assert(t.holds(me as int, INSTANCE as int));
    }
    let out = table.step(Event::LeaveTa { core, obj: INSTANCE });
    proof {
        table.wf_gives_inv();
    }
}

/// Stops using a live session, which stays.
pub fn unpin_session(table: &mut Threads, core: usize, me: usize, o: usize)
    requires
        ready(old(table), core, me),
        MEMORIES <= o < INSTANCE,
        old(table)@.threads[me as int].pins[o as int],
        old(table)@.objs[o as int].phase == Phase::Live,
    ensures
        becomes(old(table), final(table), core, me, old(table)@.set_pin(me as int, o as int, false)),
{
    let ghost t = table@;
    proof {
        table.wf_gives_inv();
        assert(t.is_obj(o as int) && t.objs[o as int].kind == Kind::Session);
        assert(t.holds(me as int, o as int));
        assert(t.objs[o as int].inside is None);
    }
    let out = table.step(Event::Unpin { core, obj: o });
    proof {
        table.wf_gives_inv();
    }
}

/// Stops using the instance while a session keeps it.
pub fn unpin_instance(table: &mut Threads, core: usize, me: usize, Ghost(k): Ghost<int>)
    requires
        ready(old(table), core, me),
        old(table)@.threads[me as int].pins[INSTANCE as int],
        old(table)@.objs[INSTANCE as int].inside != Some(me),
        MEMORIES <= k < INSTANCE && old(table)@.objs[k].parent == Some(INSTANCE),
    ensures
        becomes(old(table), final(table), core, me, old(table)@.set_pin(me as int, INSTANCE as int, false)),
{
    let ghost t = table@;
    proof {
        assert(t.holds(me as int, INSTANCE as int));
        assert(t.is_child(k, INSTANCE as int));
    }
    let out = table.step(Event::Unpin { core, obj: INSTANCE });
    proof {
        table.wf_gives_inv();
    }
}

/// Stops using the live instance, from which this thread came out. True: no session is left, and the thread is in the TA
/// again, for its last run.
pub fn unpin_or_last(table: &mut Threads, core: usize, me: usize) -> (last: bool)
    requires
        ready(old(table), core, me),
        alone(old(table)@, me as int),
        old(table)@.threads[me as int].pins[INSTANCE as int],
        old(table)@.objs[INSTANCE as int].inside is None,
        old(table)@.objs[INSTANCE as int].phase == Phase::Live,
    ensures
        last == no_sessions(old(table)@),
        last ==> becomes(old(table), final(table), core, me, old(table)@.set_phase(INSTANCE as int, Phase::Closing).set_inside(INSTANCE as int, Some(me))),
        !last ==> becomes(old(table), final(table), core, me, old(table)@.set_pin(me as int, INSTANCE as int, false)),
{
    let ghost t = table@;
    proof {
        table.wf_gives_inv();
        assert(t.holds(me as int, INSTANCE as int));
        assert(unused(t, me as int, INSTANCE as int));
        nobody_else(t, me as int, INSTANCE as int);
        assert(t.objs[INSTANCE as int].kind == Kind::Instance);
        assert(t.has_child(INSTANCE as int) <==> !no_sessions(t)) by {
            if t.has_child(INSTANCE as int) {
                let k = choose|k: int| #[trigger] t.is_child(k, INSTANCE as int);
                parent_is_instance(t, k);
            }
            if !no_sessions(t) {
                let k = choose|k: int| MEMORIES <= k < INSTANCE && !((#[trigger] t.objs[k]).parent is None);
                parent_is_instance(t, k);
                assert(t.is_child(k, INSTANCE as int));
            }
        }
    }
    let out = table.step(Event::Unpin { core, obj: INSTANCE });
    proof {
        table.wf_gives_inv();
    }
    match out {
        Out::Last { .. } => true,
        _ => false,
    }
}

/// A new object is given up: it is closing, and still held.
pub fn give_up(table: &mut Threads, core: usize, me: usize, o: usize)
    requires
        ready(old(table), core, me),
        MEMORIES <= o < OBJECTS,
        unused(old(table)@, me as int, o as int),
        old(table)@.threads[me as int].pins[o as int],
        old(table)@.objs[o as int].inside is None,
        old(table)@.objs[o as int].phase == Phase::New,
    ensures
        becomes(old(table), final(table), core, me, old(table)@.set_phase(o as int, Phase::Closing)),
{
    let ghost t = table@;
    proof {
        table.wf_gives_inv();
        assert(t.holds(me as int, o as int));
        nobody_else(t, me as int, o as int);
        assert(!t.has_child(o as int)) by {
            if t.has_child(o as int) {
                let k = choose|k: int| #[trigger] t.is_child(k, o as int);
                parent_is_instance(t, k);
            }
        }
    }
    let out = table.step(Event::Unpin { core, obj: o });
    proof {
        table.wf_gives_inv();
        assert(table@ == t.set_phase(o as int, Phase::Closing).set_inside(o as int, None));
        assert(table@.objs =~= t.set_phase(o as int, Phase::Closing).objs);
    }
}

/// Nobody new gets into this session, which this thread now holds.
pub fn close(table: &mut Threads, core: usize, me: usize, handle: u32) -> (o: usize)
    requires
        ready(old(table), core, me),
        old(table)@.names(handle, Kind::Session),
        MEMORIES <= index_of(handle) < INSTANCE,
        !old(table)@.threads[me as int].pins[index_of(handle)],
        old(table)@.objs[index_of(handle)].phase == Phase::Live,
    ensures
        o == index_of(handle),
        becomes(old(table), final(table), core, me, old(table)@.set_pin(me as int, o as int, true).set_phase(o as int, Phase::Closing)),
{
    let out = table.step(Event::Close { core, kind: Kind::Session, handle });
    proof {
        table.wf_gives_inv();
    }
    match out {
        Out::CloseBegun { obj } => obj,
        _ => {
            assert(false);
            0
        },
    }
}

pub fn kill(table: &mut Threads, core: usize, me: usize)
    requires
        ready(old(table), core, me),
        old(table)@.objs[INSTANCE as int].inside == Some(me),
    ensures
        old(table)@.threads[me as int].pins[INSTANCE as int],
        becomes(old(table), final(table), core, me, old(table)@.cut_children(INSTANCE as int).set_phase(INSTANCE as int, Phase::Closing).set_inside(
            INSTANCE as int,
            None,
        )),
        no_sessions(final(table)@),
{
    let ghost t = table@;
    proof {
        table.wf_gives_inv();
        assert(t.is_obj(INSTANCE as int));
        assert(t.holds(me as int, INSTANCE as int));
        assert(t.objs[INSTANCE as int].kind == Kind::Instance);
        assert forall|o: int| 0 <= o < MEMORIES implies !#[trigger] t.is_child(o, INSTANCE as int) by {
            if t.is_child(o, INSTANCE as int) {
                parent_is_instance(t, o);
            }
        }
        assert forall|k: int| MEMORIES <= k < INSTANCE && (#[trigger] t.objs[k]).parent is Some implies t.is_child(k, INSTANCE as int) by {
            parent_is_instance(t, k);
        }
    }
    let out = table.step(Event::Kill { core, obj: INSTANCE });
    proof {
        table.wf_gives_inv();
    }
}

/// The object is gone. Its instance, if it has one, is still held.
pub fn release(table: &mut Threads, core: usize, me: usize, o: usize)
    requires
        ready(old(table), core, me),
        MEMORIES <= o < OBJECTS,
        unused(old(table)@, me as int, o as int),
        old(table)@.threads[me as int].pins[o as int],
        old(table)@.objs[o as int].phase == Phase::Closing,
        old(table)@.objs[o as int].inside != Some(me),
        old(table)@.objs[o as int].parent is Some ==> old(table)@.threads[me as int].pins[INSTANCE as int],
    ensures
        becomes(old(table), final(table), core, me, released(old(table)@, me as int, o as int)),
{
    let ghost t = table@;
    proof {
        table.wf_gives_inv();
        assert(t.holds(me as int, o as int));
        nobody_else(t, me as int, o as int);
        if t.objs[o as int].parent is Some {
            parent_is_instance(t, o as int);
            assert(t.holds(me as int, INSTANCE as int));
        }
    }
    let out = table.step(Event::Release { core, obj: o });
    proof {
        table.wf_gives_inv();
    }
}

/// The session with this handle, if it is complete and not closed, and whether its TA lives. Changes nothing.
pub fn find_session(table: &mut Threads, core: usize, me: usize, handle: u32) -> (r: Option<(usize, bool)>)
    requires
        ready(old(table), core, me),
        forall|o: int| MEMORIES <= o < OBJECTS ==> !#[trigger] old(table)@.threads[me as int].pins[o],
    ensures
        final(table).wf(),
        final(table)@ == old(table)@,
        ({
            let t = old(table)@;
            let o = index_of(handle);
            if t.names(handle, Kind::Session) && t.objs[o].phase == Phase::Live {
                r matches Some(s) && s.0 == o && s.1 == (t.objs[o].parent is Some) && MEMORIES <= o < INSTANCE
            } else {
                r is None
            }
        }),
{
    let ghost t = table@;
    let ghost n = index_of(handle);
    proof {
        table.wf_gives_inv();
        if t.names(handle, Kind::Session) {
            assert(kind_at(n) == Kind::Session);
        }
    }
    let o = match table.step(Event::Pin { core, kind: Kind::Session, handle }) {
        Out::Pinned { obj } => obj,
        _ => return None,
    };
    let ghost t1 = table@;
    proof {
        table.wf_gives_inv();
        assert(shaped(t1));
        assert(t1.objs == t.objs);
        assert(t1.holds(me as int, n));
        if t.objs[n].parent is Some {
            parent_is_instance(t, n);
        }
    }
    let alive = match table.step(Event::PinInstance { core, session: o }) {
        Out::Pinned { .. } => true,
        _ => false,
    };
    proof {
        table.wf_gives_inv();
        assert(alive == (t.objs[n].parent is Some));
        if alive {
            assert(table@ == t1.set_pin(me as int, INSTANCE as int, true));
            assert(shaped(table@));
            assert(t.objs[INSTANCE as int].inside != Some(me)) by {
                if t.objs[INSTANCE as int].inside == Some(me) {
                    assert(t.is_obj(INSTANCE as int));
                    assert(t.holds(me as int, INSTANCE as int));
                }
            }
        }
    }
    if alive {
        unpin_instance(table, core, me, Ghost(n));
        proof {
            pin_twice(t1, me as int, INSTANCE as int);
        }
    }
    assert(table@ == t1);
    unpin_session(table, core, me, o);
    proof {
        pin_twice(t, me as int, n);
    }
    Some((o, alive))
}

} // verus!
