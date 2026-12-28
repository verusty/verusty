//! The table of the core while one thread does something for Linux that needs no TA. Only specifications and proofs.
//!
//! Each lemma takes the events that `machine` or `serve` sends for one purpose, and says what they do. So the code need
//! not know the rules of the core, and here they are used, not repeated.
use crate::registry::Registered;
use verusty_calls::calls::{kind_at, CORES, MEMORIES, OBJECTS, THREADS};
use verusty_core::invariant::*;
use verusty_core::model::*;
use vstd::prelude::*;

verus! {

pub type All = Seq<Option<Registered>>;

/// The object behind entry `o` is complete, or there is none.
pub open spec fn settled_entry(s: State, all: All, o: int) -> bool {
    match all[o] {
        Some(m) => s.objs[o].phase == Phase::Live && m.handle == number(o, s.objs[o].serial) && m.complete(),
        None => s.objs[o].phase == Phase::Free,
    }
}

pub open spec fn no_pins() -> Seq<bool> {
    Seq::new(OBJECTS as nat, |o: int| false)
}

/// Only the memory in which the message lies.
pub open spec fn only(own: Option<int>) -> Seq<bool> {
    Seq::new(OBJECTS as nat, |o: int| own == Some(o))
}

pub open spec fn is_sized(s: State) -> bool {
    &&& s.cores.len() == CORES && s.threads.len() == THREADS && s.objs.len() == OBJECTS
    &&& forall|o: int| 0 <= o < OBJECTS ==> (#[trigger] s.objs[o]).kind == kind_at(o)
}

/// Thread `t` was free in state `a`. Since then it has run on core `core`, and it now holds the memory `pins`. Of this
/// `making` is not complete yet. Other threads are as they were: suspended, at S-EL0 on other cores, or free. So are
/// sessions and the TA.
pub open spec fn busy(a: State, s: State, all: All, core: usize, t: usize, pins: Seq<bool>, making: Option<int>) -> bool {
    &&& is_sized(a) && is_sized(s) && all.len() == MEMORIES && pins.len() == OBJECTS
    &&& core < CORES && a.cores[core as int] is None
    &&& t < THREADS && a.threads[t as int].run == Run::Free
    &&& s.cores == a.cores.update(core as int, Some(t))
    &&& s.threads == a.threads.update(t as int, Thread { run: Run::Running(core), pins, ..a.threads[t as int] })
    &&& forall|o: int| MEMORIES <= o < OBJECTS ==> !#[trigger] pins[o] && s.objs[o] == a.objs[o]
    &&& making matches Some(o) ==> {
        &&& 0 <= o < MEMORIES && pins[o]
        &&& s.objs[o].phase == Phase::New
        &&& all[o] matches Some(m) ==> m.handle == number(o, s.objs[o].serial)
    }
    &&& forall|o: int| 0 <= o < MEMORIES && making != Some(o) ==> #[trigger] settled_entry(s, all, o)
}

pub proof fn number_names_index(o: int, serial: nat, handle: u32)
    requires
        0 <= o < INDEXES - 1,
        handle == number(o, serial),
    ensures
        index_of(handle) == o,
{
    let high = serial % (SERIALS as nat);
    assert((high * 1024 + o + 1) % 1024 == o + 1);
}

/// Memory belongs to nothing, and nobody is inside of it.
proof fn memory_is_plain(s: State, o: int)
    requires
        inv(s),
        is_sized(s),
        0 <= o < MEMORIES,
    ensures
        !s.has_child(o),
        s.objs[o].parent is None,
        s.objs[o].inside is None,
        s.objs[o].kind == Kind::Memory,
{
    reveal(parents_live);
    assert(kind_at(o) == Kind::Memory);
    assert forall|k: int| !#[trigger] s.is_child(k, o) by {
        if s.is_obj(k) {
            assert(s.objs[k].kind == kind_at(k));
        }
    }
}

/// A free thread takes the call, or nothing has changed.
pub proof fn call_begins(a: State, all: All, core: usize, out: Out, z: State)
    requires
        inv(a),
        is_sized(a),
        all.len() == MEMORIES,
        forall|o: int| 0 <= o < MEMORIES ==> #[trigger] settled_entry(a, all, o),
        step(a, Event::Enter { core }, out, z),
    ensures
        match out {
            Out::Started { thread } => busy(a, z, all, core, thread, no_pins(), None) && z.objs == a.objs,
            Out::Refused(Refusal::NoThread) => z == a && core < CORES && a.cores[core as int] is None && forall|t: int|
                0 <= t < THREADS ==> #[trigger] a.threads[t].run != Run::Free,
            Out::Refused(_) => z == a && (core >= CORES || a.cores[core as int] is Some),
            _ => false,
        },
{
    if core < CORES && a.cores[core as int] is None {
        if let Out::Started { thread } = out {
            let t = thread as int;
            assert forall|o: int| 0 <= o < OBJECTS implies !#[trigger] a.threads[t].pins[o] by {
                assert(!a.holds(t, o));
            }
            assert(a.threads[t].pins =~= no_pins());
            assert forall|o: int| 0 <= o < MEMORIES implies #[trigger] settled_entry(z, all, o) by {
                assert(settled_entry(a, all, o));
            }
        } else {
            assert forall|t: int| 0 <= t < THREADS implies #[trigger] a.threads[t].run != Run::Free by {
                assert(a.is_thread(t));
            }
        }
    }
}

/// `y` is `s` with other pins of this thread.
proof fn pins_become(a: State, s: State, all: All, core: usize, t: usize, pins: Seq<bool>, o: int, pinned: bool, z: State)
    requires
        busy(a, s, all, core, t, pins, None),
        0 <= o < MEMORIES,
        z == s || z == s.set_pin(t as int, o, pinned),
        z == s ==> pins[o] == pinned,
    ensures
        busy(a, z, all, core, t, pins.update(o, pinned), None),
        z.objs == s.objs,
{
    let after = pins.update(o, pinned);
    if z == s {
        assert(after =~= pins);
    } else {
        assert(z.threads =~= a.threads.update(t as int, Thread { run: Run::Running(core), pins: after, ..a.threads[t as int] }));
    }
    assert forall|p: int| 0 <= p < MEMORIES implies #[trigger] settled_entry(z, all, p) by {
        assert(settled_entry(s, all, p));
    }
}

/// Registered memory is pinned. If the thread holds it already, nothing changes, so nobody has to look first.
pub proof fn memory_is_pinned(a: State, s: State, all: All, core: usize, t: usize, pins: Seq<bool>, o: int, handle: u32, out: Out, z: State)
    requires
        inv(s),
        busy(a, s, all, core, t, pins, None),
        0 <= o < MEMORIES,
        all[o] matches Some(m) && m.handle == handle,
        step(s, Event::Pin { core, kind: Kind::Memory, handle }, out, z),
    ensures
        busy(a, z, all, core, t, pins.update(o, true), None),
        z.objs == s.objs,
{
    assert(settled_entry(s, all, o));
    number_names_index(o, s.objs[o].serial, handle);
    memory_is_plain(s, o);
    assert(s.holds(t as int, o) == pins[o]);
    pins_become(a, s, all, core, t, pins, o, true, z);
}

/// The other way.
pub proof fn memory_is_unpinned(a: State, s: State, all: All, core: usize, t: usize, pins: Seq<bool>, o: usize, out: Out, z: State)
    requires
        inv(s),
        busy(a, s, all, core, t, pins, None),
        o < MEMORIES,
        step(s, Event::Unpin { core, obj: o }, out, z),
    ensures
        busy(a, z, all, core, t, pins.update(o as int, false), None),
        z.objs == s.objs,
{
    memory_is_plain(s, o as int);
    assert(settled_entry(s, all, o as int));
    assert(s.holds(t as int, o as int) == pins[o as int]);
    pins_become(a, s, all, core, t, pins, o as int, false, z);
}

/// Whether another call uses this memory. Suspended or at S-EL0, it held it already in `a`.
pub proof fn others_are_seen(a: State, s: State, all: All, core: usize, t: usize, pins: Seq<bool>, o: usize, out: Out, z: State)
    requires
        inv(a),
        inv(s),
        busy(a, s, all, core, t, pins, None),
        o < MEMORIES,
        pins[o as int],
        step(s, Event::Look { core, obj: o }, out, z),
    ensures
        z == s,
        out matches Out::Seen { sole, .. } && sole == !exists|u: int| 0 <= u < THREADS && #[trigger] a.threads[u].pins[o as int],
{
    let k = o as int;
    memory_is_plain(s, k);
    assert(s.holds(t as int, k));
    assert(!a.holds(t as int, k));
    if s.held_by_other(t as int, k) {
        let u = choose|u: int| u != t && #[trigger] s.holds(u, k);
        assert(a.threads[u].pins[k]);
    }
    if exists|u: int| 0 <= u < THREADS && #[trigger] a.threads[u].pins[k] {
        let u = choose|u: int| 0 <= u < THREADS && #[trigger] a.threads[u].pins[k];
        assert(a.holds(u, k));
        assert(s.holds(u, k));
    }
}

/// The thread holds nothing any more, and leaves. All threads and cores are as before the call.
pub proof fn call_ends(a: State, s: State, all: All, core: usize, t: usize, pins: Seq<bool>, out: Out, z: State)
    requires
        busy(a, s, all, core, t, pins, None),
        forall|o: int| 0 <= o < MEMORIES ==> !#[trigger] pins[o],
        a.threads[t as int].pins == no_pins(),
        step(s, Event::Exit { core }, out, z),
    ensures
        out is Exited,
        z == (State { objs: s.objs, ..a }),
        forall|o: int| 0 <= o < MEMORIES ==> #[trigger] settled_entry(z, all, o),
{
    assert forall|o: int| !#[trigger] s.holds(t as int, o) by {
        if s.is_obj(o) {
            assert(!pins[o]);
        }
    }
    assert(pins =~= no_pins());
    assert(z.cores =~= a.cores);
    assert(z.threads =~= a.threads);
    assert forall|o: int| 0 <= o < MEMORIES implies #[trigger] settled_entry(z, all, o) by {
        assert(settled_entry(s, all, o));
    }
}

/// There is an object for a registration exactly if the registry has a free entry.
pub proof fn memory_is_created(a: State, s: State, all: All, core: usize, t: usize, pins: Seq<bool>, out: Out, z: State)
    requires
        inv(s),
        busy(a, s, all, core, t, pins, None),
        step(s, Event::Create { core, kind: Kind::Memory, parent: None }, out, z),
    ensures
        match out {
            Out::Created { obj, handle } => {
                &&& obj < MEMORIES
                &&& all[obj as int] is None
                &&& !pins[obj as int]
                &&& handle == number(obj as int, z.objs[obj as int].serial)
                &&& busy(a, z, all, core, t, pins.update(obj as int, true), Some(obj as int))
            },
            _ => z == s && forall|o: int| 0 <= o < MEMORIES ==> #[trigger] all[o] is Some,
        },
{
    match out {
        Out::Created { obj, handle } => {
            let o = obj as int;
            assert(s.objs[o].kind == kind_at(o));
            assert(settled_entry(s, all, o));
            assert(!s.holds(t as int, o));
            assert(z.threads =~= a.threads.update(t as int, Thread { run: Run::Running(core), pins: pins.update(o, true), ..a.threads[t as int] }));
            assert forall|p: int| 0 <= p < MEMORIES && p != o implies #[trigger] settled_entry(z, all, p) by {
                assert(settled_entry(s, all, p));
                assert(z.objs[p] == s.objs[p]);
            }
        },
        _ => {
            assert forall|o: int| 0 <= o < MEMORIES implies #[trigger] all[o] is Some by {
                assert(settled_entry(s, all, o));
                assert(s.is_obj(o) && s.objs[o].kind == kind_at(o));
            }
        },
    }
}

/// `busy` looks at a new entry only for its handle.
pub proof fn new_entry_is_kept(a: State, s: State, all: All, core: usize, t: usize, pins: Seq<bool>, o: int, m: Registered)
    requires
        busy(a, s, all, core, t, pins, Some(o)),
        m.handle == number(o, s.objs[o].serial),
    ensures
        busy(a, s, all.update(o, Some(m)), core, t, pins, Some(o)),
{
    let after = all.update(o, Some(m));
    assert forall|p: int| 0 <= p < MEMORIES && p != o implies #[trigger] settled_entry(s, after, p) by {
        assert(settled_entry(s, all, p));
    }
}

/// The new object has gone, and nobody saw it.
pub proof fn new_memory_is_dropped(
    a: State,
    s: State,
    all: All,
    core: usize,
    t: usize,
    pins: Seq<bool>,
    o: usize,
    out1: Out,
    y: State,
    out2: Out,
    z: State,
)
    requires
        inv(s),
        inv(y),
        busy(a, s, all, core, t, pins, Some(o as int)),
        step(s, Event::Unpin { core, obj: o }, out1, y),
        step(y, Event::Release { core, obj: o }, out2, z),
    ensures
        out2 is Released,
        busy(a, z, all.update(o as int, None), core, t, pins.update(o as int, false), None),
{
    let k = o as int;
    let th = t as int;
    let after = all.update(k, None);
    memory_is_plain(s, k);
    assert(s.holds(th, k));
    assert(!s.held_by_other(th, k)) by {
        reveal(new_private);
        if s.held_by_other(th, k) {
            let u = choose|u: int| u != th && #[trigger] s.holds(u, k);
            assert(s.holds(u, k) && s.holds(th, k));
        }
    }
    assert(y == s.set_phase(k, Phase::Closing).set_inside(k, None));
    assert forall|u: int, p: int| #[trigger] y.holds(u, p) == s.holds(u, p) by {}
    assert(!y.held_by_other(th, k));
    assert(z.threads =~= a.threads.update(th, Thread { run: Run::Running(core), pins: pins.update(k, false), ..a.threads[th] }));
    assert forall|p: int| 0 <= p < MEMORIES implies #[trigger] settled_entry(z, after, p) by {
        if p != k {
            assert(settled_entry(s, all, p));
            assert(z.objs[p] == s.objs[p]);
        }
    }
}

/// The new object is complete. From now on others may use it.
pub proof fn new_memory_is_live(
    a: State,
    s: State,
    all: All,
    core: usize,
    t: usize,
    pins: Seq<bool>,
    o: usize,
    out1: Out,
    y: State,
    out2: Out,
    z: State,
)
    requires
        inv(s),
        inv(y),
        busy(a, s, all, core, t, pins, Some(o as int)),
        all[o as int] matches Some(m) && m.complete(),
        step(s, Event::Publish { core, obj: o }, out1, y),
        step(y, Event::Unpin { core, obj: o }, out2, z),
    ensures
        out2 is Unpinned,
        busy(a, z, all, core, t, pins.update(o as int, false), None),
{
    let k = o as int;
    let th = t as int;
    memory_is_plain(s, k);
    assert(s.holds(th, k));
    assert(y == s.set_phase(k, Phase::Live));
    assert(y.holds(th, k));
    assert(z == y.set_pin(th, k, false));
    assert(z.threads =~= a.threads.update(th, Thread { run: Run::Running(core), pins: pins.update(k, false), ..a.threads[th] }));
    assert forall|p: int| 0 <= p < MEMORIES implies #[trigger] settled_entry(z, all, p) by {
        if p != k {
            assert(settled_entry(s, all, p));
            assert(z.objs[p] == s.objs[p]);
        }
    }
}

/// The core has released the memory: nobody uses it, and its handle is worthless.
pub proof fn memory_is_released(
    a: State,
    s: State,
    all: All,
    core: usize,
    t: usize,
    pins: Seq<bool>,
    o: usize,
    handle: u32,
    out1: Out,
    y: State,
    out2: Out,
    z: State,
)
    requires
        inv(s),
        inv(y),
        busy(a, s, all, core, t, pins, None),
        o < MEMORIES,
        !pins[o as int],
        !exists|u: int| 0 <= u < THREADS && #[trigger] a.threads[u].pins[o as int],
        all[o as int] matches Some(m) && m.handle == handle,
        step(s, Event::Close { core, kind: Kind::Memory, handle }, out1, y),
        step(y, Event::Release { core, obj: o }, out2, z),
    ensures
        out2 is Released,
        busy(a, z, all.update(o as int, None), core, t, pins, None),
{
    let k = o as int;
    let th = t as int;
    let after = all.update(k, None);
    assert(settled_entry(s, all, k));
    number_names_index(k, s.objs[k].serial, handle);
    memory_is_plain(s, k);
    assert(!s.holds(th, k));
    assert(y == s.set_pin(th, k, true).set_phase(k, Phase::Closing));
    assert forall|u: int| u != th implies !#[trigger] y.holds(u, k) by {
        if y.holds(u, k) {
            assert(a.threads[u].pins[k]);
        }
    }
    assert(y.holds(th, k));
    memory_is_plain(y, k);
    assert(pins.update(k, true).update(k, false) =~= pins);
    assert(z.threads =~= a.threads.update(th, Thread { run: Run::Running(core), pins, ..a.threads[th] }));
    assert forall|p: int| 0 <= p < MEMORIES implies #[trigger] settled_entry(z, after, p) by {
        if p != k {
            assert(settled_entry(s, all, p));
            assert(z.objs[p] == s.objs[p]);
        }
    }
}

} // verus!
