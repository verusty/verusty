//! The table of the core while one call runs, and between two calls. Only specifications and proofs.
//!
//! Each lemma takes the events that `machine` sends for one purpose, and says what they do. So `machine` need
//! not know the rules of the core, and here they are used, not repeated.
use crate::registry::Registered;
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

/// No call is in progress, and exactly the memory that the core calls live is registered. Stage 2 has to
/// allow suspended threads here.
pub open spec fn idle(s: State, all: All) -> bool {
    &&& s.objs.len() == all.len()
    &&& s.threads.len() > 0
    &&& forall|c: int| 0 <= c < s.cores.len() ==> #[trigger] s.cores[c] is None
    &&& forall|t: int| s.is_thread(t) ==> (#[trigger] s.threads[t]).run == Run::Free
    &&& forall|o: int| s.is_obj(o) ==> (#[trigger] s.objs[o]).kind == Kind::Memory
    &&& forall|o: int| 0 <= o < all.len() ==> #[trigger] settled_entry(s, all, o)
}

/// One call is in progress, on core `c`. Its thread holds the memory `own` in which its message lies, and
/// `making`, which is not complete yet. All else is as in `idle`.
pub open spec fn busy(s: State, all: All, c: int, own: Option<int>, making: Option<int>) -> bool {
    &&& s.objs.len() == all.len()
    &&& s.threads.len() > 0
    &&& 0 <= c < s.cores.len()
    &&& s.cores[c] is Some
    &&& forall|d: int| 0 <= d < s.cores.len() && d != c ==> #[trigger] s.cores[d] is None
    &&& forall|t: int| s.is_thread(t) && t != s.cores[c]->Some_0 ==> (#[trigger] s.threads[t]).run == Run::Free
    &&& forall|o: int| s.is_obj(o) ==> (#[trigger] s.objs[o]).kind == Kind::Memory
    &&& forall|o: int| #[trigger] s.holds(s.cores[c]->Some_0 as int, o) <==> s.is_obj(o) && (own == Some(o) || making == Some(o))
    &&& own matches Some(o) ==> s.is_obj(o) && all[o] is Some && making != own
    &&& making matches Some(o) ==> {
        &&& s.is_obj(o)
        &&& s.objs[o].phase == Phase::New
        &&& all[o] matches Some(m) ==> m.handle == number(o, s.objs[o].serial)
    }
    &&& forall|o: int| 0 <= o < all.len() && making != Some(o) ==> #[trigger] settled_entry(s, all, o)
}

proof fn number_names_index(o: int, serial: nat, handle: u32)
    requires
        0 <= o < INDEXES - 1,
        handle == number(o, serial),
    ensures
        index_of(handle) == o,
{
    let high = serial % (SERIALS as nat);
    assert((high * 1024 + o + 1) % 1024 == o + 1);
}

/// Nobody else holds anything.
proof fn alone(s: State, all: All, c: int, own: Option<int>, making: Option<int>, o: int)
    requires
        inv(s),
        busy(s, all, c, own, making),
    ensures
        !s.held_by_other(s.cores[c]->Some_0 as int, o),
        !s.has_child(o),
        s.is_obj(o) ==> s.objs[o].parent is None && s.objs[o].inside is None,
{
    reveal(parents_live);
    assert forall|u: int| u != s.cores[c]->Some_0 implies !#[trigger] s.holds(u, o) by {
        if s.holds(u, o) {
            assert(s.threads[u].run == Run::Free);
        }
    }
    assert forall|k: int| !#[trigger] s.is_child(k, o) by {
        if s.is_obj(k) {
            assert(s.objs[k].kind == Kind::Memory);
        }
    }
    if s.is_obj(o) {
        assert(s.objs[o].kind == Kind::Memory);
    }
}

pub proof fn call_begins(s: State, all: All, core: usize, out: Out, z: State)
    requires
        inv(s),
        idle(s, all),
        step(s, Event::Enter { core }, out, z),
        core < s.cores.len(),
    ensures
        out is Started,
        busy(z, all, core as int, None, None),
{
    assert(s.cores[core as int] is None);
    assert(s.threads[0].run == Run::Free && s.is_thread(0));
    let t = z.cores[core as int]->Some_0 as int;
    assert forall|o: int| !#[trigger] z.holds(t, o) by {
        if z.holds(t, o) {
            assert(s.holds(t, o));
        }
    }
    assert forall|o: int| 0 <= o < all.len() implies #[trigger] settled_entry(z, all, o) by {
        assert(settled_entry(s, all, o));
    }
}

pub proof fn call_ends(s: State, all: All, core: usize, out: Out, z: State)
    requires
        inv(s),
        busy(s, all, core as int, None, None),
        step(s, Event::Exit { core }, out, z),
    ensures
        out is Exited,
        idle(z, all),
{
    let t = s.cores[core as int]->Some_0 as int;
    assert(forall|o: int| !#[trigger] s.holds(t, o));
    assert forall|o: int| 0 <= o < all.len() implies #[trigger] settled_entry(z, all, o) by {
        assert(settled_entry(s, all, o));
    }
}

/// The memory in which the message lies stays while the call runs.
pub proof fn own_is_pinned(s: State, all: All, core: usize, o: int, handle: u32, out: Out, z: State)
    requires
        inv(s),
        busy(s, all, core as int, None, None),
        0 <= o < all.len(),
        all[o] matches Some(m) && m.handle == handle,
        step(s, Event::Pin { core, kind: Kind::Memory, handle }, out, z),
    ensures
        out is Pinned,
        busy(z, all, core as int, Some(o), None),
{
    assert(settled_entry(s, all, o));
    number_names_index(o, s.objs[o].serial, handle);
    let t = s.cores[core as int]->Some_0 as int;
    assert(!s.holds(t, o));
    assert(s.objs[o].kind == Kind::Memory);
    assert(z == s.set_pin(t, o, true));
    pins_changed(s, z, t, o, true);
    assert forall|p: int| 0 <= p < all.len() implies #[trigger] settled_entry(z, all, p) by {
        assert(settled_entry(s, all, p));
    }
}

/// Who holds what after `set_pin`, for the thread itself.
proof fn pins_changed(s: State, z: State, t: int, o: int, pinned: bool)
    requires
        sizes(s),
        s.is_thread(t),
        s.is_obj(o),
        z.objs.len() == s.objs.len(),
        z.threads == s.set_pin(t, o, pinned).threads,
    ensures
        forall|k: int| #[trigger] z.holds(t, k) == if k == o { pinned } else { s.holds(t, k) },
        forall|u: int| s.is_thread(u) ==> (#[trigger] z.threads[u]).run == s.threads[u].run,
{
    assert(s.threads[t].pins.len() == s.objs.len());
}

pub proof fn own_is_unpinned(s: State, all: All, core: usize, o: usize, out: Out, z: State)
    requires
        inv(s),
        busy(s, all, core as int, Some(o as int), None),
        step(s, Event::Unpin { core, obj: o }, out, z),
    ensures
        out is Unpinned,
        busy(z, all, core as int, None, None),
{
    let t = s.cores[core as int]->Some_0 as int;
    alone(s, all, core as int, Some(o as int), None, o as int);
    assert(settled_entry(s, all, o as int));
    assert(s.holds(t, o as int));
    assert(s.objs[o as int].kind == Kind::Memory);
    assert(z == s.set_pin(t, o as int, false));
    pins_changed(s, z, t, o as int, false);
    assert forall|p: int| 0 <= p < all.len() implies #[trigger] settled_entry(z, all, p) by {
        assert(settled_entry(s, all, p));
    }
}

/// There is an object for a registration exactly if the registry has a free entry.
pub proof fn memory_is_created(s: State, all: All, core: usize, own: Option<int>, out: Out, z: State)
    requires
        inv(s),
        busy(s, all, core as int, own, None),
        step(s, Event::Create { core, kind: Kind::Memory, parent: None }, out, z),
    ensures
        match out {
            Out::Created { obj, handle } => {
                &&& obj < all.len()
                &&& all[obj as int] is None
                &&& handle == number(obj as int, z.objs[obj as int].serial)
                &&& busy(z, all, core as int, own, Some(obj as int))
            },
            _ => z == s && forall|o: int| 0 <= o < all.len() ==> #[trigger] all[o] is Some,
        },
{
    let t = s.cores[core as int]->Some_0 as int;
    match out {
        Out::Created { obj, handle } => {
            let o = obj as int;
            assert(settled_entry(s, all, o));
            assert(!s.holds(t, o));
            pins_changed(s, z, t, o, true);
            assert forall|p: int| 0 <= p < all.len() && p != o implies #[trigger] settled_entry(z, all, p) by {
                assert(settled_entry(s, all, p));
                assert(z.objs[p] == s.objs[p]);
            }
        },
        _ => {
            assert forall|o: int| 0 <= o < all.len() implies #[trigger] all[o] is Some by {
                assert(settled_entry(s, all, o));
                assert(s.is_obj(o) && s.objs[o].kind == Kind::Memory);
            }
        },
    }
}

/// `busy` looks at a new entry only for its handle.
pub proof fn new_entry_is_kept(s: State, all: All, c: int, own: Option<int>, o: int, m: Registered)
    requires
        busy(s, all, c, own, Some(o)),
        m.handle == number(o, s.objs[o].serial),
    ensures
        busy(s, all.update(o, Some(m)), c, own, Some(o)),
{
    let after = all.update(o, Some(m));
    assert forall|p: int| 0 <= p < after.len() && p != o implies #[trigger] settled_entry(s, after, p) by {
        assert(settled_entry(s, all, p));
    }
}

/// The new object has gone, and nobody saw it.
pub proof fn new_memory_is_dropped(s: State, all: All, core: usize, own: Option<int>, o: usize, out1: Out, y: State, out2: Out, z: State)
    requires
        inv(s),
        inv(y),
        busy(s, all, core as int, own, Some(o as int)),
        step(s, Event::Unpin { core, obj: o }, out1, y),
        step(y, Event::Release { core, obj: o }, out2, z),
    ensures
        out2 is Released,
        busy(z, all.update(o as int, None), core as int, own, None),
{
    let t = s.cores[core as int]->Some_0 as int;
    let after = all.update(o as int, None);
    alone(s, all, core as int, own, Some(o as int), o as int);
    assert(s.holds(t, o as int));
    assert(y.threads == s.threads);
    assert forall|u: int, k: int| #[trigger] y.holds(u, k) == s.holds(u, k) by {}
    assert(!y.held_by_other(t, o as int));
    pins_changed(y, z, t, o as int, false);
    assert forall|p: int| 0 <= p < after.len() implies #[trigger] settled_entry(z, after, p) by {
        if p != o {
            assert(settled_entry(s, all, p));
            assert(z.objs[p] == s.objs[p]);
        }
    }
}

/// The new object is complete. From now on others may use it.
pub proof fn new_memory_is_live(s: State, all: All, core: usize, own: Option<int>, o: usize, out1: Out, y: State, out2: Out, z: State)
    requires
        inv(s),
        inv(y),
        busy(s, all, core as int, own, Some(o as int)),
        all[o as int] matches Some(m) && m.complete(),
        step(s, Event::Publish { core, obj: o }, out1, y),
        step(y, Event::Unpin { core, obj: o }, out2, z),
    ensures
        out2 is Unpinned,
        busy(z, all, core as int, own, None),
{
    let t = s.cores[core as int]->Some_0 as int;
    alone(s, all, core as int, own, Some(o as int), o as int);
    assert(s.holds(t, o as int));
    assert(y.threads == s.threads);
    assert(y.holds(t, o as int));
    assert(y.objs[o as int].kind == s.objs[o as int].kind);
    assert(z == y.set_pin(t, o as int, false));
    assert forall|k: int| #[trigger] y.holds(t, k) == s.holds(t, k) by {}
    pins_changed(y, z, t, o as int, false);
    assert forall|p: int| 0 <= p < all.len() implies #[trigger] settled_entry(z, all, p) by {
        if p != o {
            assert(settled_entry(s, all, p));
            assert(z.objs[p] == s.objs[p]);
        }
    }
}

/// The core has released the memory: nobody uses it, and its handle is worthless.
pub proof fn memory_is_released(s: State, all: All, core: usize, own: Option<int>, o: usize, handle: u32, out1: Out, y: State, out2: Out, z: State)
    requires
        inv(s),
        inv(y),
        busy(s, all, core as int, own, None),
        o < all.len(),
        own != Some(o as int),
        all[o as int] matches Some(m) && m.handle == handle,
        step(s, Event::Close { core, kind: Kind::Memory, handle }, out1, y),
        step(y, Event::Release { core, obj: o }, out2, z),
    ensures
        out2 is Released,
        busy(z, all.update(o as int, None), core as int, own, None),
{
    let t = s.cores[core as int]->Some_0 as int;
    let after = all.update(o as int, None);
    assert(settled_entry(s, all, o as int));
    number_names_index(o as int, s.objs[o as int].serial, handle);
    assert(s.objs[o as int].kind == Kind::Memory);
    assert(!s.holds(t, o as int));
    alone(s, all, core as int, own, None, o as int);
    assert(y == s.set_pin(t, o as int, true).set_phase(o as int, Phase::Closing));
    pins_changed(s, y, t, o as int, true);
    assert forall|u: int| u != t implies !#[trigger] y.holds(u, o as int) by {
        if y.holds(u, o as int) {
            assert(s.holds(u, o as int));
        }
    }
    pins_changed(y, z, t, o as int, false);
    assert forall|p: int| 0 <= p < after.len() implies #[trigger] settled_entry(z, after, p) by {
        if p != o {
            assert(settled_entry(s, all, p));
            assert(z.objs[p] == s.objs[p]);
        }
    }
}

} // verus!
