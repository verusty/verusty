//! Memory by FF-A: `adopt` before a message, `sweep` after it. The step in between is that of `serve`, as by SMC.
use crate::config::*;
#[cfg(verus_only)]
use crate::facts::*;
use crate::machine::*;
use crate::outcome::Known;
#[cfg(verus_only)]
use crate::outcome::*;
use crate::promise::*;
#[cfg(verus_only)]
use crate::registry::*;
#[cfg(verus_only)]
use crate::serve::*;
#[cfg(verus_only)]
use crate::step::*;
#[cfg(verus_only)]
use crate::turn::*;
#[cfg(verus_only)]
use verusty_calls::calls::OBJECTS;
#[cfg(verus_only)]
use verusty_core::invariant::inv;
#[cfg(verus_only)]
use verusty_core::model::State;
use verusty_core::model::{Event, Kind, Out};
use vstd::prelude::*;

verus! {

/// An entry of the registry is just what the endpoint has from the manager under this name.
pub open spec fn is_lent(m: Registered, h: Option<Held>) -> bool {
    &&& h == Some(Held { pages: m.pages, write: true, secure: false, given: m.pages.len() })
    &&& m.offset == 0 && m.size == m.pages.len() * PAGE
}

/// Endpoint and manager agree on what the endpoint has.
pub open spec fn agrees<M: Manager>(k: Known, m: &M) -> bool {
    &&& forall|o: int| 0 <= o < k.all.len() ==> (#[trigger] k.all[o] matches Some(r) ==> is_lent(r, m.held(r.cookie)))
    &&& forall|id: u64| #[trigger] m.held(id) is Some ==> exists|o: int| has_cookie(k.all, o, id)
}

/// Every share that the endpoint has is used by a call.
pub open spec fn none_is_idle(a: Kernel) -> bool {
    forall|o: int| 0 <= o < a.known.all.len() && #[trigger] a.known.all[o] is Some ==> is_pinned(a.threads, o)
}

/// Only what is registered has changed, and of that nothing that a call uses.
pub open spec fn only_memory(a: Kernel, z: Kernel) -> bool {
    &&& z.calls == a.calls && z.pending == a.pending
    &&& z.known == (Known { all: z.known.all, pieces: z.known.pieces, ..a.known })
    &&& z.threads == (State { objs: z.threads.objs, ..a.threads })
    // Sessions and the TA are as before.
    &&& z.threads.objs.len() == a.threads.objs.len()
    &&& forall|o: int| MEMORIES <= o < OBJECTS ==> #[trigger] z.threads.objs[o] == a.threads.objs[o]
    &&& z.known.all.len() == a.known.all.len()
    &&& forall|o: int| 0 <= o < MEMORIES && #[trigger] is_pinned(a.threads, o) ==> z.known.all[o] == a.known.all[o]
}

/// Before a message: at most this share is new.
pub open spec fn adopts(a: Kernel, z: Kernel, id: u64) -> bool {
    &&& only_memory(a, z)
    &&& z.known == a.known || exists|o: int, m: Registered| #[trigger] added(a.known, z.known, o, m) && m.cookie == id
}

/// After it: some are gone.
pub open spec fn sweeps(a: Kernel, z: Kernel) -> bool {
    &&& only_memory(a, z)
    &&& forall|o: int| 0 <= o < MEMORIES ==> #[trigger] z.known.all[o] is None || z.known.all[o] == a.known.all[o]
}

/// The manager lends this share.
pub open spec fn may_do<M: Manager>(m: &M, id: u64) -> bool {
    m.is_sure() && m.room() > 0 && m.lends(id) is Some
}

/// And there is room for it here.
pub open spec fn will_do<M: Manager>(k: Known, m: &M, id: u64) -> bool {
    &&& may_do(m, id) && id != 0
    &&& m.lends(id) matches Some(p) && p.len() <= MOST_PAGES && room_for(k.pieces, p.len() as int) && forall|i: int|
        0 <= i < p.len() ==> k.ram.normal(#[trigger] p[i])
    &&& exists|o: int| 0 <= o < MEMORIES && #[trigger] k.all[o] is None
}

/// How many pages the ranges name.
fn count(words: &[u64; PAGE_WORDS], n: usize, most: u64) -> (r: u64)
    requires
        n <= PAGE_WORDS / 2,
        ranged(words@, n as int).len() <= most,
    ensures
        r == ranged(words@, n as int).len(),
{
    let mut k: usize = 0;
    let mut r: u64 = 0;
    while k < n
        invariant
            k <= n <= PAGE_WORDS / 2,
            r == ranged(words@, k as int).len(),
            ranged(words@, n as int).len() <= most,
        decreases n - k,
    {
        proof {
            ranged_grows(words@, k + 1, n as int);
        }
        r += words[2 * k + 1] % 0x1_0000_0000;
        k += 1;
    }
    r
}

/// Reads the rest of a list that is of no use, and gives the memory back. A manager takes nothing back before its list was
/// read to the end.
fn drain<M: Manager>(lender: &mut M, id: u64, rest: u64, into: &mut [u64; PAGE_WORDS])
    requires
        old(lender).wf(),
        old(lender).held(id) matches Some(h) && h.given + rest == h.pages.len(),
    ensures
        final(lender).wf(),
        final(lender).held(id) is None,
        others_are_held(old(lender), final(lender), id),
        final(lender).rest() == old(lender).rest(),
        still_lends(old(lender), final(lender), 0),
{
    let mut left = rest;
    while left > 0
        invariant
            lender.wf(),
            others_are_held(old(lender), lender, id),
            lender.rest() == old(lender).rest(),
            still_lends(old(lender), lender, 0),
            lender.held(id) matches Some(h) && h.given + left == h.pages.len(),
        decreases left,
    {
        match lender.more(id, into) {
            None => return,
            Some(n) => {
                left -= count(into, n, left);
            },
        }
    }
    lender.relinquish(id);
}

impl Adapter {
    /// `n` more ranges, which lie in `copy`, are pages of the new entry `obj`. False if one is not normal memory.
    fn take_ranges(&mut self, a: Ghost<Adapter>, core: usize, t: Ghost<usize>, obj: usize, n: usize, b: Ghost<Known>) -> (ok: bool)
        requires
            obj < MEMORIES,
            n <= PAGE_WORDS / 2,
            old(self).serves(a@, core, t@, no_pins().update(obj as int, true), Some(obj as int)),
            old(self).registry@[obj as int] matches Some(m) && added(b@, old(self).known(), obj as int, m) && m.pages.len() + ranged(old(self).copy@, n as int).len()
                <= page_count(m.offset, m.size),
        ensures
            final(self).serves(a@, core, t@, no_pins().update(obj as int, true), Some(obj as int)),
            final(self).window == old(self).window,
            final(self).registry@[obj as int] matches Some(z) && added(b@, final(self).known(), obj as int, z) && (old(self).registry@[obj as int] matches Some(m)
                && z == Registered { pages: z.pages, ..m } && (ok ==> z.pages == m.pages + ranged(old(self).copy@, n as int))),
            !ok ==> exists|i: int| 0 <= i < ranged(old(self).copy@, n as int).len() && !b@.ram.normal(#[trigger] ranged(old(self).copy@, n as int)[i]),
    {
        let ghost all = self.registry@;
        let ghost held = no_pins().update(obj as int, true);
        assert(self.copy@.skip(0) =~= self.copy@);
        let ok = self.registry.take_ranges(obj, &self.copy, 0, n, &self.map);
        proof {
            let m = all[obj as int]->0;
            let z = self.registry@[obj as int]->0;
            new_entry_is_kept(a@.threads(), self.threads(), all, core, t@, held, obj as int, z);
            assert forall|i: int| 0 <= i < z.pages.len() implies self.map@.normal(#[trigger] z.pages[i]) by {
                if i < m.pages.len() {
                    assert(z.pages[i] == all[obj as int]->Some_0.pages[i]);
                }
            }
            entry_keeps_normal(all, obj as int, z, self.map@);
            assert(self.registry@ =~= b@.all.update(obj as int, Some(z)));
        }
        ok
    }

    /// Gets a share from the manager and registers it. If that fails, the endpoint has nothing of it.
    fn take_over<M: Manager>(&mut self, a: Ghost<Adapter>, core: usize, t: Ghost<usize>, id: u64, lender: &mut M)
        requires
            old(self).serves(a@, core, t@, no_pins(), None),
            old(self).known() == a@.known(),
            old(lender).wf(),
            agrees(a@.known(), old(lender)),
            forall|o: int| !has_cookie(a@.known().all, o, id),
        ensures
            final(self).serves(a@, core, t@, no_pins(), None),
            final(self).window == old(self).window,
            final(lender).wf(),
            agrees(final(self).known(), final(lender)),
            final(lender).rest() == old(lender).rest(),
            final(self).known() == a@.known() || exists|o: int, m: Registered| #[trigger] added(a@.known(), final(self).known(), o, m) && m.cookie == id,
            still_lends(old(lender), final(lender), 1),
            may_do(old(lender), id) ==> forall|o: int| #[trigger] has_cookie(final(self).known().all, o, id) ==> final(self).known().all[o]->0.pages
                == old(lender).lends(id)->0,
            will_do(a@.known(), old(lender), id) ==> exists|o: int| #[trigger] has_cookie(final(self).known().all, o, id) && final(self).known().all[o]->0.pages
                == old(lender).lends(id)->0,
    {
        let ghost good = will_do(a@.known(), lender, id);
        let ghost told = may_do(lender, id);
        let ghost b = self.known();
        let ghost before = *lender;
        let ghost base = a@.threads();
        proof {
            self.registry.registry_is_sound();
            if lender.held(id) is Some {
                let o = choose|o: int| has_cookie(b.all, o, id);
                assert(has_cookie(b.all, o, id));
            }
            assert forall|o: u64| #[trigger] lender.held(o) is Some implies lender.held(o)->0.is_read() by {
                if lender.held(o) is Some {
                    let e = choose|e: int| has_cookie(b.all, e, o);
                    assert(is_lent(b.all[e]->0, lender.held(o)));
                }
            }
        }
        let offer = match lender.retrieve(id) {
            Some(offer) => offer,
            None => {
                proof {
                    self.still_agree(b, before, *lender, id);
                }
                return;
            },
        };
        let ghost h = lender.held(id)->0;
        assert(told ==> h.pages == before.lends(id)->0);
        if id == 0 || !offer.write || offer.secure || offer.pages > MOST_PAGES as u64 {
            drain(lender, id, offer.pages, &mut self.copy);
            proof {
                self.still_agree(b, before, *lender, id);
            }
            return;
        }
        let ghost s = self.threads();
        let out = self.event(Event::Create { core, kind: Kind::Memory, parent: None });
        proof {
            memory_is_created(base, s, b.all, core, t@, no_pins(), out, self.threads());
        }
        let (obj, handle) = match out {
            Out::Created { obj, handle } => (obj, handle),
            _ => {
                drain(lender, id, offer.pages, &mut self.copy);
                proof {
                    self.still_agree(b, before, *lender, id);
                }
                return;
            },
        };
        let size = offer.pages * PAGE;
        assert(page_count(0, size) == offer.pages);
        if !self.registry.reserve(obj, handle, id, 0, size) {
            self.drop_new(a, core, t, Ghost(no_pins()), obj);
            drain(lender, id, offer.pages, &mut self.copy);
            proof {
                self.still_agree(b, before, *lender, id);
            }
            return;
        }
        let ghost held = no_pins().update(obj as int, true);
        let ghost empty = Registered { cookie: id, handle, offset: 0, size, pages: Seq::empty() };
        proof {
            new_entry_is_kept(base, self.threads(), b.all, core, t@, held, obj as int, empty);
            entry_keeps_normal(b.all, obj as int, empty, self.map@);
            assert(added(b, self.known(), obj as int, empty));
        }
        let mut left = offer.pages;
        while left > 0
            invariant
                obj < MEMORIES,
                self.serves(a@, core, t@, held, Some(obj as int)),
                held == no_pins().update(obj as int, true),
                self.window == old(self).window,
                b == a@.known(),
                agrees(b, &before),
                before.held(id) is None,
                lender.wf(),
                good ==> lender.is_sure() && forall|i: int| 0 <= i < h.pages.len() ==> b.ram.normal(#[trigger] h.pages[i]),
                good == will_do(b, old(lender), id),
                told == may_do(old(lender), id) && (told ==> h.pages == old(lender).lends(id)->0),
                still_lends(old(lender), lender, 1),
                others_are_held(&before, lender, id),
                lender.rest() == old(lender).rest(),
                h.pages.len() <= MOST_PAGES,
                page_count(0, size) == h.pages.len(),
                lender.held(id) matches Some(g) && g == (Held { given: g.given, ..h }) && g.given + left == h.pages.len(),
                self.registry@[obj as int] matches Some(m) && added(b, self.known(), obj as int, m) && m == (Registered { pages: m.pages, ..empty }) && m.pages
                    == h.pages.take(h.pages.len() - left),
                empty == (Registered { cookie: id, handle, offset: 0, size, pages: Seq::empty() }),
            decreases left,
        {
            let ghost given = lender.held(id)->0.given;
            let ghost m = self.registry@[obj as int]->0;
            let ghost here = *self;
            let n = match lender.more(id, &mut self.copy) {
                Some(n) => n,
                None => {
                    assert(self.serves(a@, core, t@, held, Some(obj as int)));
                    self.give_up(a, core, t, Ghost(no_pins()), obj, Ghost(b));
                    proof {
                        self.still_agree(b, before, *lender, id);
                    }
                    return;
                },
            };
            assert(self.serves(a@, core, t@, held, Some(obj as int)));
            assert(self.known() == here.known());
            let k = count(&self.copy, n, left);
            let ghost copy = self.copy@;
            let fits = self.take_ranges(a, core, t, obj, n, Ghost(b));
            left -= k;
            if !fits {
                proof {
                    if good {
                        let i = choose|i: int| 0 <= i < ranged(copy, n as int).len() && !b.ram.normal(#[trigger] ranged(copy, n as int)[i]);
                        assert(ranged(copy, n as int)[i] == h.pages[given + i]);
                    }
                }
                self.give_up(a, core, t, Ghost(no_pins()), obj, Ghost(b));
                drain(lender, id, left, &mut self.copy);
                proof {
                    self.still_agree(b, before, *lender, id);
                }
                return;
            }
            assert(h.pages.take(given as int) + h.pages.subrange(given as int, given + k) =~= h.pages.take(given + k));
        }
        let ghost s = self.threads();
        let _out1 = self.event(Event::Publish { core, obj });
        let ghost y = self.threads();
        let _out2 = self.event(Event::Unpin { core, obj });
        proof {
            let m = self.registry@[obj as int]->0;
            assert(m.pages =~= h.pages);
            new_memory_is_live(base, s, self.registry@, core, t@, held, obj, _out1, y, _out2, self.threads());
            assert(held.update(obj as int, false) =~= no_pins());
            let k = self.known();
            assert(is_lent(m, lender.held(id)));
            assert forall|o: int| 0 <= o < k.all.len() implies (#[trigger] k.all[o] matches Some(r) ==> is_lent(r, lender.held(r.cookie))) by {
                if o != obj {
                    assert(k.all[o] == b.all[o]);
                    assert(b.all[o] matches Some(r) ==> has_cookie(b.all, o, r.cookie));
                }
            }
            assert forall|i: u64| #[trigger] lender.held(i) is Some implies exists|o: int| has_cookie(k.all, o, i) by {
                if i == id {
                    assert(has_cookie(k.all, obj as int, i));
                } else {
                    assert(before.held(i) is Some);
                    let o = choose|o: int| has_cookie(b.all, o, i);
                    assert(has_cookie(k.all, o, i));
                }
            }
        }
    }

    /// Nothing came of it.
    proof fn still_agree<M: Manager>(&self, b: Known, before: M, now: M, id: u64)
        requires
            agrees(b, &before),
            before.held(id) is None,
            now.held(id) is None,
            others_are_held(&before, &now, id),
        ensures
            agrees(b, &now),
    {
        assert forall|o: int| 0 <= o < b.all.len() implies (#[trigger] b.all[o] matches Some(r) ==> is_lent(r, now.held(r.cookie))) by {}
        assert forall|i: u64| #[trigger] now.held(i) is Some implies exists|o: int| has_cookie(b.all, o, i) by {
            assert(before.held(i) is Some);
        }
    }

    /// Before a message that names `id`. False if there is no thread for it, and then nothing has changed. If the share does not
    /// exist or is of no use, that shows later: the endpoint does not know its name.
    pub fn adopt<M: Manager>(&mut self, core: usize, id: u64, lender: &mut M) -> (r: bool)
        requires
            old(self).whole(),
            old(self).known().started,
            between_steps(old(self).kernel()),
            old(lender).wf(),
            agrees(old(self).known(), old(lender)),
        ensures
            final(self).whole(),
            between_steps(final(self).kernel()),
            final(self).window_spec() == old(self).window_spec(),
            final(self).tables() == old(self).tables(),
            final(lender).wf(),
            agrees(final(self).known(), final(lender)),
            final(lender).rest() == old(lender).rest(),
            adopts(old(self).kernel(), final(self).kernel(), id),
            r == (core < CORES && old(self).threads().cores[core as int] is None && has_free_thread(old(self).kernel())),
            !r ==> final(self).kernel() == old(self).kernel(),
            still_lends(old(lender), final(lender), 1),
            may_do(old(lender), id) && old(lender).held(id) is None ==> forall|o: int| #[trigger] has_cookie(final(self).known().all, o, id)
                ==> final(self).known().all[o]->0.pages == old(lender).lends(id)->0,
            r && will_do(old(self).known(), old(lender), id) && old(lender).held(id) is None ==> exists|o: int|
                #[trigger] has_cookie(final(self).known().all, o, id) && final(self).known().all[o]->0.pages == old(lender).lends(id)->0,
    {
        let ghost a = *self;
        let ghost k = self.kernel();
        proof {
            entries_are_settled(k);
        }
        let out = self.event(Event::Enter { core });
        proof {
            call_begins(a.threads(), k.known.all, core, out, self.threads());
        }
        let thread = match out {
            Out::Started { thread } => thread,
            _ => {
                proof {
                    self.is_as_before(a);
                }
                return false;
            },
        };
        self.running[core] = thread;
        if self.registry.find(id).is_none() {
            self.take_over(Ghost(a), core, Ghost(thread), id, lender);
        }
        proof {
            assert(no_pins() =~= only(None));
            assert forall|o: int| 0 <= o < MEMORIES && #[trigger] is_pinned(a.threads(), o) implies self.registry@[o] == a.registry@[o] by {
                pinned_is_registered(k, o);
            }
        }
        self.finish(Ghost(a), core, Ghost(thread), None);
        proof {
            assert(k.threads.threads[thread as int].run is Free);
            self.registry.registry_is_sound();
        }
        true
    }

    /// After a call has ended: all that no call uses goes back to the manager.
    pub fn sweep<M: Manager>(&mut self, core: usize, lender: &mut M)
        requires
            old(self).whole(),
            old(self).known().started,
            between_steps(old(self).kernel()),
            old(lender).wf(),
            agrees(old(self).known(), old(lender)),
        ensures
            final(self).whole(),
            between_steps(final(self).kernel()),
            final(self).window_spec() == old(self).window_spec(),
            final(self).tables() == old(self).tables(),
            final(lender).wf(),
            agrees(final(self).known(), final(lender)),
            final(lender).rest() == old(lender).rest(),
            sweeps(old(self).kernel(), final(self).kernel()),
            core < CORES && old(self).threads().cores[core as int] is None && has_free_thread(old(self).kernel()) ==> none_is_idle(final(self).kernel()),
    {
        let ghost a = *self;
        let ghost k = self.kernel();
        proof {
            entries_are_settled(k);
        }
        let out = self.event(Event::Enter { core });
        proof {
            call_begins(a.threads(), k.known.all, core, out, self.threads());
        }
        let thread = match out {
            Out::Started { thread } => thread,
            _ => {
                proof {
                    self.is_as_before(a);
                }
                return;
            },
        };
        self.running[core] = thread;
        let mut o: usize = 0;
        while o < MEMORIES
            invariant
                o <= MEMORIES,
                self.serves(a, core, thread, no_pins(), None),
                self.window == a.window,
                self.registry@.len() == MEMORIES,
                a.registry@.len() == MEMORIES,
                lender.wf(),
                agrees(self.known(), lender),
                lender.rest() == old(lender).rest(),
                forall|p: int| 0 <= p < MEMORIES ==> #[trigger] self.registry@[p] is None || self.registry@[p] == a.registry@[p],
                forall|p: int| 0 <= p < MEMORIES && #[trigger] is_pinned(a.threads(), p) ==> self.registry@[p] == a.registry@[p],
                forall|p: int| 0 <= p < o && #[trigger] self.registry@[p] is Some ==> is_pinned(a.threads(), p),
            decreases MEMORIES - o,
        {
            if let Some((id, handle)) = self.registry.names(o) {
                let ghost b = self.known();
                if self.end(Ghost(a), core, Ghost(thread), Ghost(no_pins()), o, handle) {
                    let ghost before = *lender;
                    lender.relinquish(id);
                    proof {
                        let z = self.known();
                        self.registry.registry_is_sound();
                        assert forall|p: int| 0 <= p < z.all.len() implies (#[trigger] z.all[p] matches Some(r) ==> is_lent(r, lender.held(r.cookie))) by {
                            if z.all[p] is Some {
                                assert(b.all[p] is Some && b.all[o as int] is Some);
                                cookie_names_one(b.all, o as int, id);
                                if z.all[p]->0.cookie == id {
                                    cookie_names_one(b.all, p, id);
                                }
                            }
                        }
                        assert forall|i: u64| #[trigger] lender.held(i) is Some implies exists|p: int| has_cookie(z.all, p, i) by {
                            assert(before.held(i) is Some);
                            let p = choose|p: int| has_cookie(b.all, p, i);
                            assert(has_cookie(z.all, p, i));
                        }
                    }
                }
            }
            o += 1;
        }
        assert(no_pins() =~= only(None));
        self.finish(Ghost(a), core, Ghost(thread), None);
        proof {
            let z = self.kernel();
            assert forall|p: int| 0 <= p < z.known.all.len() && #[trigger] z.known.all[p] is Some implies is_pinned(z.threads, p) by {
                assert(is_pinned(a.threads(), p));
                let u = choose|u: int| 0 <= u < THREADS && #[trigger] a.threads().threads[u].pins[p];
                assert(z.threads.threads[u].pins[p]);
            }
        }
    }
}

} // verus!
