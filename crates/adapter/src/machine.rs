//! The kernel's data, how words get to and from memory of Linux, and what Linux may do with registrations.
//!
//! All that is moved goes through `fetch` and `put`. Each opens the window, and leaves it closed. What a message as a
//! whole does is `outcome::does`, and `serve` has the steps from Linux and back.
use crate::config::*;
#[cfg(verus_only)]
use crate::message::Request;
use crate::message::*;
#[cfg(verus_only)]
use crate::outcome::*;
use crate::outcome::{Known, Moved};
use crate::ram::{RamMap, Range};
use crate::registry::*;
#[cfg(verus_only)]
use crate::step::*;
use crate::step::{Pending, TEE_ERROR_BUSY};
#[cfg(verus_only)]
use crate::turn::*;
#[cfg(verus_only)]
use crate::window::Shown;
use crate::window::Window;
#[cfg(verus_only)]
use verusty_calls::calls::{kind_at, Param, Request as Asking};
use verusty_calls::calls::{BuiltIn, Threads, INSTANCE, OBJECTS, PARAMS};
#[cfg(verus_only)]
use verusty_calls::rules::{fits, start_fits, transport_keeps_fits};
use verusty_calls::tas::Tas;
#[cfg(verus_only)]
use verusty_core::invariant::inv;
#[cfg(verus_only)]
use verusty_core::model::{step, State};
use verusty_core::model::{Event, Kind, Out, Refusal};
use verusty_core::thread::Table;
use verusty_space::hardware::Hardware;
use verusty_space::spaces::TABLES;
#[cfg(verus_only)]
use verusty_space::spaces::{free_pages_are_clear, Spaces};
use vstd::prelude::*;

verus! {

/// What the hardware has to do for us. Not verified. It has nothing to decide.
pub trait Glue {
    /// All that was done so far. Only a name for proofs: the image does not define it.
    spec fn past(&self) -> Past;

    /// Makes the hardware see the page tables as they are now, on all cores, and forget what it knew of the
    /// window. Runs before every other action and before the end of a call. It gets the window since the hardware
    /// reads the tables: the compiler has to finish all writes to them first.
    fn sync(&mut self, window: &Window)
        requires
            window.wf(),
        ensures
            final(self).past() == old(self).past().then_sync(Seen { shown: window.shown(), changes: window.changes() }),
    ;

    /// Copies from the window to the start of `into`, each word once. It may return anything.
    fn read(&mut self, window: &Window, offset: usize, words: usize, into: &mut [u64; PAGE_WORDS])
        requires
            window.wf(),
            window.shown() is Some,
            in_page(offset, words),
        ensures
            final(self).past() == old(self).past().then(
                Moved::Read { page: window.shown()->Some_0.page, offset: offset as int, words: final(into)@.take(words as int) },
            ),
    ;

    /// Copies from the start of `from` to the window.
    fn write(&mut self, window: &Window, offset: usize, words: usize, from: &[u64; PAGE_WORDS])
        requires
            window.wf(),
            window.shown() matches Some(s) && s.write,
            in_page(offset, words),
        ensures
            final(self).past() == old(self).past().then(
                Moved::Write { page: window.shown()->Some_0.page, offset: offset as int, words: from@.take(words as int) },
            ),
    ;
}

/// `offset` is in bytes, from the start of the page.
pub open spec fn in_page(offset: usize, words: usize) -> bool {
    offset % 8 == 0 && offset + 8 * words <= PAGE
}

/// What was moved between `a` and `b`.
pub open spec fn since(a: Past, b: Past) -> Seq<Moved> {
    b.moved.skip(a.moved.len() as int)
}

/// All that was moved after `a` went through a page that the last `sync` before it had seen in the window, and the next
/// `sync` came with the window closed. So no core can still reach a page before, or miss the new one, and the
/// last page is gone as well when the call is over.
pub open spec fn synced(a: Past, b: Past) -> bool {
    &&& a.moved.len() <= b.moved.len()
    &&& b.when.len() == b.moved.len()
    &&& forall|i: int| a.moved.len() <= i < b.moved.len() ==> {
        &&& a.syncs.len() < #[trigger] b.when[i] < b.syncs.len()
        &&& seen(b, i)
        &&& b.syncs[b.when[i] as int].shown is None
    }
}

/// How many changes of the window's entry were seen by the first `n` syncs. `first` was the number at `a`, before all
/// syncs that count here.
pub open spec fn changes_seen(a: Past, b: Past, first: nat, n: int) -> nat {
    if n <= a.syncs.len() { first } else { b.syncs[n - 1].changes }
}

/// Also what nothing was moved through: a `sync` follows each change of the window's entry before the next change, and
/// before the call ends. The last one has seen the window closed. The hardware may use an entry as soon as it is
/// written, so without this a core could remember a page that was shown only for a moment. `first` and `last` are
/// `Window::changes` before and after.
pub open spec fn in_step(a: Past, b: Past, first: nat, last: nat) -> bool {
    &&& each_change_is_seen(a, b, first)
    &&& changes_seen(a, b, first, b.syncs.len() as int) == last
    &&& b.syncs.len() > a.syncs.len() ==> b.syncs.last().shown is None
}

/// From one `sync` to the next there is at most one change.
pub open spec fn each_change_is_seen(a: Past, b: Past, first: nat) -> bool {
    &&& a.syncs.len() <= b.syncs.len()
    &&& forall|i: int| a.syncs.len() <= i < b.syncs.len() ==> {
        let before = changes_seen(a, b, first, i);
        before <= (#[trigger] b.syncs[i]).changes <= before + 1
    }
}

/// The last `sync` before move `i` came with this page in the window, for writing if it was written.
pub open spec fn seen(p: Past, i: int) -> bool {
    p.syncs[p.when[i] - 1].shown matches Some(s) && s.page == p.moved[i].page() && (p.moved[i] is Write ==> s.write)
}

/// Between `a` and `b` exactly `m` was moved, in good order, and the window is closed again. `first` and `last` are
/// `Window::changes` before and after.
pub open spec fn moves(a: Past, b: Past, first: nat, last: nat, m: Seq<Moved>) -> bool {
    &&& goes_on_from(a, b)
    &&& a.when.len() == a.moved.len() && b.when.len() == b.moved.len()
    &&& b.moved == a.moved + m
    &&& synced(a, b)
    &&& in_step(a, b, first, last)
}

/// What was done stays done.
pub open spec fn goes_on_from(a: Past, b: Past) -> bool {
    a.moved.is_prefix_of(b.moved) && a.when.is_prefix_of(b.when) && a.syncs.is_prefix_of(b.syncs)
}

pub proof fn nothing_moves(a: Past, first: nat)
    requires
        a.when.len() == a.moved.len(),
    ensures
        moves(a, a, first, first, Seq::empty()),
{
    assert(a.moved + Seq::<Moved>::empty() =~= a.moved);
}

/// One after the other.
pub proof fn moves_add_up(a: Past, b: Past, c: Past, first: nat, middle: nat, last: nat, m: Seq<Moved>, n: Seq<Moved>)
    requires
        moves(a, b, first, middle, m),
        moves(b, c, middle, last, n),
    ensures
        moves(a, c, first, last, m + n),
{
    hide(synced);
    hide(in_step);
    synced_adds_up(a, b, c);
    in_step_adds_up(a, b, c, first, middle, last);
    assert(c.moved =~= a.moved + (m + n));
}

proof fn synced_adds_up(a: Past, b: Past, c: Past)
    requires
        goes_on_from(a, b),
        goes_on_from(b, c),
        synced(a, b),
        synced(b, c),
    ensures
        synced(a, c),
{
    assert forall|i: int| a.moved.len() <= i < c.moved.len() implies {
        &&& a.syncs.len() < #[trigger] c.when[i] < c.syncs.len()
        &&& seen(c, i)
        &&& c.syncs[c.when[i] as int].shown is None
    } by {
        if i < b.moved.len() {
            let w = b.when[i] as int;
            assert(c.when[i] == w && seen(b, i));
            assert(c.moved[i] == b.moved[i]);
            assert(c.syncs[w - 1] == b.syncs[w - 1] && c.syncs[w] == b.syncs[w]);
        }
    }
}

proof fn in_step_adds_up(a: Past, b: Past, c: Past, first: nat, middle: nat, last: nat)
    requires
        goes_on_from(a, b),
        goes_on_from(b, c),
        in_step(a, b, first, middle),
        in_step(b, c, middle, last),
    ensures
        in_step(a, c, first, last),
{
    let n = b.syncs.len() as int;
    assert forall|i: int| 0 <= i <= c.syncs.len() implies #[trigger] changes_seen(a, c, first, i) == if i < n {
        changes_seen(a, b, first, i)
    } else {
        changes_seen(b, c, middle, i)
    } by {
        if a.syncs.len() < i <= n {
            assert(c.syncs[i - 1] == b.syncs[i - 1]);
        }
    }
    assert forall|i: int| a.syncs.len() <= i < c.syncs.len() implies {
        let before = changes_seen(a, c, first, i);
        before <= (#[trigger] c.syncs[i]).changes <= before + 1
    } by {
        if i < n {
            assert(c.syncs[i] == b.syncs[i]);
        }
    }
    if c.syncs.len() == n && n > a.syncs.len() {
        assert(c.syncs[n - 1] == b.syncs[n - 1]);
    }
}

/// Open the window, `sync`, move, close it, `sync`.
proof fn one_move(a: Past, first: nat, shown: Shown, m: Moved)
    requires
        a.when.len() == a.moved.len(),
        shown.page == m.page(),
        m is Write ==> shown.write,
    ensures
        moves(
            a,
            a.then_sync(Seen { shown: Some(shown), changes: first + 1 }).then(m).then_sync(Seen { shown: None, changes: first + 2 }),
            first,
            first + 2,
            seq![m],
        ),
{
    let n = a.syncs.len() as int;
    let b = a.then_sync(Seen { shown: Some(shown), changes: first + 1 }).then(m).then_sync(Seen { shown: None, changes: first + 2 });
    assert(b.moved =~= a.moved + seq![m]);
    assert(b.syncs[n].shown == Some(shown) && b.syncs[n + 1].shown is None);
    assert(b.when[a.moved.len() as int] == n + 1);
    assert forall|i: int| n <= i < b.syncs.len() implies {
        let before = changes_seen(a, b, first, i);
        before <= (#[trigger] b.syncs[i]).changes <= before + 1
    } by {
        assert(i == n || i == n + 1);
    }
}

/// What is kept of a call while it is away: `step::Pending`, and the registrations behind the parameters.
#[derive(Clone, Copy)]
pub struct Waiting {
    pub place: Place,
    pub own: Option<usize>,
    pub objs: [Option<usize>; PARAMS],
    /// Our only copy of the message.
    pub copied: [u64; COPY_WORDS],
}

pub open spec fn index(o: Option<usize>) -> Option<int> {
    match o {
        Some(o) => Some(o as int),
        None => None,
    }
}

impl View for Waiting {
    type V = Pending;

    open spec fn view(&self) -> Pending {
        Pending { place: self.place, own: index(self.own), copied: self.copied@.take(copy_words(self.place.room as int)) }
    }
}

/// `objs` are the registrations that the parameters name.
pub open spec fn objs_of(q: Asking, objs: Seq<Option<usize>>) -> bool {
    forall|i: int| 0 <= i < PARAMS ==> #[trigger] objs[i] == match q.param(i) {
        Param::Memory { obj, .. } => Some(obj),
        _ => None,
    }
}

/// All that the kernel knows. One of it, in static memory, behind the lock.
pub struct Adapter {
    pub(crate) window: Window,
    /// Our private copy of a message or of one page of a page list, and what is written.
    pub(crate) copy: [u64; PAGE_WORDS],
    pub(crate) map: RamMap,
    pub(crate) registry: Registry,
    /// None before the start.
    pub(crate) table: Option<Threads>,
    pub(crate) tas: Tas,
    /// For each thread that has a call to a TA.
    pub(crate) waiting: [Option<Waiting>; THREADS],
    /// The thread of each core, if it has one. The table knows it too, but does not say it.
    pub(crate) running: [usize; CORES],
    /// There is one start, also if it fails.
    pub(crate) tried: bool,
    pub(crate) ffa: bool,
}

impl Adapter {
    pub open(crate) spec fn known(&self) -> Known {
        Known { started: self.table is Some, ffa: self.ffa, ram: self.map@, all: self.registry@, pieces: self.registry.pieces() }
    }

    pub open(crate) spec fn threads(&self) -> State {
        self.table->0@
    }

    pub open(crate) spec fn kernel(&self) -> Kernel {
        Kernel {
            known: self.known(),
            threads: self.threads(),
            calls: self.tas@,
            pending: Seq::new(
                THREADS as nat,
                |u: int|
                    match self.waiting@[u] {
                        Some(w) => Some(w@),
                        None => None,
                    },
            ),
        }
    }

    pub open(crate) spec fn tables(&self) -> Spaces {
        self.tas.spaces_view()
    }

    pub open(crate) spec fn window_spec(&self) -> Window {
        self.window
    }

    /// Each part is sound in itself, and the window is closed. True also in the middle of a step, but for the moment in
    /// which something is moved.
    pub open(crate) spec fn parts(&self) -> bool {
        &&& self.window.wf() && self.window.shown() is None
        &&& self.map.wf()
        &&& self.registry.wf()
        &&& self.tas.wf()
        &&& self.tried || !self.tas@.world.ready
        &&& self.table matches Some(t) ==> t.wf() && self.window.linked() && self.tried
        &&& self.table is None ==> forall|o: int| 0 <= o < MEMORIES ==> #[trigger] self.registry@[o] is None
    }

    /// `running` is right.
    pub open(crate) spec fn cores_agree(&self) -> bool {
        forall|c: int| 0 <= c < CORES ==> (#[trigger] self.threads().cores[c] matches Some(t) ==> self.running@[c] == t)
    }

    /// The registrations that thread `u` keeps are those of its request.
    pub open(crate) spec fn objs_fit(&self, u: int) -> bool {
        self.waiting@[u] matches Some(w) ==> {
            &&& w.own matches Some(o) ==> o < MEMORIES
            &&& self.tas@.work[u] matches Some(k) ==> objs_of(k.request, w.objs@)
        }
    }

    /// Of the parts among each other.
    pub open(crate) spec fn whole(&self) -> bool {
        &&& self.parts()
        &&& self.table is Some ==> self.cores_agree() && forall|u: int| 0 <= u < THREADS ==> #[trigger] self.objs_fit(u)
    }

    /// Between two steps, for the caller.
    pub open spec fn ready<H: Hardware>(&self, hw: &H) -> bool {
        &&& self.whole()
        &&& self.kernel().known.started ==> between_steps(self.kernel()) && free_pages_are_clear(self.kernel().calls.world, hw.log())
    }

    /// What `whole` means for others: no address of the window leads anywhere, and the pieces of the pool are apart.
    /// `between_steps` says the rest.
    pub proof fn between_calls(&self)
        requires
            self.whole(),
        ensures
            forall|va: u64| #[trigger] self.window_spec().reach(va) is Nothing,
            // For `used_cookie_has_room`.
            pieces_are_apart(self.kernel().known.pieces),
            self.kernel().known.pieces.len() == self.kernel().known.all.len(),
            forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] self.kernel().known.all[o] matches Some(m) ==> self.kernel().known.pieces[o] matches Some(p)
                && p.len == page_count(m.offset, m.size) && 0 <= p.first && p.first + p.len <= end_for(p.len)),
            longs(self.kernel().known.pieces) <= MEMORIES - KEPT,
    {
        self.registry.registry_is_sound();
        self.registry.pieces_are_sound();
        assert forall|va: u64| #[trigger] self.window_spec().reach(va) is Nothing by {
            self.window.window_reaches_only_what_is_shown(va);
        }
    }

    /// For static memory. Knows no normal memory, and refuses every call.
    pub const fn empty() -> (r: Self)
        ensures
            r.whole(),
            !r.kernel().known.started,
    {
        Adapter {
            window: Window::empty(),
            copy: [0; PAGE_WORDS],
            map: RamMap::new(Range { start: 0, end: 0 }),
            registry: Registry::empty(),
            table: None,
            tas: Tas::empty(),
            waiting: [None; THREADS],
            running: [0; CORES],
            tried: false,
            ffa: false,
        }
    }

    pub fn window(&self) -> (r: &Window)
        ensures
            *r == self.window_spec(),
    {
        &self.window
    }

    /// The tables of all spaces. The image takes their address, which `start_all` wants.
    pub fn spaces_at(&self) -> &[[u64; PAGE_WORDS]; TABLES] {
        self.tas.spaces().tables()
    }

    /// The kinds of the objects of the core.
    fn kinds() -> (r: [Kind; OBJECTS])
        ensures
            forall|o: int| 0 <= o < OBJECTS ==> #[trigger] r@[o] == kind_at(o),
    {
        let mut r = [Kind::Memory; OBJECTS];
        let mut o = MEMORIES;
        while o < OBJECTS
            invariant
                MEMORIES <= o <= OBJECTS,
                forall|p: int| 0 <= p < o ==> #[trigger] r@[p] == kind_at(p),
            decreases OBJECTS - o,
        {
            r[o] = if o < INSTANCE { Kind::Session } else { Kind::Instance };
            o += 1;
        }
        r
    }

    /// Once, at boot, when this structure has its final place. `leaf_at` is the physical address of `window().leaf()`,
    /// the others are as in `Tas::start`. False if one of them makes no sense, or if this is not the first time.
    pub fn start_all<H: Hardware>(
        &mut self,
        ffa: bool,
        map: RamMap,
        leaf_at: u64,
        built_in: BuiltIn,
        tables: u64,
        pool: u64,
        kernel: u64,
        image: (u64, u64),
        hw: &mut H,
    ) -> (r: bool)
        requires
            old(self).ready(old(hw)),
            !old(self).kernel().known.started,
            map.wf(),
        ensures
            final(self).ready(final(hw)),
            r == final(self).kernel().known.started,
            r ==> final(self).kernel().calls.built_in == built_in,
            r ==> final(self).kernel().known.ram == map@,
            r ==> final(self).kernel().known.ffa == ffa,
            r ==> ({
                let w = final(self).kernel().calls.world;
                w.pool == pool && w.tables == tables && w.image == image
            }),
            r ==> forall|o: int| 0 <= o < MEMORIES ==> #[trigger] final(self).kernel().known.all[o] is None,
            r ==> forall|u: int| 0 <= u < THREADS ==> #[trigger] final(self).kernel().calls.work[u] is None,
    {
        if self.tried || !self.window.link(leaf_at) {
            return false;
        }
        self.tried = true;
        self.ffa = ffa;
        self.map = map;
        if !self.tas.start(built_in, tables, pool, kernel, image, hw) {
            return false;
        }
        let table = Table::new(Self::kinds());
        self.waiting = [None; THREADS];
        self.table = Some(table);
        proof {
            table.wf_gives_inv();
            self.registry.registry_is_sound();
            start_fits(self.threads(), self.tas@);
            let a = self.kernel();
            assert forall|u: int| 0 <= u < THREADS implies #[trigger] call_fits(a, u) by {}
        }
        true
    }

    /// One copy of `words` words from memory of Linux to the start of `copy`. False, and nothing done, if `page` is no
    /// normal memory.
    pub(crate) fn fetch<G: Glue>(&mut self, page: u64, offset: usize, words: usize, glue: &mut G) -> (r: bool)
        requires
            old(self).parts(),
            old(self).table is Some,
            in_page(offset, words),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).parts(),
            *final(self) == (Adapter { window: final(self).window, copy: final(self).copy, ..*old(self) }),
            r == old(self).map@.normal(page),
            moves(
                old(glue).past(),
                final(glue).past(),
                old(self).window.changes(),
                final(self).window.changes(),
                if r { seq![Moved::Read { page, offset: offset as int, words: final(self).copy@.take(words as int) }] } else { Seq::empty() },
            ),
    {
        proof {
            nothing_moves(glue.past(), self.window.changes());
        }
        if !self.window.open(page, false, &self.map) {
            return false;
        }
        glue.sync(&self.window);
        glue.read(&self.window, offset, words, &mut self.copy);
        self.window.close();
        glue.sync(&self.window);
        proof {
            let m = Moved::Read { page, offset: offset as int, words: self.copy@.take(words as int) };
            one_move(old(glue).past(), old(self).window.changes(), Shown { page, write: false }, m);
        }
        true
    }

    /// The first `words` words of `copy` go to memory of Linux.
    pub(crate) fn put<G: Glue>(&mut self, page: u64, offset: usize, words: usize, glue: &mut G)
        requires
            old(self).parts(),
            old(self).table is Some,
            old(self).map@.normal(page),
            in_page(offset, words),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).parts(),
            *final(self) == (Adapter { window: final(self).window, ..*old(self) }),
            moves(
                old(glue).past(),
                final(glue).past(),
                old(self).window.changes(),
                final(self).window.changes(),
                seq![Moved::Write { page, offset: offset as int, words: old(self).copy@.take(words as int) }],
            ),
    {
        let _open = self.window.open(page, true, &self.map);
        assert(_open);
        glue.sync(&self.window);
        glue.write(&self.window, offset, words, &self.copy);
        self.window.close();
        glue.sync(&self.window);
        proof {
            let m = Moved::Write { page, offset: offset as int, words: self.copy@.take(words as int) };
            one_move(old(glue).past(), old(self).window.changes(), Shown { page, write: true }, m);
        }
    }

    /// One event of the core.
    pub(crate) fn event(&mut self, e: Event) -> (out: Out)
        requires
            old(self).table matches Some(t) && t.wf(),
        ensures
            *final(self) == (Adapter { table: final(self).table, ..*old(self) }),
            final(self).table matches Some(t) && t.wf(),
            step(old(self).threads(), e, out, final(self).threads()),
            inv(old(self).threads()),
            inv(final(self).threads()),
            old(self).threads().threads.len() == THREADS,
            old(self).threads().cores.len() == CORES,
            old(self).threads().objs.len() == OBJECTS,
    {
        proof {
            self.table->Some_0.wf_gives_inv();
        }
        match &mut self.table {
            Some(t) => {
                let out = t.step(e);
                proof {
                    t.wf_gives_inv();
                }
                out
            },
            None => Out::Refused(Refusal::BadCore),
        }
    }

    /// Since `a`, thread `t` works for Linux on core `core`, without a TA. It holds the memory `pins`. All that `a` had is
    /// there, but for registrations that nobody else uses.
    pub(crate) open spec fn serves(&self, a: Adapter, core: usize, t: usize, pins: Seq<bool>, making: Option<int>) -> bool {
        &&& self.parts()
        &&& self.table is Some
        &&& a.whole() && a.table is Some && between_steps(a.kernel())
        &&& busy(a.threads(), self.threads(), self.registry@, core, t, pins, making)
        &&& pages_are_normal(self.registry@, self.map@)
        &&& self.ffa == a.ffa && self.map == a.map && self.tas == a.tas && self.waiting == a.waiting
        &&& self.running@ == a.running@.update(core as int, t)
    }

    /// The object of a registration goes, before anybody else could use it.
    pub(crate) fn drop_new(&mut self, a: Ghost<Adapter>, core: usize, t: Ghost<usize>, pins: Ghost<Seq<bool>>, obj: usize)
        requires
            obj < MEMORIES,
            old(self).serves(a@, core, t@, pins@.update(obj as int, true), Some(obj as int)),
            old(self).registry@[obj as int] is None,
            pins@.len() == OBJECTS,
            !pins@[obj as int],
        ensures
            *final(self) == (Adapter { table: final(self).table, ..*old(self) }),
            final(self).serves(a@, core, t@, pins@, None),
    {
        let ghost all = self.registry@;
        let ghost s = self.threads();
        let _out1 = self.event(Event::Unpin { core, obj });
        let ghost y = self.threads();
        let _out2 = self.event(Event::Release { core, obj });
        proof {
            let held = pins@.update(obj as int, true);
            new_memory_is_dropped(a@.threads(), s, all, core, t@, held, obj, _out1, y, _out2, self.threads());
            assert(all.update(obj as int, None) =~= all);
            assert(held.update(obj as int, false) =~= pins@);
        }
    }

    /// A registration is over: the core releases its object, and only then it is forgotten. False, and nothing has changed,
    /// if another call uses the memory.
    pub(crate) fn end(&mut self, a: Ghost<Adapter>, core: usize, t: Ghost<usize>, pins: Ghost<Seq<bool>>, obj: usize, handle: u32) -> (r: bool)
        requires
            old(self).serves(a@, core, t@, pins@, None),
            obj < MEMORIES,
            old(self).registry@[obj as int] matches Some(m) && m.handle == handle,
            !pins@[obj as int],
        ensures
            final(self).serves(a@, core, t@, pins@, None),
            final(self).window == old(self).window,
            r == !is_pinned(a@.threads(), obj as int),
            final(self).known() == if r { old(self).known().without(obj as int) } else { old(self).known() },
            !r ==> final(self).threads().objs == old(self).threads().objs,
    {
        let ghost all = self.registry@;
        let ghost base = a@.threads();
        let ghost held = pins@.update(obj as int, true);
        let ghost s = self.threads();
        // To look at an object, one has to hold it.
        let _out = self.event(Event::Pin { core, kind: Kind::Memory, handle });
        proof {
            memory_is_pinned(base, s, all, core, t@, pins@, obj as int, handle, _out, self.threads());
        }
        let ghost s = self.threads();
        let out = self.event(Event::Look { core, obj });
        proof {
            self.a_is_sound(a@);
            others_are_seen(base, s, all, core, t@, held, obj, out, self.threads());
        }
        let sole = match out {
            Out::Seen { sole, .. } => sole,
            _ => false,
        };
        let ghost s = self.threads();
        let _out = self.event(Event::Unpin { core, obj });
        proof {
            memory_is_unpinned(base, s, all, core, t@, held, obj, _out, self.threads());
            assert(held.update(obj as int, false) =~= pins@);
        }
        if !sole {
            return false;
        }
        let ghost s = self.threads();
        let _out1 = self.event(Event::Close { core, kind: Kind::Memory, handle });
        let ghost y = self.threads();
        let _out2 = self.event(Event::Release { core, obj });
        proof {
            memory_is_released(base, s, all, core, t@, pins@, obj, handle, _out1, y, _out2, self.threads());
        }
        self.registry.forget(obj);
        proof {
            forgotten_keeps_normal(all, obj as int, self.map@);
        }
        true
    }

    /// `a` is between two steps.
    pub(crate) proof fn a_is_sound(&self, a: Adapter)
        requires
            a.whole(),
            a.table is Some,
            between_steps(a.kernel()),
        ensures
            inv(a.threads()),
    {
    }

    pub(crate) fn unregister(&mut self, a: Ghost<Adapter>, core: usize, t: Ghost<usize>, own: Option<usize>, cookie: u64) -> (ret: u32)
        requires
            old(self).serves(a@, core, t@, only(index(own)), None),
            old(self).known() == a@.known(),
        ensures
            final(self).serves(a@, core, t@, only(index(own)), None),
            final(self).window == old(self).window,
            settles_or_busy(a@.kernel(), index(own), Request::Unregister { cookie }, Seq::empty(), final(self).known(), ret),
            is_busy(a@.kernel(), index(own), Request::Unregister { cookie }) ==> final(self).threads().objs == old(self).threads().objs,
    {
        let ghost k = a@.known();
        let (obj, handle) = match self.registry.find(cookie) {
            None => {
                assert(forall|o: int| !has_cookie(k.all, o, cookie));
                return TEE_ERROR_BAD_PARAMETERS;
            },
            Some(found) => found,
        };
        proof {
            cookie_names_one(k.all, obj as int, cookie);
        }
        // The answer has to go into this very memory.
        if own == Some(obj) {
            return TEE_ERROR_BAD_PARAMETERS;
        }
        if self.end(a, core, t, Ghost(only(index(own))), obj, handle) {
            TEE_SUCCESS
        } else {
            TEE_ERROR_BUSY
        }
    }

    /// If the cookie is in use, the old registration ends first: see `outcome::cleared`. Also returns what was read.
    #[verifier::rlimit(40)]
    pub(crate) fn register<G: Glue>(
        &mut self,
        a: Ghost<Adapter>,
        core: usize,
        t: Ghost<usize>,
        own: Option<usize>,
        cookie: u64,
        list: u64,
        offset: u64,
        size: u64,
        glue: &mut G,
    ) -> (r: (u32, Ghost<Seq<Moved>>))
        requires
            old(self).serves(a@, core, t@, only(index(own)), None),
            old(self).known() == a@.known(),
            cookie != 0,
            good_range(offset, size),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).serves(a@, core, t@, only(index(own)), None),
            moves(old(glue).past(), final(glue).past(), old(self).window.changes(), final(self).window.changes(), r.1@),
            settles_or_busy(a@.kernel(), index(own), Request::Register { cookie, list, offset, size }, r.1@, final(self).known(), r.0),
            is_busy(
                a@.kernel(),
                index(own),
                Request::Register { cookie, list, offset, size },
            ) ==> final(self).threads().objs == old(self).threads().objs,
    {
        let ghost k = a@.known();
        let ghost me = index(own);
        let ghost pins = only(me);
        let ghost base = a@.threads();
        proof {
            nothing_moves(glue.past(), self.window.changes());
        }
        match self.registry.find(cookie) {
            None => {
                assert(forall|o: int| !has_cookie(k.all, o, cookie));
            },
            Some((old, old_handle)) => {
                proof {
                    cookie_names_one(k.all, old as int, cookie);
                }
                // The answer has to go into this very memory.
                if own == Some(old) {
                    return (TEE_ERROR_BAD_PARAMETERS, Ghost(Seq::empty()));
                }
                if !self.end(a, core, t, Ghost(pins), old, old_handle) {
                    return (TEE_ERROR_BUSY, Ghost(Seq::empty()));
                }
            },
        }
        let ghost b = self.known();
        let ghost before = self.registry;
        proof {
            assert(b == cleared(k, me, cookie));
            assert forall|o: int| !has_cookie(b.all, o, cookie) by {
                if has_cookie(b.all, o, cookie) {
                    cookie_names_one(k.all, o, cookie);
                }
            }
        }
        let ghost s = self.threads();
        let out = self.event(Event::Create { core, kind: Kind::Memory, parent: None });
        proof {
            memory_is_created(base, s, before@, core, t@, pins, out, self.threads());
        }
        let (obj, handle) = match out {
            Out::Created { obj, handle } => (obj, handle),
            _ => return (TEE_ERROR_OUT_OF_MEMORY, Ghost(Seq::empty())),
        };
        let ghost held = pins.update(obj as int, true);
        if !self.registry.reserve(obj, handle, cookie, offset, size) {
            self.drop_new(a, core, t, Ghost(pins), obj);
            return (TEE_ERROR_OUT_OF_MEMORY, Ghost(Seq::empty()));
        }
        let ghost empty = Registered { cookie, handle, offset, size, pages: Seq::empty() };
        proof {
            new_entry_is_kept(base, self.threads(), before@, core, t@, held, obj as int, empty);
            entry_keeps_normal(before@, obj as int, empty, self.map@);
            assert(before@[obj as int] is None);
            assert(added(b, self.known(), obj as int, empty));
        }
        let ghost total = page_count(offset, size);
        let ghost mut lists: Seq<Moved> = Seq::empty();
        let mut next = list;
        loop
            invariant
                obj < MEMORIES,
                !pins[obj as int],
                pins == only(me),
                held == pins.update(obj as int, true),
                base == a@.threads(),
                k == a@.known(),
                k.sound(),
                b == cleared(k, me, cookie),
                me == index(own),
                b.all[obj as int] is None,
                !is_busy(a@.kernel(), me, Request::Register { cookie, list, offset, size }),
                me is None || named(k.all, cookie) != me,
                !b.full(),
                room_for(b.pieces, total),
                total == page_count(offset, size),
                self.serves(a@, core, t@, held, Some(obj as int)),
                moves(old(glue).past(), glue.past(), old(self).window.changes(), self.window.changes(), lists),
                self.registry@[obj as int] matches Some(r) && {
                    &&& added(b, self.known(), obj as int, r)
                    &&& r == Registered { cookie, handle, offset, size, pages: r.pages }
                    &&& !r.complete()
                    &&& r.pages.len() <= total
                    &&& listed(k.ram, total, list, lists) == (Listed::More { pages: r.pages, next })
                },
            decreases total - self.registry@[obj as int]->0.pages.len(),
        {
            let ghost past = glue.past();
            let ghost changes = self.window.changes();
            let ghost all = self.registry@;
            let ghost r = all[obj as int]->0;
            if !self.fetch(next, 0, PAGE_WORDS, glue) {
                proof {
                    moves_add_up(
                        old(glue).past(),
                        past,
                        glue.past(),
                        old(self).window.changes(),
                        changes,
                        self.window.changes(),
                        lists,
                        Seq::empty(),
                    );
                    assert(lists + Seq::<Moved>::empty() =~= lists);
                }
                self.give_up(a, core, t, Ghost(pins), obj, Ghost(b));
                return (TEE_ERROR_BAD_PARAMETERS, Ghost(lists));
            }
            proof {
                let m = Moved::Read { page: next, offset: 0, words: self.copy@.take(PAGE_WORDS as int) };
                assert(self.copy@.take(PAGE_WORDS as int) =~= self.copy@);
                moves_add_up(old(glue).past(), past, glue.past(), old(self).window.changes(), changes, self.window.changes(), lists, seq![m]);
                assert(lists + seq![m] =~= lists.push(m));
                assert(lists.push(m).drop_last() =~= lists);
                lists = lists.push(m);
            }
            let ghost s = self.threads();
            let list_step = self.registry.take_list(obj, &self.copy, &self.map);
            if let ListStep::Bad = list_step {
                self.give_up(a, core, t, Ghost(pins), obj, Ghost(b));
                return (TEE_ERROR_BAD_PARAMETERS, Ghost(lists));
            }
            let ghost taken = self.registry@[obj as int]->0;
            proof {
                assert(self.registry@ == all.update(obj as int, Some(taken)));
                new_entry_is_kept(base, s, all, core, t@, held, obj as int, taken);
                assert forall|i: int| 0 <= i < taken.pages.len() implies self.map@.normal(#[trigger] taken.pages[i]) by {
                    if i < r.pages.len() {
                        assert(taken.pages[i] == all[obj as int]->Some_0.pages[i]);
                    } else {
                        assert(taken.pages[i] == self.copy@[i - r.pages.len()]);
                    }
                }
                entry_keeps_normal(all, obj as int, taken, self.map@);
                assert(self.registry@ =~= b.all.update(obj as int, Some(taken)));
                assert(added(b, self.known(), obj as int, taken));
            }
            match list_step {
                ListStep::More { next: n } => {
                    next = n;
                },
                _ => {
                    let _out1 = self.event(Event::Publish { core, obj });
                    let ghost y = self.threads();
                    let _out2 = self.event(Event::Unpin { core, obj });
                    proof {
                        new_memory_is_live(base, s, self.registry@, core, t@, held, obj, _out1, y, _out2, self.threads());
                        assert(held.update(obj as int, false) =~= pins);
                    }
                    return (TEE_SUCCESS, Ghost(lists));
                },
            }
        }
    }

    /// The registration that this call began is given up. `b` is what was known before.
    pub(crate) fn give_up(&mut self, a: Ghost<Adapter>, core: usize, t: Ghost<usize>, pins: Ghost<Seq<bool>>, obj: usize, b: Ghost<Known>)
        requires
            obj < MEMORIES,
            pins@.len() == OBJECTS,
            !pins@[obj as int],
            old(self).serves(a@, core, t@, pins@.update(obj as int, true), Some(obj as int)),
            old(self).registry@[obj as int] matches Some(r) && added(b@, old(self).known(), obj as int, r),
        ensures
            final(self).serves(a@, core, t@, pins@, None),
            final(self).window == old(self).window,
            final(self).known() == b@,
    {
        let ghost all = self.registry@;
        let ghost held = pins@.update(obj as int, true);
        self.registry.forget(obj);
        proof {
            forgotten_keeps_normal(all, obj as int, self.map@);
            assert(self.registry@ =~= b@.all);
            let s = self.threads();
            assert forall|o: int| 0 <= o < MEMORIES && o != obj implies #[trigger] settled_entry(s, self.registry@, o) by {
                assert(settled_entry(s, all, o));
            }
        }
        self.drop_new(a, core, t, pins, obj);
    }
}

pub(crate) proof fn entry_keeps_normal(all: All, o: int, m: Registered, ram: crate::ram::Ram)
    requires
        pages_are_normal(all, ram),
        0 <= o < all.len(),
        forall|i: int| 0 <= i < m.pages.len() ==> ram.normal(#[trigger] m.pages[i]),
    ensures
        pages_are_normal(all.update(o, Some(m)), ram),
{
    let after = all.update(o, Some(m));
    assert forall|p: int, i: int| 0 <= p < after.len() && after[p] is Some && 0 <= i < after[p]->Some_0.pages.len() implies ram.normal(
        #[trigger] after[p]->Some_0.pages[i],
    ) by {
        if p == o {
            assert(m.pages[i] == after[p]->Some_0.pages[i]);
        } else {
            assert(all[p]->Some_0.pages[i] == after[p]->Some_0.pages[i]);
        }
    }
}

proof fn forgotten_keeps_normal(all: All, o: int, ram: crate::ram::Ram)
    requires
        pages_are_normal(all, ram),
        0 <= o < all.len(),
    ensures
        pages_are_normal(all.update(o, None), ram),
{
    let after = all.update(o, None);
    assert forall|p: int, i: int|
        0 <= p < after.len() && after[p] is Some && 0 <= i < after[p]->Some_0.pages.len() implies ram.normal(
        #[trigger] after[p]->Some_0.pages[i],
    ) by {
        assert(all[p]->Some_0.pages[i] == after[p]->Some_0.pages[i]);
    }
}

} // verus!
