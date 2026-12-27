//! A yielding call, from the registers of Linux to the answer.
//!
//! `begin` and `next` decide. They return what the glue has to do, and are told nothing back: what was
//! copied from normal memory lies in `copy`, and may be anything. `call` joins the two. What a call does
//! as a whole is `outcome::does`.
use crate::config::*;
use crate::message::*;
#[cfg(verus_only)]
use crate::outcome::*;
use crate::outcome::{Known, Moved};
#[cfg(verus_only)]
use crate::ram::Ram;
use crate::ram::{RamMap, Range};
use crate::registry::*;
use crate::smc::*;
#[cfg(verus_only)]
use crate::turn::*;
#[cfg(verus_only)]
use crate::window::Shown;
use crate::window::Window;
#[cfg(verus_only)]
use verusty_core::model::{step, State};
use verusty_core::model::{Event, Kind, Out, Refusal};
use verusty_core::thread::Table;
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

proof fn one_more_is_seen(a: Past, b: Past, first: nat, now: Seen)
    requires
        each_change_is_seen(a, b, first),
        changes_seen(a, b, first, b.syncs.len() as int) <= now.changes <= changes_seen(a, b, first, b.syncs.len() as int) + 1,
    ensures
        each_change_is_seen(a, b.then_sync(now), first),
        changes_seen(a, b.then_sync(now), first, (b.syncs.len() + 1) as int) == now.changes,
{
    let c = b.then_sync(now);
    assert forall|i: int| a.syncs.len() <= i < c.syncs.len() implies {
        let before = changes_seen(a, c, first, i);
        before <= (#[trigger] c.syncs[i]).changes <= before + 1
    } by {
        assert(changes_seen(a, c, first, i) == changes_seen(a, b, first, i));
        if i < b.syncs.len() {
            assert(c.syncs[i] == b.syncs[i]);
        }
    }
}

/// The last `sync` before move `i` came with this page in the window, for writing if it was written.
pub open spec fn seen(p: Past, i: int) -> bool {
    p.syncs[p.when[i] - 1].shown matches Some(s) && s.page == p.moved[i].page() && (p.moved[i] is Write ==> s.write)
}

/// `synced`, but the `sync` after the last move may be missing. Then the window is closed already.
spec fn syncing(a: Past, b: Past, shown: Option<Shown>) -> bool {
    &&& a.moved.len() <= b.moved.len()
    &&& a.syncs.len() <= b.syncs.len()
    &&& b.when.len() == b.moved.len()
    &&& forall|i: int| a.moved.len() <= i < b.moved.len() ==> {
        &&& a.syncs.len() < #[trigger] b.when[i] <= b.syncs.len()
        &&& seen(b, i)
        &&& if b.when[i] < b.syncs.len() { b.syncs[b.when[i] as int].shown is None } else { shown is None }
    }
}

proof fn sync_completes(a: Past, b: Past, now: Seen)
    requires
        syncing(a, b, now.shown),
    ensures
        synced(a, b.then_sync(now)),
{
    let c = b.then_sync(now);
    assert forall|i: int| a.moved.len() <= i < c.moved.len() implies {
        &&& a.syncs.len() < #[trigger] c.when[i] < c.syncs.len()
        &&& seen(c, i)
        &&& c.syncs[c.when[i] as int].shown is None
    } by {
        assert(b.when[i] == c.when[i] && seen(b, i));
    }
}

proof fn synced_waits_for_nothing(a: Past, b: Past, shown: Option<Shown>)
    requires
        synced(a, b),
        a.syncs.len() <= b.syncs.len(),
    ensures
        syncing(a, b, shown),
{
}

/// `b` ends with a `sync` that saw the window as it is for this move.
proof fn move_is_synced(a: Past, b: Past, m: Moved)
    requires
        synced(a, b),
        a.syncs.len() < b.syncs.len(),
        b.syncs.last().shown matches Some(s) && s.page == m.page() && (m is Write ==> s.write),
    ensures
        syncing(a, b.then(m), None),
{
    let c = b.then(m);
    assert forall|i: int| a.moved.len() <= i < c.moved.len() implies {
        &&& a.syncs.len() < #[trigger] c.when[i] <= c.syncs.len()
        &&& seen(c, i)
        &&& c.when[i] < c.syncs.len() ==> c.syncs[c.when[i] as int].shown is None
    } by {
        if i < b.moved.len() {
            assert(b.when[i] == c.when[i] && seen(b, i));
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
enum Action {
    /// The call is over. These go into w0 to w3.
    Return([u32; 4]),
    /// Only `sync`, then `next`.
    Again,
    Read { offset: usize, words: usize },
    Write { offset: usize, words: usize },
}

impl Action {
    /// The window is as this action needs it.
    spec fn fits(self, shown: Option<Shown>) -> bool {
        match self {
            Action::Return(_) => shown is None,
            Action::Again => shown is None,
            Action::Read { offset, words } => shown is Some && in_page(offset, words),
            Action::Write { offset, words } => shown matches Some(s) && s.write && in_page(offset, words),
        }
    }
}

/// How far a call is: the action that comes next, or was just done.
#[derive(Clone, Copy)]
enum Stage {
    /// The copy of the message.
    Message,
    /// Nothing. After it opens the page of the list at `list`, which Linux named.
    ToList { obj: usize, list: u64 },
    /// The copy of a page of the list.
    List { obj: usize },
    /// Nothing. After it opens the message again.
    ToAnswer { ret: u32 },
    /// The answer goes out.
    Answer,
}

/// The call that runs. From stage 2 on a suspended thread has to keep it. `before`, `x` and `moved` are for
/// the proofs, and take no room.
#[allow(dead_code)]
struct Call {
    core: usize,
    place: Place,
    /// A second message has to follow.
    rpc: bool,
    /// The registration in which the message lies. It is pinned.
    own: Option<usize>,
    /// Our only copy of the header. `copy` is used again for page lists.
    header: [u64; HEADER_WORDS],
    stage: Stage,
    before: Ghost<Known>,
    x: Ghost<[u64; 8]>,
    moved: Ghost<Seq<Moved>>,
}

impl Call {
    spec fn own(self) -> Option<int> {
        match self.own {
            Some(o) => Some(o as int),
            None => None,
        }
    }

    /// What does not change while the call runs.
    spec fn same(self, b: Call) -> bool {
        self == Call { header: self.header, stage: self.stage, ..b }
    }
}

type Threads = Table<CORES, THREADS, MEMORIES>;

/// All that the kernel knows. One of it, in static memory, behind the lock.
pub struct Adapter {
    window: Window,
    /// Our private copy of a message or of one page of a page list, and the answer before it is written.
    copy: [u64; PAGE_WORDS],
    map: RamMap,
    registry: Registry,
    /// None before `start`.
    table: Option<Threads>,
}

impl Adapter {
    /// True between any two calls.
    pub closed spec fn wf(&self) -> bool {
        &&& self.sound()
        &&& self.window.shown() is None
        &&& match self.table {
            Some(t) => idle(t@, self.registry@),
            None => forall|o: int| 0 <= o < MEMORIES ==> #[trigger] self.registry@[o] is None,
        }
    }

    /// True also in the middle of a call.
    spec fn sound(&self) -> bool {
        &&& self.window.wf()
        &&& self.map.wf()
        &&& self.registry.wf()
        &&& pages_are_normal(self.registry@, self.map@)
        &&& self.window.shown() matches Some(s) ==> self.map@.normal(s.page)
        &&& self.table matches Some(t) ==> t.wf() && self.window.linked()
    }

    pub closed spec fn known(&self) -> Known {
        Known {
            started: self.table is Some,
            ram: self.map@,
            all: self.registry@,
            pieces: self.registry.pieces(),
        }
    }

    pub open spec fn ram(&self) -> Ram {
        self.known().ram
    }

    /// The table of the core, once there is one.
    pub closed spec fn threads(&self) -> Option<State> {
        match self.table {
            Some(t) => Some(t@),
            None => None,
        }
    }

    pub closed spec fn window_spec(&self) -> Window {
        self.window
    }

    /// What `wf` means for others: the registry is sound, no thread is left, exactly the live objects of the
    /// core are registered, and no address of the window leads anywhere.
    pub proof fn between_calls(&self)
        requires
            self.wf(),
        ensures
            self.known().sound(),
            self.threads() matches Some(s) ==> idle(s, self.known().all),
            forall|va: u64| #[trigger] self.window_spec().reach(va) is Nothing,
            // For `used_cookie_has_room`.
            pieces_are_apart(self.known().pieces),
            self.known().pieces.len() == self.known().all.len(),
            forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] self.known().all[o] matches Some(m) ==> self.known().pieces[o] matches Some(p)
                && p.len == page_count(m.offset, m.size) && 0 <= p.first && p.first + p.len <= POOL_PAGES),
    {
        self.registry.registry_is_sound();
        self.registry.pieces_are_sound();
        assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] self.registry@[o] matches Some(m) ==> m.complete()) by {
            if let Some(t) = self.table {
                assert(settled_entry(t@, self.registry@, o));
            }
        }
        assert forall|va: u64| #[trigger] self.window_spec().reach(va) is Nothing by {
            self.window.window_reaches_only_what_is_shown(va);
        }
    }

    /// For static memory. Knows no normal memory, and refuses every call.
    pub const fn empty() -> (r: Self)
        ensures
            r.wf(),
            !r.known().started,
    {
        Adapter {
            window: Window::empty(),
            copy: [0; PAGE_WORDS],
            map: RamMap::new(Range { start: 0, end: 0 }),
            registry: Registry::empty(),
            table: None,
        }
    }

    pub fn window(&self) -> (r: &Window)
        ensures
            *r == self.window_spec(),
    {
        &self.window
    }

    /// Once, at boot, when this structure has its final place. `leaf_at` is the physical address of
    /// `window().leaf()`. False if it is not one, or if this is not the first time.
    pub fn start(&mut self, map: RamMap, leaf_at: u64) -> (r: bool)
        requires
            old(self).wf(),
            map.wf(),
        ensures
            final(self).wf(),
            r == (!old(self).known().started && leaf_at % PAGE == 0 && leaf_at < crate::ram::ADDRESSES),
            !r ==> final(self).known() == old(self).known(),
            r ==> final(self).known() == (Known { started: true, ram: map@, ..old(self).known() }),
            r ==> forall|o: int| 0 <= o < MEMORIES ==> #[trigger] final(self).known().all[o] is None,
    {
        if self.table.is_some() || !self.window.link(leaf_at) {
            return false;
        }
        self.map = map;
        let table = Table::new([Kind::Memory; MEMORIES]);
        proof {
            table.wf_gives_inv();
            self.registry.registry_is_sound();
            assert forall|o: int| 0 <= o < MEMORIES implies #[trigger] settled_entry(table@, self.registry@, o) by {}
        }
        self.table = Some(table);
        true
    }

    /// A yielding call from Linux, from entry to return. `core` is the number of this core, `x` are x0 to
    /// x7 as Linux left them. The result goes into w0 to w3, with the upper halves clear.
    pub fn call<G: Glue>(&mut self, core: usize, x: [u64; 8], glue: &mut G) -> (r: [u32; 4])
        requires
            old(self).wf(),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).wf(),
            does(old(self).known(), core, x, final(self).known(), since(old(glue).past(), final(glue).past()), r@),
            synced(old(glue).past(), final(glue).past()),
            in_step(old(glue).past(), final(glue).past(), old(self).window_spec().changes(), final(self).window_spec().changes()),
    {
        hide(synced);
        hide(syncing);
        hide(each_change_is_seen);
        let ghost start = glue.past();
        let ghost first = self.window.changes();
        proof {
            assert(since(start, start) =~= Seq::empty());
            assert(start.moved + Seq::<Moved>::empty() =~= start.moved);
            assert(synced(start, start)) by {
                reveal(synced);
            }
            assert(each_change_is_seen(start, start, first)) by {
                reveal(each_change_is_seen);
            }
        }
        let (mut call, mut action) = match self.begin(core, x) {
            Ok(begun) => begun,
            Err(w0) => {
                let r = [w0, 0, 0, 0];
                assert(r@ =~= seq![w0, 0, 0, 0]);
                return r;
            },
        };
        proof {
            synced_waits_for_nothing(start, start, self.window.shown());
        }
        loop
            invariant
                start == old(glue).past(),
                glue.past().moved == start.moved + call.moved@,
                start.syncs.len() <= glue.past().syncs.len(),
                syncing(start, glue.past(), self.window.shown()),
                first == old(self).window.changes(),
                each_change_is_seen(start, glue.past(), first),
                changes_seen(start, glue.past(), first, glue.past().syncs.len() as int) <= self.window.changes() <= changes_seen(
                    start,
                    glue.past(),
                    first,
                    glue.past().syncs.len() as int,
                ) + 1,
                call.core == core,
                call.x@ == x,
                call.before@ == old(self).known(),
                self.sound(),
                action.fits(self.window.shown()),
                match action {
                    Action::Return(r) => self.wf() && does(call.before@, core, x, self.known(), call.moved@, r@),
                    _ => self.awaits(call, action),
                },
            decreases if action is Return { 0 } else { 1 + self.steps_left(call) },
        {
            let ghost here = *self;
            let ghost was = call;
            proof {
                let now = Seen { shown: self.window.shown(), changes: self.window.changes() };
                sync_completes(start, glue.past(), now);
                one_more_is_seen(start, glue.past(), first, now);
            }
            glue.sync(&self.window);
            let ghost past = glue.past();
            match action {
                Action::Return(answer) => {
                    assert(since(start, glue.past()) =~= call.moved@);
                    return answer;
                },
                Action::Again => {},
                Action::Read { offset, words } => glue.read(&self.window, offset, words, &mut self.copy),
                Action::Write { offset, words } => glue.write(&self.window, offset, words, &self.copy),
            }
            assert(each_change_is_seen(start, glue.past(), first)) by {
                reveal(each_change_is_seen);
                assert(forall|i: int| #[trigger] changes_seen(start, glue.past(), first, i) == changes_seen(start, past, first, i));
            }
            let ghost m = if action is Again { call.moved@ } else { call.moved@.push(glue.past().moved.last()) };
            call.moved = Ghost(m);
            proof {
                if !(action is Again) {
                    move_is_synced(start, past, glue.past().moved.last());
                }
                assert(glue.past().moved =~= start.moved + m);
                action_was_done(here, *self, was, call, action);
            }
            action = self.next(&mut call);
            proof {
                // After a move the window is closed. Else nothing waits for a `sync`.
                if was.stage is ToList || was.stage is ToAnswer {
                    synced_waits_for_nothing(start, glue.past(), self.window.shown());
                }
            }
        }
    }

    /// `core` is busy with this call, and `making` is a registration that is not complete yet.
    spec fn runs(&self, c: Call, making: Option<int>) -> bool {
        let function = low(c.x@[0]);
        &&& self.sound()
        &&& self.table matches Some(t) && busy(t@, self.registry@, c.core as int, c.own(), making)
        &&& c.core < CORES
        &&& c.before@.started
        &&& c.before@.sound()
        &&& c.before@.ram == self.map@
        &&& takes_message(function)
        &&& c.rpc == (function != CALL_WITH_ARG)
        &&& message_place(c.before@, c.x@) == Some(c.place)
        &&& own_memory(c.before@, c.x@) == c.own()
        &&& self.map@.normal(c.place.page)
        &&& c.place.offset % 8 == 0
        &&& 32 <= c.place.room
        &&& c.place.offset + c.place.room <= PAGE
    }

    /// The message was read, and asks for `q`.
    spec fn has_read(&self, c: Call, m: Seq<Moved>, q: Request) -> bool {
        &&& reads_message(c.place, m)
        &&& c.header@ == m[0].words().take(HEADER_WORDS as int)
        &&& q == request_of(c.before@, c.x@, m)
    }

    /// Of the list some pages were read, and `next` is where it goes on.
    spec fn lists(&self, c: Call, obj: usize, next: u64, m: Seq<Moved>) -> bool {
        let k = c.before@;
        &&& self.has_read(c, m, request_of(k, c.x@, m))
        &&& request_of(k, c.x@, m) matches Request::Register { cookie, list, offset, size } && {
            let b = cleared(k, c.own(), cookie);
            &&& c.own() is None || named(k.all, cookie) != c.own()
            &&& !b.full()
            &&& room_for(b.pieces, page_count(offset, size))
            &&& self.registry@[obj as int] matches Some(r) && {
                &&& added(b, self.known(), obj as int, r)
                &&& r == Registered { cookie, handle: r.handle, offset, size, pages: r.pages }
                &&& !r.complete()
                &&& listed(k.ram, page_count(offset, size), list, m.skip(1)) == (Listed::More { pages: r.pages, next })
            }
        }
    }

    /// Only the answer is missing.
    spec fn has_settled(&self, c: Call, m: Seq<Moved>, ret: u32) -> bool {
        &&& self.has_read(c, m, request_of(c.before@, c.x@, m))
        &&& settles(c.before@, c.own(), request_of(c.before@, c.x@, m), m.skip(1), self.known(), ret)
    }

    /// The state before the action of `c.stage`. `m` was moved until then.
    spec fn stands(&self, c: Call, m: Seq<Moved>) -> bool {
        let shown = self.window.shown();
        match c.stage {
            Stage::Message => {
                &&& self.runs(c, None)
                &&& m.len() == 0
                &&& self.known() == c.before@
                &&& shown == Some(Shown { page: c.place.page, write: false })
            },
            Stage::ToList { obj, list } => {
                &&& obj < MEMORIES
                &&& self.runs(c, Some(obj as int))
                &&& self.lists(c, obj, list, m)
                &&& shown is None
            },
            Stage::List { obj } => {
                &&& obj < MEMORIES
                &&& self.runs(c, Some(obj as int))
                &&& shown matches Some(s) && !s.write && self.lists(c, obj, s.page, m)
            },
            Stage::ToAnswer { ret } => {
                &&& self.runs(c, None)
                &&& self.has_settled(c, m, ret)
                &&& shown is None
            },
            Stage::Answer => {
                let ret = high(self.copy@[1]);
                &&& self.runs(c, None)
                &&& self.has_settled(c, m, ret)
                &&& self.copy@.take(ANSWER_WORDS as int) == answer_words(m[0].words(), ret)
                &&& shown == Some(Shown { page: c.place.page, write: true })
            },
        }
    }

    spec fn action_of(c: Call) -> Action {
        match c.stage {
            Stage::Message => Action::Read { offset: c.place.offset, words: copy_words(c.place.room as int) as usize },
            Stage::List { .. } => Action::Read { offset: 0, words: PAGE_WORDS },
            Stage::Answer => Action::Write { offset: (c.place.offset + 8) as usize, words: ANSWER_WORDS },
            Stage::ToList { .. } | Stage::ToAnswer { .. } => Action::Again,
        }
    }

    /// `a` is to be done.
    spec fn awaits(&self, c: Call, a: Action) -> bool {
        self.stands(c, c.moved@) && a == Self::action_of(c)
    }

    /// The action is done, whatever it brought.
    spec fn has_done(&self, c: Call) -> bool {
        match Self::action_of(c) {
            Action::Read { offset, words } => {
                &&& c.moved@.len() > 0
                &&& self.stands(c, c.moved@.drop_last())
                &&& c.moved@.last() == (Moved::Read {
                    page: self.window.shown()->Some_0.page,
                    offset: offset as int,
                    words: self.copy@.take(words as int),
                })
            },
            Action::Write { offset, words } => {
                &&& c.moved@.len() > 0
                &&& self.stands(c, c.moved@.drop_last())
                &&& c.moved@.last() == (Moved::Write {
                    page: self.window.shown()->Some_0.page,
                    offset: offset as int,
                    words: self.copy@.take(words as int),
                })
            },
            _ => self.stands(c, c.moved@),
        }
    }

    /// An upper limit for the steps to the end of the call. It counts the pages of a list that are missing.
    spec fn steps_left(&self, c: Call) -> nat {
        let missing = |obj: usize| {
            let r = self.registry@[obj as int]->Some_0;
            page_count(r.offset, r.size) - r.pages.len()
        };
        match c.stage {
            Stage::Message => (2 * POOL_PAGES + 5) as nat,
            Stage::ToList { obj, .. } => (2 * missing(obj) + 4) as nat,
            Stage::List { obj } => (2 * missing(obj) + 3) as nat,
            Stage::ToAnswer { .. } => 2,
            Stage::Answer => 1,
        }
    }

    /// One event of the core.
    fn step(&mut self, e: Event) -> (out: Out)
        requires
            old(self).table matches Some(t) && t.wf(),
        ensures
            *final(self) == (Adapter { table: final(self).table, ..*old(self) }),
            final(self).table matches Some(t) && t.wf(),
            step(old(self).table->Some_0@, e, out, final(self).table->Some_0@),
            verusty_core::invariant::inv(old(self).table->Some_0@),
            verusty_core::invariant::inv(final(self).table->Some_0@),
            old(self).table->Some_0@.threads.len() == THREADS,
            old(self).table->Some_0@.cores.len() == CORES,
            old(self).table->Some_0@.objs.len() == MEMORIES,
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

    /// Takes the registers apart. A refusal here has changed nothing, and nothing was read.
    fn begin(&mut self, core: usize, x: [u64; 8]) -> (r: Result<(Call, Action), u32>)
        requires
            old(self).wf(),
        ensures
            final(self).sound(),
            match r {
                Ok((c, a)) => {
                    &&& c.core == core
                    &&& c.x@ == x
                    &&& c.before@ == old(self).known()
                    &&& c.moved@ == Seq::<Moved>::empty()
                    &&& !(a is Return)
                    &&& a.fits(final(self).window.shown())
                    &&& final(self).awaits(c, a)
                    &&& final(self).window.changes() == old(self).window.changes() + 1
                },
                Err(w0) => final(self).wf() && final(self).window == old(self).window && does(old(self).known(), core, x, final(self).known(), Seq::empty(), seq![w0, 0, 0, 0]),
            },
    {
        let ghost before = self.known();
        proof {
            self.between_calls();
        }
        let function = low_half(x[0]);
        if self.table.is_none() {
            return Err(RETURN_UNKNOWN_FUNCTION);
        }
        if function == RETURN_FROM_RPC {
            // No thread is ever suspended, so there is nothing to resume.
            return Err(RETURN_ERESUME);
        }
        if function != CALL_WITH_ARG && function != CALL_WITH_RPC_ARG && function != CALL_WITH_REGD_ARG {
            return Err(RETURN_UNKNOWN_FUNCTION);
        }
        let address = join(low_half(x[2]), low_half(x[1]));
        let (own, place) = if function == CALL_WITH_REGD_ARG {
            let found = self.registry.find(address);
            proof {
                if let Some((o, _)) = found {
                    cookie_names_one(self.registry@, o as int, address);
                } else {
                    assert(forall|o: int| !has_cookie(self.registry@, o, address));
                }
            }
            match found {
                None => return Err(RETURN_EBADADDR),
                Some((o, handle)) => {
                    assert(settled_entry(self.table->Some_0@, self.registry@, o as int));
                    match self.registry.locate(o, low_half(x[3])) {
                        None => return Err(RETURN_EBADADDR),
                        Some(place) => {
                            proof {
                                place_is_good(before, o as int, low(x[3]));
                            }
                            (Some((o, handle)), place)
                        },
                    }
                },
            }
        } else if self.map.is_normal(address) {
            (None, Place { page: address, offset: 0, room: PAGE as usize })
        } else {
            return Err(RETURN_EBADADDR);
        };
        let ghost all = self.registry@;
        let ghost s0 = self.table->Some_0@;
        let out = self.step(Event::Enter { core });
        proof {
            if core < CORES {
                call_begins(s0, all, core, out, self.table->Some_0@);
            }
        }
        match out {
            Out::Started { .. } => {},
            // Never happens if `core` is right: the lock is held for whole calls, so all threads are free.
            Out::Refused(Refusal::NoThread) => return Err(RETURN_ETHREAD_LIMIT),
            _ => return Err(RETURN_EBUSY),
        }
        if let Some((_o, handle)) = own {
            let ghost s1 = self.table->Some_0@;
            let _out = self.step(Event::Pin { core, kind: Kind::Memory, handle });
            proof {
                own_is_pinned(s1, all, core, _o as int, handle, _out, self.table->Some_0@);
            }
        }
        let _open = self.window.open(place.page, false, &self.map);
        assert(_open);
        let left = place.room / 8;
        let words = if left < COPY_WORDS { left } else { COPY_WORDS };
        let call = Call {
            core,
            place,
            rpc: function != CALL_WITH_ARG,
            own: if let Some((o, _)) = own {
                Some(o)
            } else {
                None
            },
            header: [0; HEADER_WORDS],
            stage: Stage::Message,
            before: Ghost(before),
            x: Ghost(x),
            moved: Ghost(Seq::empty()),
        };
        assert(self.known() == before);
        Ok((call, Action::Read { offset: place.offset, words }))
    }

    /// The last action is done. The window goes from one page to another only by way of closed, so that
    /// a `sync` lies in between.
    fn next(&mut self, c: &mut Call) -> (a: Action)
        requires
            old(self).has_done(*old(c)),
        ensures
            final(self).sound(),
            final(c).same(*old(c)),
            a.fits(final(self).window.shown()),
            old(self).window.shown() is Some ==> final(self).window.shown() is None,
            old(self).window.changes() <= final(self).window.changes() <= old(self).window.changes() + 1,
            match a {
                Action::Return(r) => final(self).wf() && does(
                    old(c).before@,
                    old(c).core,
                    old(c).x@,
                    final(self).known(),
                    old(c).moved@,
                    r@,
                ),
                _ => final(self).awaits(*final(c), a) && final(self).steps_left(*final(c)) < old(self).steps_left(*old(c)),
            },
    {
        self.window.close();
        match c.stage {
            Stage::Message => self.decide(c),
            Stage::ToList { obj, list } => self.open_list(c, obj, list),
            Stage::List { obj } => self.take_list(c, obj),
            Stage::ToAnswer { ret } => self.open_answer(c, ret),
            Stage::Answer => {
                proof {
                    let m = c.moved@;
                    assert(m.subrange(1, m.len() - 1) =~= m.drop_last().skip(1));
                    assert(m[0] == m.drop_last()[0]);
                    assert(m.last().words()[1] == self.copy@[1]);
                }
                self.finish(c, RETURN_OK)
            },
        }
    }

    /// The call is over: nothing is held any more, and the thread is free.
    fn finish(&mut self, c: &Call, w0: u32) -> (a: Action)
        requires
            old(self).runs(*c, None),
            old(self).window.shown() is None,
        ensures
            final(self).wf(),
            final(self).known() == old(self).known(),
            final(self).window == old(self).window,
            a matches Action::Return(r) && r@ == code(w0),
    {
        let ghost all = self.registry@;
        if let Some(obj) = c.own {
            let ghost s = self.table->Some_0@;
            let _out = self.step(Event::Unpin { core: c.core, obj });
            proof {
                own_is_unpinned(s, all, c.core, obj, _out, self.table->Some_0@);
            }
        }
        let ghost s = self.table->Some_0@;
        let _out = self.step(Event::Exit { core: c.core });
        proof {
            call_ends(s, all, c.core, _out, self.table->Some_0@);
        }
        let r = [w0, 0, 0, 0];
        assert(r@ =~= code(w0));
        Action::Return(r)
    }

    /// The request is settled, and the message has to be opened again for the answer.
    fn answer(&mut self, c: &mut Call, ret: u32) -> (a: Action)
        requires
            old(self).runs(*old(c), None),
            old(self).has_settled(*old(c), old(c).moved@, ret),
            old(self).window.shown() is None,
        ensures
            *final(self) == *old(self),
            *final(c) == (Call { stage: Stage::ToAnswer { ret }, ..*old(c) }),
            a is Again,
            final(self).awaits(*final(c), a),
    {
        c.stage = Stage::ToAnswer { ret };
        Action::Again
    }

    /// The message is in `copy`. From here on Linux cannot change what it asks for.
    fn decide(&mut self, c: &mut Call) -> (a: Action)
        requires
            old(c).stage is Message,
            old(self).runs(*old(c), None),
            old(self).known() == old(c).before@,
            old(self).window.shown() is None,
            old(c).moved@.len() == 1,
            old(c).moved@[0] == (Moved::Read {
                page: old(c).place.page,
                offset: old(c).place.offset as int,
                words: old(self).copy@.take(copy_words(old(c).place.room as int)),
            }),
        ensures
            final(self).sound(),
            final(c).same(*old(c)),
            final(self).window == old(self).window,
            match a {
                Action::Return(r) => final(self).wf() && does(
                    old(c).before@,
                    old(c).core,
                    old(c).x@,
                    final(self).known(),
                    old(c).moved@,
                    r@,
                ),
                _ => a is Again && final(self).awaits(*final(c), a) && final(self).steps_left(*final(c)) < 2 * POOL_PAGES + 5,
            },
    {
        let ghost m = c.moved@;
        let ghost q = request_of(c.before@, c.x@, m);
        let request = read_message(&self.copy, c.place.room, c.rpc);
        c.header = [self.copy[0], self.copy[1], self.copy[2], self.copy[3]];
        proof {
            only_the_copy_counts(self.copy@, m[0].words(), c.place.room as int, c.rpc);
            assert(request == q);
            assert(c.header@ =~= m[0].words().take(HEADER_WORDS as int));
            assert(m.skip(1).len() == 0);
        }
        match request {
            Request::Refuse { code } => self.finish(c, code),
            Request::Answer { ret } => self.answer(c, ret),
            Request::Register { cookie, list, offset, size } => self.register(c, cookie, list, offset, size),
            Request::Unregister { cookie } => self.unregister(c, cookie),
        }
    }

    /// The object of a registration goes, before anybody else could use it.
    fn drop_new(&mut self, c: &Call, obj: usize)
        requires
            obj < MEMORIES,
            old(self).runs(*c, Some(obj as int)),
            old(self).registry@[obj as int] is None,
        ensures
            *final(self) == (Adapter { table: final(self).table, ..*old(self) }),
            final(self).runs(*c, None),
    {
        let ghost all = self.registry@;
        let ghost s = self.table->Some_0@;
        let _out1 = self.step(Event::Unpin { core: c.core, obj });
        let ghost y = self.table->Some_0@;
        let _out2 = self.step(Event::Release { core: c.core, obj });
        proof {
            new_memory_is_dropped(s, all, c.core, c.own(), obj, _out1, y, _out2, self.table->Some_0@);
            assert(all.update(obj as int, None) =~= all);
        }
    }

    /// If the cookie is in use, the old registration ends first: see `outcome::cleared`.
    fn register(&mut self, c: &mut Call, cookie: u64, list: u64, offset: u64, size: u64) -> (a: Action)
        requires
            old(self).runs(*old(c), None),
            old(self).known() == old(c).before@,
            old(self).window.shown() is None,
            old(c).moved@.len() == 1,
            old(self).has_read(*old(c), old(c).moved@, Request::Register { cookie, list, offset, size }),
        ensures
            final(self).sound(),
            final(c).same(*old(c)),
            final(self).window == old(self).window,
            a is Again,
            final(self).awaits(*final(c), a),
            final(self).steps_left(*final(c)) < 2 * POOL_PAGES + 5,
    {
        let ghost m = c.moved@;
        let ghost k = c.before@;
        proof {
            registration_is_bounded(m[0].words(), c.place.room as int, c.rpc);
            assert(m.skip(1).len() == 0);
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
                if c.own == Some(old) {
                    return self.answer(c, TEE_ERROR_BAD_PARAMETERS);
                }
                self.end(c, old, old_handle);
            },
        }
        let ghost b = self.known();
        let ghost before = self.registry;
        proof {
            assert(b == cleared(k, c.own(), cookie));
            assert forall|o: int| !has_cookie(b.all, o, cookie) by {
                if has_cookie(b.all, o, cookie) {
                    cookie_names_one(k.all, o, cookie);
                }
            }
        }
        let ghost s = self.table->Some_0@;
        let out = self.step(Event::Create { core: c.core, kind: Kind::Memory, parent: None });
        proof {
            memory_is_created(s, before@, c.core, c.own(), out, self.table->Some_0@);
        }
        let (obj, handle) = match out {
            Out::Created { obj, handle } => (obj, handle),
            _ => return self.answer(c, TEE_ERROR_OUT_OF_MEMORY),
        };
        if !self.registry.reserve(obj, handle, cookie, offset, size) {
            self.drop_new(c, obj);
            return self.answer(c, TEE_ERROR_OUT_OF_MEMORY);
        }
        c.stage = Stage::ToList { obj, list };
        proof {
            let r = Registered { cookie, handle, offset, size, pages: Seq::empty() };
            new_entry_is_kept(self.table->Some_0@, before@, c.core as int, c.own(), obj as int, r);
            assert(pages_are_normal(self.registry@, self.map@)) by {
                assert forall|o: int, i: int|
                    0 <= o < MEMORIES && self.registry@[o] is Some && 0 <= i < self.registry@[o]->Some_0.pages.len() implies self.map@.normal(
                    #[trigger] self.registry@[o]->Some_0.pages[i],
                ) by {
                    assert(o != obj);
                    assert(before@[o]->Some_0.pages[i] == self.registry@[o]->Some_0.pages[i]);
                }
            }
            assert(before@[obj as int] is None);
            assert(added(b, self.known(), obj as int, r));
        }
        Action::Again
    }

    /// A registration is over: the core releases its object, and only then it is forgotten.
    fn end(&mut self, c: &Call, obj: usize, handle: u32)
        requires
            old(self).runs(*c, None),
            old(self).window.shown() is None,
            obj < MEMORIES,
            old(self).registry@[obj as int] matches Some(m) && m.handle == handle,
            c.own != Some(obj),
        ensures
            final(self).runs(*c, None),
            final(self).window == old(self).window,
            final(self).known() == old(self).known().without(obj as int),
    {
        let ghost all = self.registry@;
        let ghost s = self.table->Some_0@;
        let _out1 = self.step(Event::Close { core: c.core, kind: Kind::Memory, handle });
        let ghost y = self.table->Some_0@;
        let _out2 = self.step(Event::Release { core: c.core, obj });
        proof {
            memory_is_released(s, all, c.core, c.own(), obj, handle, _out1, y, _out2, self.table->Some_0@);
        }
        self.registry.forget(obj);
        proof {
            forgotten_keeps_normal(all, obj as int, self.map@);
        }
    }

    fn unregister(&mut self, c: &mut Call, cookie: u64) -> (a: Action)
        requires
            old(self).runs(*old(c), None),
            old(self).known() == old(c).before@,
            old(self).window.shown() is None,
            old(c).moved@.len() == 1,
            old(self).has_read(*old(c), old(c).moved@, Request::Unregister { cookie }),
        ensures
            final(self).sound(),
            final(c).same(*old(c)),
            final(self).window == old(self).window,
            a is Again,
            final(self).awaits(*final(c), a),
            final(self).steps_left(*final(c)) < 2 * POOL_PAGES + 5,
    {
        let ghost k = c.before@;
        assert(c.moved@.skip(1).len() == 0);
        let (obj, handle) = match self.registry.find(cookie) {
            None => {
                assert(forall|o: int| !has_cookie(k.all, o, cookie));
                return self.answer(c, TEE_ERROR_BAD_PARAMETERS);
            },
            Some(found) => found,
        };
        proof {
            cookie_names_one(k.all, obj as int, cookie);
        }
        // The answer has to go into this very memory.
        if c.own == Some(obj) {
            return self.answer(c, TEE_ERROR_BAD_PARAMETERS);
        }
        self.end(c, obj, handle);
        self.answer(c, TEE_SUCCESS)
    }

    /// The registration that this call began is given up.
    fn give_up(&mut self, c: &mut Call, obj: usize) -> (a: Action)
        requires
            obj < MEMORIES,
            old(self).runs(*old(c), Some(obj as int)),
            old(self).window.shown() is None,
            old(self).registry@[obj as int] matches Some(r) && added(
                cleared(old(c).before@, old(c).own(), r.cookie),
                old(self).known(),
                obj as int,
                r,
            ),
            old(self).has_read(*old(c), old(c).moved@, request_of(old(c).before@, old(c).x@, old(c).moved@)),
            settles(
                old(c).before@,
                old(c).own(),
                request_of(old(c).before@, old(c).x@, old(c).moved@),
                old(c).moved@.skip(1),
                cleared(old(c).before@, old(c).own(), old(self).registry@[obj as int]->Some_0.cookie),
                TEE_ERROR_BAD_PARAMETERS,
            ),
        ensures
            final(self).sound(),
            final(self).window == old(self).window,
            *final(c) == (Call { stage: final(c).stage, ..*old(c) }),
            final(c).stage is ToAnswer,
            a is Again,
            final(self).awaits(*final(c), a),
    {
        let ghost all = self.registry@;
        let ghost b = cleared(c.before@, c.own(), all[obj as int]->Some_0.cookie);
        self.registry.forget(obj);
        proof {
            forgotten_keeps_normal(all, obj as int, self.map@);
            assert(self.registry@ =~= b.all);
            let s = self.table->Some_0@;
            assert forall|o: int| 0 <= o < MEMORIES && o != obj implies #[trigger] settled_entry(s, self.registry@, o) by {
                assert(settled_entry(s, all, o));
            }
        }
        self.drop_new(c, obj);
        self.answer(c, TEE_ERROR_BAD_PARAMETERS)
    }

    /// `list` is what Linux named as the next page of the list.
    fn open_list(&mut self, c: &mut Call, obj: usize, list: u64) -> (a: Action)
        requires
            old(c).stage == (Stage::ToList { obj, list }),
            old(self).stands(*old(c), old(c).moved@),
        ensures
            final(self).sound(),
            final(c).same(*old(c)),
            a.fits(final(self).window.shown()),
            old(self).window.changes() <= final(self).window.changes() <= old(self).window.changes() + 1,
            !(a is Return),
            final(self).awaits(*final(c), a),
            final(self).steps_left(*final(c)) < old(self).steps_left(*old(c)),
    {
        if self.window.open(list, false, &self.map) {
            c.stage = Stage::List { obj };
            Action::Read { offset: 0, words: PAGE_WORDS }
        } else {
            self.give_up(c, obj)
        }
    }

    /// A page of the list is in `copy`.
    fn take_list(&mut self, c: &mut Call, obj: usize) -> (a: Action)
        requires
            old(c).stage == (Stage::List { obj }),
            obj < MEMORIES,
            old(self).runs(*old(c), Some(obj as int)),
            old(self).window.shown() is None,
            old(c).moved@.len() > 0,
            old(c).moved@.last() matches Moved::Read { page, offset, words } && {
                &&& offset == 0
                &&& words == old(self).copy@.take(PAGE_WORDS as int)
                &&& old(self).map@.normal(page)
                &&& old(self).lists(*old(c), obj, page, old(c).moved@.drop_last())
            },
        ensures
            final(self).sound(),
            final(c).same(*old(c)),
            final(self).window == old(self).window,
            a is Again,
            final(self).awaits(*final(c), a),
            final(self).steps_left(*final(c)) < old(self).steps_left(*old(c)),
    {
        let ghost k = c.before@;
        let ghost m = c.moved@;
        let ghost all = self.registry@;
        let ghost r = all[obj as int]->Some_0;
        let ghost s = self.table->Some_0@;
        let step = self.registry.take_list(obj, &self.copy, &self.map);
        proof {
            assert(m.skip(1).drop_last() =~= m.drop_last().skip(1));
            assert(m.skip(1).last() == m.last());
            assert(m[0] == m.drop_last()[0]);
            assert(m.last().words() =~= self.copy@);
            assert(self.has_read(*c, m, request_of(k, c.x@, m)));
        }
        if let ListStep::Bad = step {
            return self.give_up(c, obj);
        }
        proof {
            let taken = self.registry@[obj as int]->Some_0;
            assert(self.registry@ == all.update(obj as int, Some(taken)));
            new_entry_is_kept(s, all, c.core as int, c.own(), obj as int, taken);
            assert(pages_are_normal(self.registry@, self.map@)) by {
                assert forall|o: int, i: int|
                    0 <= o < MEMORIES && self.registry@[o] is Some && 0 <= i < self.registry@[o]->Some_0.pages.len() implies self.map@.normal(
                    #[trigger] self.registry@[o]->Some_0.pages[i],
                ) by {
                    if o != obj || i < r.pages.len() {
                        assert(all[o]->Some_0.pages[i] == self.registry@[o]->Some_0.pages[i]);
                    } else {
                        assert(taken.pages[i] == self.copy@[i - r.pages.len()]);
                    }
                }
            }
            let b = cleared(k, c.own(), r.cookie);
            assert(self.registry@ =~= b.all.update(obj as int, Some(taken)));
            assert(added(b, self.known(), obj as int, taken));
        }
        match step {
            ListStep::More { next } => {
                c.stage = Stage::ToList { obj, list: next };
                Action::Again
            },
            _ => {
                let _out1 = self.step(Event::Publish { core: c.core, obj });
                let ghost y = self.table->Some_0@;
                let _out2 = self.step(Event::Unpin { core: c.core, obj });
                proof {
                    new_memory_is_live(s, self.registry@, c.core, c.own(), obj, _out1, y, _out2, self.table->Some_0@);
                }
                self.answer(c, TEE_SUCCESS)
            },
        }
    }

    fn open_answer(&mut self, c: &mut Call, ret: u32) -> (a: Action)
        requires
            old(c).stage == (Stage::ToAnswer { ret }),
            old(self).stands(*old(c), old(c).moved@),
        ensures
            final(self).sound(),
            final(c).same(*old(c)),
            a.fits(final(self).window.shown()),
            old(self).window.changes() <= final(self).window.changes() <= old(self).window.changes() + 1,
            !(a is Return),
            final(self).awaits(*final(c), a),
            final(self).steps_left(*final(c)) < old(self).steps_left(*old(c)),
    {
        let _open = self.window.open(c.place.page, true, &self.map);
        assert(_open);
        let words = answer(&c.header, ret);
        self.copy[0] = words[0];
        self.copy[1] = words[1];
        self.copy[2] = words[2];
        c.stage = Stage::Answer;
        proof {
            assert(self.copy@.take(ANSWER_WORDS as int) =~= answer_words(c.moved@[0].words(), ret));
            assert(high(pair(low(c.header@[2]), ret)) == ret);
        }
        Action::Write { offset: c.place.offset + 8, words: ANSWER_WORDS }
    }
}

/// The glue touches only `copy`, and only the answer is taken from there.
proof fn action_was_done(a: Adapter, b: Adapter, c: Call, d: Call, action: Action)
    requires
        a.awaits(c, action),
        b == (Adapter { copy: b.copy, ..a }),
        d == (Call { moved: d.moved, ..c }),
        match action {
            Action::Return(_) => false,
            Action::Again => b.copy == a.copy && d.moved@ == c.moved@,
            Action::Read { offset, words } => d.moved@ == c.moved@.push(
                Moved::Read { page: a.window.shown()->Some_0.page, offset: offset as int, words: b.copy@.take(words as int) },
            ),
            Action::Write { offset, words } => b.copy == a.copy && d.moved@ == c.moved@.push(
                Moved::Write { page: a.window.shown()->Some_0.page, offset: offset as int, words: b.copy@.take(words as int) },
            ),
        },
    ensures
        b.has_done(d),
        b.sound() == a.sound(),
        b.steps_left(d) == a.steps_left(c),
{
    if !(action is Again) {
        assert(d.moved@.drop_last() =~= c.moved@);
    }
}

proof fn forgotten_keeps_normal(all: All, o: int, ram: Ram)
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
