//! The steps: `enter` for an SMC of Linux, `trap` for S-EL0. Both end in `leave`, or in a short answer without a TA.
//!
//! What they do is in `step`. The thread keeps its call in `Adapter::waiting`, so any core can go on with it.
use crate::asks::*;
use crate::config::*;
use crate::machine::*;
use crate::message::{Request as Message, *};
#[cfg(verus_only)]
use crate::outcome::*;
use crate::outcome::{Known, Moved, Past};
#[cfg(verus_only)]
use crate::ram::ADDRESSES;
use crate::registry::*;
use crate::smc::*;
use crate::step::*;
#[cfg(verus_only)]
use crate::turn::*;
#[cfg(verus_only)]
use verusty_calls::calls::{kind_at, lists_are, params_ready, Calls, Param, Stage, Work};
use verusty_calls::calls::{Reply, Request, Todo, PARAMS};
#[cfg(verus_only)]
use verusty_calls::calls::{INSTANCE, OBJECTS};
#[cfg(verus_only)]
use verusty_calls::rules::*;
#[cfg(verus_only)]
use verusty_core::invariant::{inv, placed};
#[cfg(verus_only)]
use verusty_core::model::{index_of, number, Phase, Run, State, Thread};
use verusty_core::model::{Answer, Event, Kind, Out, Reason, Refusal};
use verusty_space::hardware::{Done, Hardware};
use verusty_space::spaces::PageList;
#[cfg(verus_only)]
use verusty_space::spaces::{flushed_after_removal, free_pages_are_clear, grows};
#[cfg(verus_only)]
use verusty_space::spaces::{Spaces, World, SPACES};
#[cfg(verus_only)]
use verusty_space::user::is_user;
use verusty_space::user::{Frame, Trap};
use vstd::prelude::*;

verus! {

/// The pages of one registration, for the spaces.
pub struct PagesOf<'a> {
    registry: &'a Registry,
    obj: usize,
}

impl<'a> PageList for PagesOf<'a> {
    closed spec fn pages(&self) -> Seq<u64> {
        self.registry@[self.obj as int]->0.pages
    }

    closed spec fn good(&self) -> bool {
        &&& self.registry.wf()
        &&& self.obj < MEMORIES
        &&& self.registry@[self.obj as int] is Some
        &&& forall|i: int| 0 <= i < self.pages().len() ==> #[trigger] self.pages()[i] % PAGE == 0 && self.pages()[i] < ADDRESSES
    }

    fn page(&self, i: u64) -> (r: u64) {
        self.registry.page(self.obj, i)
    }
}

/// The pages behind each parameter.
fn lists_of<'a>(registry: &'a Registry, objs: &[Option<usize>; PARAMS], k: Ghost<Known>, q: Ghost<Request>) -> (r: [Option<PagesOf<'a>>; PARAMS])
    requires
        registry.wf(),
        k@.all == registry@,
        k@.sound(),
        objs_of(q@, objs@),
        memories_are_there(k@, q@),
    ensures
        lists_are(q@, pages_of(k@, q@), r@),
{
    let r = [
        list_of(registry, objs, 0, k, q),
        list_of(registry, objs, 1, k, q),
        list_of(registry, objs, 2, k, q),
        list_of(registry, objs, 3, k, q),
    ];
    assert(q@.param(0) is Memory ==> r@[0] is Some);
    r
}

fn list_of<'a>(registry: &'a Registry, objs: &[Option<usize>; PARAMS], i: usize, k: Ghost<Known>, q: Ghost<Request>) -> (r: Option<PagesOf<'a>>)
    requires
        registry.wf(),
        k@.all == registry@,
        k@.sound(),
        objs_of(q@, objs@),
        memories_are_there(k@, q@),
        i < PARAMS,
    ensures
        q@.param(i as int) is Memory ==> (r matches Some(l) && l.good() && l.pages() == pages_of(k@, q@)[i as int]),
{
    assert(objs@[i as int] == match q@.param(i as int) {
        Param::Memory { obj, .. } => Some(obj),
        _ => None,
    });
    match objs[i] {
        Some(obj) => {
            let r = PagesOf { registry, obj };
            assert forall|n: int| 0 <= n < r.pages().len() implies #[trigger] r.pages()[n] % PAGE == 0 && r.pages()[n] < ADDRESSES by {
                assert(k@.ram.normal(k@.all[obj as int]->Some_0.pages[n]));
            }
            Some(r)
        },
        None => None,
    }
}

pub open spec fn memories_are_there(k: Known, q: Request) -> bool {
    forall|i: int| 0 <= i < PARAMS ==> (#[trigger] q.param(i) matches Param::Memory { obj, .. } ==> obj < MEMORIES && k.all[obj as int] is Some)
}

/// What a call finds out before it needs a thread.
struct Found {
    own: Option<(usize, u32)>,
    place: Place,
}

// ---- Where a thread is before it leaves the kernel

/// What `step::between_steps` says of registrations.
pub open spec fn memory_fits(a: Kernel) -> bool {
    &&& a.known.sound() && a.known.all.len() == MEMORIES
    &&& forall|o: int| 0 <= o < MEMORIES ==> match #[trigger] a.known.all[o] {
        Some(m) => a.threads.objs[o].phase == Phase::Live && m.handle == number(o, a.threads.objs[o].serial),
        None => a.threads.objs[o].phase == Phase::Free,
    }
}

/// The message lies in one page of normal memory, and we have a copy of all that counts.
pub open spec fn has_message(a: Kernel, p: Pending) -> bool {
    &&& a.known.ram.normal(p.place.page) && p.place.offset % 8 == 0 && p.place.offset + p.place.room <= PAGE
    &&& p.copied.len() == copy_words(p.place.room as int)
    &&& 32 <= p.place.room
    &&& high(p.copied[3]) <= USED_PARAMS
    &&& message_size(high(p.copied[3])) <= p.place.room
}

pub open spec fn has_room_for_rpc(p: Pending) -> bool {
    message_size(high(p.copied[3])) + message_size(RPC_PARAMS) <= p.place.room
}

pub open spec fn stage_is(stage: Stage, todo: Todo) -> bool {
    match todo {
        Todo::Run { space } => space < SPACES && (stage matches Stage::Inside { stopped, .. } && stopped is None),
        Todo::Interrupted => stage matches Stage::Inside { stopped, .. } && stopped is Some,
        Todo::Wait => !(stage is Inside),
        Todo::Wake { thread } => thread < THREADS && !(stage is Inside),
        Todo::Finish(_) => false,
    }
}

/// The calls are done with thread `u` for now, and `todo` is what they said. `q` is what it was asked.
pub open spec fn may_leave(b: Kernel, core: usize, u: usize, p: Pending, q: Request, todo: Todo) -> bool {
    let s = b.threads;
    &&& b.known.started && memory_fits(b)
    &&& inv(s) && fits(s, b.calls)
    &&& core < CORES && u < THREADS && s.cores[core as int] == Some(u)
    &&& b.pending.len() == THREADS
    &&& forall|v: int| 0 <= v < THREADS && v != u ==> #[trigger] call_fits(b, v)
    &&& has_message(b, p)
    &&& memories_are_there(b.known, q)
    &&& forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] s.threads[u as int].pins[o] <==> p.own == Some(o) || names_memory(q, o))
    &&& if todo is Finish {
        b.calls.work[u as int] is None
    } else {
        &&& has_room_for_rpc(p)
        &&& b.calls.work[u as int] matches Some(w) && w.request == q && stage_is(w.stage, todo) && forall|i: int|
            0 <= i < PARAMS ==> (#[trigger] q.param(i) matches Param::Memory { obj, .. } ==> b.known.all[obj as int] matches Some(m) && m.pages == w.pages[i])
    }
}

/// A step of the calls for `u`, from `s` to `b`, keeps what the adapter knows of the others.
pub(crate) proof fn others_stay(a: Kernel, s: State, b: Kernel, u: int)
    requires
        fits(s, a.calls),
        fits(b.threads, b.calls),
        a.known.all.len() == MEMORIES,
        memory_fits(a),
        b.known == a.known,
        b.pending == a.pending,
        s.objs == a.threads.objs,
        s.threads.len() == a.threads.threads.len(),
        0 <= u < THREADS,
        only_its_own(s, a.calls, b.threads, b.calls, u),
        forall|v: int| 0 <= v < THREADS && v != u ==> #[trigger] call_fits(a, v) && s.threads[v] == a.threads.threads[v],
    ensures
        memory_fits(b),
        forall|v: int| 0 <= v < THREADS && v != u ==> #[trigger] call_fits(b, v),
{
    assert forall|v: int| 0 <= v < THREADS && v != u implies #[trigger] call_fits(b, v) by {
        assert(call_fits(a, v));
        assert(same_or_told(a.calls, b.calls, v));
        assert(s.threads[v].run == b.threads.threads[v].run);
        assert forall|o: int| 0 <= o < MEMORIES implies #[trigger] b.threads.threads[v].pins[o] == a.threads.threads[v].pins[o] by {
            assert(s.threads[v].pins[o] == b.threads.threads[v].pins[o]);
        }
    }
    assert forall|o: int| 0 <= o < MEMORIES implies match #[trigger] b.known.all[o] {
        Some(m) => b.threads.objs[o].phase == Phase::Live && m.handle == number(o, b.threads.objs[o].serial),
        None => b.threads.objs[o].phase == Phase::Free,
    } by {
        assert(s.objs[o] == b.threads.objs[o]);
    }
}

/// `todo` and the stage of the thread say the same, after each of the three steps.
pub(crate) proof fn beginning_has_stage(t: State, v: Calls, u: int, q: Request, pages: Seq<Seq<u64>>, can_wait: bool, todo: Todo, f: Frame, z: State, y: Calls)
    requires
        begins(t, v, u, q, pages, can_wait, todo, f, z, y),
        0 <= u < v.work.len(),
    ensures
        stage_agrees(y, u, q, pages, todo),
        !can_wait ==> todo is Finish,
{
}

pub open spec fn stage_agrees(y: Calls, u: int, q: Request, pages: Seq<Seq<u64>>, todo: Todo) -> bool {
    if todo is Finish { y.work[u] is None } else { y.work[u] matches Some(w) && w.request == q && w.pages == pages && stage_is(w.stage, todo) }
}

proof fn going_on_has_stage(t: State, v: Calls, u: int, todo: Todo, f: Frame, z: State, y: Calls)
    requires
        goes_on(t, v, u, todo, f, z, y),
        fits(t, v),
        0 <= u < THREADS,
        v.work[u] is Some,
    ensures
        stage_agrees(y, u, v.work[u]->0.request, v.work[u]->0.pages, todo),
{
    assert(thread_fits(t, v, u));
    if v.work[u]->0.stage is Waits {
        let w = v.work[u]->0;
        beginning_has_stage(t, v.at(u, None), u, w.request, w.pages, true, todo, f, z, y);
    }
}

proof fn trap_has_stage(t: State, v: Calls, u: int, trap: Trap, f: Frame, todo: Todo, g: Frame, z: State, y: Calls, done: Seq<Done>)
    requires
        traps(t, v, u, trap, f, todo, g, z, y, done),
        0 <= u < v.work.len(),
        v.work[u] is Some,
    ensures
        stage_agrees(y, u, v.work[u]->0.request, v.work[u]->0.pages, todo),
{
}

/// Nothing happened in the spaces.
pub(crate) proof fn quiet_log(w: World, log: Seq<Done>)
    ensures
        log.is_prefix_of(log),
        flushed_after_removal(w, w, log.skip(log.len() as int)),
        moves_nothing(added_log(log, log)),
{
    assert forall|s: int| 0 <= s < SPACES implies #[trigger] grows(w, w, s) by {}
}

/// `a` with other registrations, none of which a call uses.
pub(crate) proof fn quiet_step_fits(a: Kernel, z: Kernel)
    requires
        between_steps(a),
        z.calls == a.calls,
        z.pending == a.pending,
        z.known.ram == a.known.ram,
        z.threads == (State { objs: z.threads.objs, ..a.threads }),
        inv(z.threads),
        is_sized(z.threads),
        forall|o: int| MEMORIES <= o < OBJECTS ==> #[trigger] z.threads.objs[o] == a.threads.objs[o],
        memory_fits(z),
        forall|o: int| 0 <= o < MEMORIES && #[trigger] is_pinned(a.threads, o) ==> z.known.all[o] == a.known.all[o],
    ensures
        between_steps(z),
{
    assert forall|u: int| 0 <= u < THREADS && #[trigger] a.calls.work[u] is Some implies z.threads.threads[u].run != Run::Free by {
        assert(call_fits(a, u));
    }
    assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] z.threads.objs[o]).kind == a.threads.objs[o].kind by {
        assert(z.threads.objs[o].kind == kind_at(o) && a.threads.objs[o].kind == kind_at(o));
    }
    transport_keeps_fits(a.threads, z.threads, a.calls);
    assert forall|u: int| 0 <= u < THREADS implies #[trigger] call_fits(z, u) by {
        assert(call_fits(a, u));
        assert(thread_fits(a.threads, a.calls, u));
        if let Some(w) = a.calls.work[u] {
            assert forall|i: int| 0 <= i < PARAMS implies (#[trigger] w.request.param(i) matches Param::Memory { obj, .. } ==> z.known.all[obj as int]
                matches Some(m) && m.pages == w.pages[i]) by {
                if let Param::Memory { obj, .. } = w.request.param(i) {
                    assert(a.threads.threads[u].pins[obj as int]);
                    assert(is_pinned(a.threads, obj as int));
                }
            }
        }
    }
}

/// Between two steps the entries are settled, as `turn` wants it.
pub(crate) proof fn entries_are_settled(a: Kernel)
    requires
        between_steps(a),
    ensures
        is_sized(a.threads),
        forall|o: int| 0 <= o < MEMORIES ==> #[trigger] settled_entry(a.threads, a.known.all, o),
        memory_fits(a),
        forall|u: int| 0 <= u < THREADS && (#[trigger] a.threads.threads[u]).run == Run::Free ==> a.threads.threads[u].pins == no_pins() && a.calls.work[u] is None,
{
    assert forall|o: int| 0 <= o < MEMORIES implies #[trigger] settled_entry(a.threads, a.known.all, o) by {
        assert(a.known.all[o] matches Some(m) ==> m.complete());
    }
    assert forall|u: int| 0 <= u < THREADS && (#[trigger] a.threads.threads[u]).run == Run::Free implies a.threads.threads[u].pins == no_pins()
        && a.calls.work[u] is None by {
        assert(call_fits(a, u));
        assert forall|o: int| 0 <= o < OBJECTS implies !#[trigger] a.threads.threads[u].pins[o] by {
            assert(!a.threads.holds(u, o));
        }
        assert(a.threads.threads[u].pins =~= no_pins());
    }
}

/// The first thing that a call moves.
pub open spec fn message_read(p: Place, copy: Seq<u64>) -> Moved {
    Moved::Read { page: p.page, offset: p.offset as int, words: copy.take(copy_words(p.room as int)) }
}

fn first_words(copy: &[u64; PAGE_WORDS]) -> (r: [u64; COPY_WORDS])
    ensures
        r@ == copy@.take(COPY_WORDS as int),
{
    let mut r = [0u64; COPY_WORDS];
    let mut i: usize = 0;
    while i < COPY_WORDS
        invariant
            i <= COPY_WORDS,
            forall|j: int| 0 <= j < i ==> r@[j] == copy@[j],
        decreases COPY_WORDS - i,
    {
        r[i] = copy[i];
        i += 1;
    }
    assert(r@ =~= copy@.take(COPY_WORDS as int));
    r
}

fn four(w0: u32) -> (r: Next)
    ensures
        r matches Next::Return(w) && w@ == code(w0),
{
    let r = [w0, 0, 0, 0];
    assert(r@ =~= code(w0));
    Next::Return(r)
}

impl Adapter {
    /// A yielding SMC. Whatever the registers hold, and on whatever core.
    pub fn enter<G: Glue, H: Hardware>(&mut self, core: usize, x: [u64; 8], frame: &mut Frame, glue: &mut G, hw: &mut H) -> (r: Next)
        requires
            old(self).ready(old(hw)),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).ready(final(hw)),
            enters(
                old(self).kernel(),
                core,
                x,
                *final(frame),
                final(self).kernel(),
                since(old(glue).past(), final(glue).past()),
                r,
                final(self).tables(),
            ),
            step_keeps(old(self).kernel(), final(self).kernel(), core, r, *final(frame), old(hw).log(), final(hw).log()),
            moves_nothing(added_log(old(hw).log(), final(hw).log())),
            goes_on_from(old(glue).past(), final(glue).past()),
            synced(old(glue).past(), final(glue).past()),
            in_step(old(glue).past(), final(glue).past(), old(self).window_spec().changes(), final(self).window_spec().changes()),
    {
        let ghost a = *self;
        let ghost k = self.kernel();
        proof {
            nothing_moves(glue.past(), self.window.changes());
            assert(since(glue.past(), glue.past()) =~= Seq::empty());
            quiet_log(k.calls.world, hw.log());
        }
        let function = low_half(x[0]);
        if self.table.is_none() || function != CALL_WITH_ARG && function != CALL_WITH_RPC_ARG && function != CALL_WITH_REGD_ARG && function != RETURN_FROM_RPC {
            return four(RETURN_UNKNOWN_FUNCTION);
        }
        if function == RETURN_FROM_RPC {
            return self.resume(core, low_half(x[3]), frame, glue, hw);
        }
        let found = match self.locate(function, x) {
            Some(found) => found,
            None => return four(RETURN_EBADADDR),
        };
        proof {
            entries_are_settled(k);
        }
        let out = self.event(Event::Enter { core });
        proof {
            call_begins(a.threads(), k.known.all, core, out, self.threads());
        }
        let thread = match out {
            Out::Started { thread } => thread,
            Out::Refused(Refusal::NoThread) => {
                proof {
                    self.is_as_before(a);
                }
                return four(RETURN_ETHREAD_LIMIT);
            },
            _ => {
                proof {
                    self.is_as_before(a);
                }
                return four(RETURN_EBUSY);
            },
        };
        self.running[core] = thread;
        self.serve(Ghost(a), core, thread, x, found, function != CALL_WITH_ARG, frame, glue, hw)
    }

    /// The contract of `enter`, from `a` on.
    pub open(crate) spec fn entered(
        &self,
        a: Adapter,
        core: usize,
        x: [u64; 8],
        f: Frame,
        start: Past,
        now: Past,
        r: Next,
        before: Seq<Done>,
        log: Seq<Done>,
    ) -> bool {
        &&& self.whole() && self.table is Some && between_steps(self.kernel()) && free_pages_are_clear(self.kernel().calls.world, log)
        &&& enters(a.kernel(), core, x, f, self.kernel(), since(start, now), r, self.tables())
        &&& step_keeps(a.kernel(), self.kernel(), core, r, f, before, log)
        &&& moves_nothing(added_log(before, log))
        &&& goes_on_from(start, now)
        &&& synced(start, now)
        &&& in_step(start, now, a.window.changes(), self.window.changes())
    }

    /// An event was refused.
    pub(crate) proof fn is_as_before(&self, a: Adapter)
        requires
            a.whole(),
            a.table is Some,
            self.table matches Some(t) && t.wf(),
            *self == (Adapter { table: self.table, ..a }),
            self.threads() == a.threads(),
        ensures
            self.whole(),
            self.kernel() == a.kernel(),
    {
        assert(self.kernel().pending =~= a.kernel().pending);
        self.fits_as(a);
    }

    /// The same calls and the same that is kept of them.
    pub(crate) proof fn fits_as(&self, a: Adapter)
        requires
            self.waiting == a.waiting,
            self.tas == a.tas,
        ensures
            forall|u: int| 0 <= u < THREADS && a.objs_fit(u) ==> #[trigger] self.objs_fit(u),
            self.kernel().pending == a.kernel().pending,
    {
        assert forall|u: int| 0 <= u < THREADS && a.objs_fit(u) implies #[trigger] self.objs_fit(u) by {}
        assert(self.kernel().pending =~= a.kernel().pending);
    }

    /// The registration that holds the message, and the place of the message. None if there is no normal memory that we
    /// may use.
    fn locate(&self, function: u32, x: [u64; 8]) -> (r: Option<Found>)
        requires
            self.whole(),
            self.table is Some,
            between_steps(self.kernel()),
            function == low(x[0]),
            takes_message(function),
        ensures
            match r {
                None => message_place(self.known(), x) is None,
                Some(f) => {
                    &&& message_place(self.known(), x) == Some(f.place)
                    &&& own_memory(self.known(), x) == match f.own {
                        Some((o, _)) => Some(o as int),
                        None => None,
                    }
                    &&& f.own matches Some((o, handle)) ==> o < MEMORIES && (self.registry@[o as int] matches Some(m) && m.handle == handle)
                    &&& self.map@.normal(f.place.page)
                    &&& f.place.offset % 8 == 0
                    &&& 32 <= f.place.room
                    &&& f.place.offset + f.place.room <= PAGE
                },
            },
    {
        let address = join(low_half(x[2]), low_half(x[1]));
        if function == CALL_WITH_REGD_ARG {
            match self.registry.find(address) {
                None => {
                    assert(forall|o: int| !has_cookie(self.registry@, o, address));
                    None
                },
                Some((o, handle)) => {
                    proof {
                        cookie_names_one(self.registry@, o as int, address);
                    }
                    assert(self.known().all[o as int] matches Some(m) && m.complete());
                    match self.registry.locate(o, low_half(x[3])) {
                        None => None,
                        Some(place) => {
                            proof {
                                place_is_good(self.known(), o as int, low(x[3]));
                            }
                            Some(Found { own: Some((o, handle)), place })
                        },
                    }
                },
            }
        } else if self.map.is_normal(address) {
            Some(Found { own: None, place: Place { page: address, offset: 0, room: PAGE as usize } })
        } else {
            None
        }
    }

    /// Thread `thread` has begun on `core`. Its message lies in the place that `locate` found.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    fn serve<G: Glue, H: Hardware>(
        &mut self,
        a: Ghost<Adapter>,
        core: usize,
        thread: usize,
        x: [u64; 8],
        found: Found,
        rpc: bool,
        frame: &mut Frame,
        glue: &mut G,
        hw: &mut H,
    ) -> (r: Next)
        requires
            a@.ready(old(hw)),
            old(self).serves(a@, core, thread, no_pins(), None),
            *old(self) == (Adapter { table: old(self).table, running: old(self).running, ..a@ }),
            old(self).threads().objs == a@.threads().objs,
            takes_message(low(x[0])),
            rpc == (low(x[0]) != CALL_WITH_ARG),
            message_place(a@.known(), x) == Some(found.place),
            own_memory(a@.known(), x) == match found.own {
                Some((o, _)) => Some(o as int),
                None => None,
            },
            found.own matches Some((o, handle)) ==> o < MEMORIES && (a@.registry@[o as int] matches Some(m) && m.handle == handle),
            a@.map@.normal(found.place.page),
            found.place.offset % 8 == 0,
            32 <= found.place.room,
            found.place.offset + found.place.room <= PAGE,
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).entered(a@, core, x, *final(frame), old(glue).past(), final(glue).past(), r, old(hw).log(), final(hw).log()),
    {
        hide(synced);
        hide(in_step);
        hide(settles);
        hide(asks);
        hide(enters);
        hide(fits);
        hide(call_fits);
        hide(step_keeps);
        let ghost k = a@.kernel();
        let ghost base = a@.threads();
        let place = found.place;
        let own = self.take_message(a, core, Ghost(thread), &found, glue);
        let ghost me = index(own);
        let ghost first = message_read(place, self.copy@);
        let ghost w = first.words();
        let ghost past1 = glue.past();
        let ghost changes1 = self.window.changes();
        let ghost changes0 = a@.window.changes();
        let ghost past0 = old(glue).past();
        let header = [self.copy[0], self.copy[1], self.copy[2], self.copy[3]];
        let request = self.allow(read_message(&self.copy, place.room, rpc));
        proof {
            only_the_copy_counts(self.copy@, w, place.room as int, rpc);
            assert(request == request_of(k.known, x, seq![first]));
            assert(header@ =~= w.take(4));
            nothing_moves(past1, changes1);
        }
        let ghost mut lists = Seq::<Moved>::empty();
        let ret = match request {
            Message::Refuse { code } => {
                return self.refuse(
                    a,
                    core,
                    Ghost(thread),
                    Ghost(x),
                    Ghost(place),
                    own,
                    code,
                    Ghost(first),
                    Ghost(past0),
                    Ghost(glue.past()),
                    Ghost(*frame),
                    Ghost(hw.log()),
                );
            },
            Message::Answer { ret } => {
                assert(settles(k.known, me, request, lists, self.known(), ret)) by {
                    reveal(settles);
                }
                ret
            },
            Message::Unregister { cookie } => self.unregister(a, core, Ghost(thread), own, cookie),
            Message::Register { cookie, list, offset, size } => {
                proof {
                    registration_is_bounded(w, place.room as int, rpc);
                }
                let (ret, read) = self.register(a, core, Ghost(thread), own, cookie, list, offset, size, glue);
                proof {
                    lists = read@;
                }
                ret
            },
            Message::ForTa => {
                let copied = first_words(&self.copy);
                assert(w =~= copied@.take(w.len() as int));
                match read_asked(&self.registry, self.ffa, Ghost(k.known), &copied, Ghost(w)) {
                    Err(ret) => ret,
                    Ok(q) => return self.ask(a, core, thread, x, Waiting { place, own, objs: [None; PARAMS], copied }, q, rpc, Ghost(past0), Ghost(first), frame, glue, hw),
                }
            },
        };
        proof {
            moves_add_up(past0, past1, glue.past(), changes0, changes1, self.window.changes(), seq![first], lists);
        }
        self.reply(
            a,
            core,
            Ghost(thread),
            Ghost(x),
            place,
            own,
            &header,
            ret,
            Ghost(first),
            Ghost(lists),
            Ghost(past0),
            Ghost(*frame),
            glue,
            Ghost(hw.log()),
        )
    }

    /// `outcome::allowed` for the code.
    fn allow(&self, q: Message) -> (r: Message)
        ensures
            r == allowed(self.ffa, q),
    {
        let registers = matches!(q, Message::Register { .. } | Message::Unregister { .. });
        if self.ffa && registers { Message::Answer { ret: TEE_ERROR_BAD_PARAMETERS } } else { q }
    }

    /// The message makes no sense as a whole. Nothing is written.
    fn refuse(
        &mut self,
        a: Ghost<Adapter>,
        core: usize,
        thread: Ghost<usize>,
        x: Ghost<[u64; 8]>,
        place: Ghost<Place>,
        own: Option<usize>,
        w0: u32,
        first: Ghost<Moved>,
        start: Ghost<Past>,
        now: Ghost<Past>,
        f: Ghost<Frame>,
        log: Ghost<Seq<Done>>,
    ) -> (r: Next)
        requires
            old(self).serves(a@, core, thread@, only(index(own)), None),
            old(self).known() == a@.known(),
            old(self).threads().objs == a@.threads().objs,
            free_pages_are_clear(a@.tas@.world, log@),
            own matches Some(o) ==> o < MEMORIES,
            takes_message(low(x@[0])),
            message_place(a@.known(), x@) == Some(place@),
            first@ == (Moved::Read { page: place@.page, offset: place@.offset as int, words: first@.words() }),
            first@.words().len() == copy_words(place@.room as int),
            request_of(a@.known(), x@, seq![first@]) == (Message::Refuse { code: w0 }),
            moves(start@, now@, a@.window.changes(), old(self).window.changes(), seq![first@]),
        ensures
            final(self).entered(a@, core, x@, f@, start@, now@, r, log@, log@),
    {
        hide(synced);
        hide(in_step);
        hide(fits);
        hide(call_fits);
        let ghost k = a@.kernel();
        self.finish(a, core, thread, own);
        proof {
            let m = since(start@, now@);
            assert(m =~= seq![first@]);
            quiet_log(k.calls.world, log@);
            assert(has_free_thread(k));
            assert(self.kernel().threads == k.threads);
        }
        four(w0)
    }

    /// The answer to a message that needed no TA, and the end of the call. `lists` was read after the message.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(30)]
    fn reply<G: Glue>(
        &mut self,
        a: Ghost<Adapter>,
        core: usize,
        thread: Ghost<usize>,
        x: Ghost<[u64; 8]>,
        place: Place,
        own: Option<usize>,
        header: &[u64; HEADER_WORDS],
        ret: u32,
        first: Ghost<Moved>,
        lists: Ghost<Seq<Moved>>,
        start: Ghost<Past>,
        f: Ghost<Frame>,
        glue: &mut G,
        log: Ghost<Seq<Done>>,
    ) -> (r: Next)
        requires
            old(self).serves(a@, core, thread@, only(index(own)), None),
            free_pages_are_clear(a@.tas@.world, log@),
            own matches Some(o) ==> o < MEMORIES,
            takes_message(low(x@[0])),
            message_place(a@.known(), x@) == Some(place),
            own_memory(a@.known(), x@) == index(own),
            a@.map@.normal(place.page),
            place.offset % 8 == 0,
            32 <= place.room,
            place.offset + place.room <= PAGE,
            first@ == (Moved::Read { page: place.page, offset: place.offset as int, words: first@.words() }),
            first@.words().len() == copy_words(place.room as int),
            header@ == first@.words().take(4),
            ({
                let q = request_of(a@.known(), x@, seq![first@]);
                if q is ForTa {
                    asks(a@.known(), first@.words(), Asked::Answer { ret }) && lists@.len() == 0 && old(self).known() == a@.known()
                } else {
                    settles_or_busy(a@.kernel(), index(own), q, lists@, old(self).known(), ret)
                }
            }),
            request_of(a@.known(), x@, seq![first@]) is ForTa || is_busy(a@.kernel(), index(own), request_of(a@.known(), x@, seq![first@])) ==> old(self).threads().objs
                == a@.threads().objs,
            moves(start@, old(glue).past(), a@.window.changes(), old(self).window.changes(), seq![first@] + lists@),
        ensures
            final(self).entered(a@, core, x@, f@, start@, final(glue).past(), r, log@, log@),
    {
        hide(synced);
        hide(in_step);
        hide(settles_or_busy);
        hide(is_busy);
        hide(asks);
        hide(enters);
        hide(fits);
        hide(call_fits);
        hide(pages_are_normal);
        let ghost k = a@.kernel();
        let ghost w = first@.words();
        let ghost past = glue.past();
        let ghost changes = self.window.changes();
        let words = answer(header, ret);
        self.copy[0] = words[0];
        self.copy[1] = words[1];
        self.copy[2] = words[2];
        assert(self.copy@.take(ANSWER_WORDS as int) =~= answer_words(w, ret));
        self.put(place.page, place.offset + 8, ANSWER_WORDS, glue);
        let ghost last = Moved::Write { page: place.page, offset: place.offset + 8, words: answer_words(w, ret) };
        proof {
            moves_add_up(start@, past, glue.past(), a@.window.changes(), changes, self.window.changes(), seq![first@] + lists@, seq![last]);
            let q = request_of(k.known, x@, seq![first@]);
            if !(q is ForTa) {
                pinned_memory_is_kept(k, index(own), q, lists@, self.known(), ret);
            }
        }
        self.finish(a, core, thread, own);
        proof {
            assert(since(start@, glue.past()) =~= seq![first@] + lists@ + seq![last]);
            let z = self.kernel();
            let q = request_of(k.known, x@, seq![first@]);
            if q is ForTa || is_busy(k, index(own), q) {
                assert(old(self).known() == k.known) by {
                    reveal(settles_or_busy);
                }
                assert(z.threads == k.threads);
                assert(z == k);
            }
            simple_call_is_done(k, core, x@, f@, self.kernel(), first@, lists@, last, ret, self.tables());
            quiet_log(k.calls.world, log@);
            assert(z.threads.objs[INSTANCE as int] == k.threads.objs[INSTANCE as int]);
        }
        four(RETURN_OK)
    }

    /// Pins the memory in which the message lies, and copies the message.
    fn take_message<G: Glue>(&mut self, a: Ghost<Adapter>, core: usize, thread: Ghost<usize>, found: &Found, glue: &mut G) -> (own: Option<usize>)
        requires
            old(self).serves(a@, core, thread@, no_pins(), None),
            *old(self) == (Adapter { table: old(self).table, running: old(self).running, ..a@ }),
            found.own matches Some((o, handle)) ==> o < MEMORIES && (a@.registry@[o as int] matches Some(m) && m.handle == handle),
            a@.map@.normal(found.place.page),
            found.place.offset % 8 == 0,
            32 <= found.place.room,
            found.place.offset + found.place.room <= PAGE,
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            own == match found.own {
                Some((o, _)) => Some(o),
                None => None,
            },
            *final(self) == (Adapter { table: final(self).table, window: final(self).window, copy: final(self).copy, ..*old(self) }),
            final(self).serves(a@, core, thread@, only(index(own)), None),
            final(self).threads().objs == old(self).threads().objs,
            moves(
                old(glue).past(),
                final(glue).past(),
                old(self).window.changes(),
                final(self).window.changes(),
                seq![message_read(found.place, final(self).copy@)],
            ),
    {
        let ghost k = a@.kernel();
        let ghost base = a@.threads();
        let place = found.place;
        let own = match found.own {
            None => None,
            Some((o, handle)) => {
                let ghost s = self.threads();
                let _out = self.event(Event::Pin { core, kind: Kind::Memory, handle });
                proof {
                    memory_is_pinned(base, s, k.known.all, core, thread@, no_pins(), o as int, handle, _out, self.threads());
                }
                Some(o)
            },
        };
        let ghost me = index(own);
        proof {
            if let Some(o) = me {
                assert(no_pins().update(o, true) =~= only(me));
            } else {
                assert(no_pins() =~= only(me));
            }
        }
        let left = place.room / 8;
        let words = if left < COPY_WORDS { left } else { COPY_WORDS };
        let _read = self.fetch(place.page, place.offset, words, glue);
        assert(_read);
        own
    }

    /// A call that needed no TA is over: nothing is held any more, and the thread is free.
    pub(crate) fn finish(&mut self, a: Ghost<Adapter>, core: usize, t: Ghost<usize>, own: Option<usize>)
        requires
            old(self).serves(a@, core, t@, only(index(own)), None),
            own matches Some(o) ==> o < MEMORIES,
            forall|o: int| 0 <= o < MEMORIES && #[trigger] is_pinned(a@.threads(), o) ==> old(self).registry@[o] == a@.registry@[o],
        ensures
            *final(self) == (Adapter { table: final(self).table, ..*old(self) }),
            final(self).table is Some,
            final(self).whole(),
            between_steps(final(self).kernel()),
            final(self).kernel() == (Kernel { known: old(self).known(), threads: State { objs: old(self).threads().objs, ..a@.threads() }, ..a@.kernel() }),
            forall|o: int| MEMORIES <= o < OBJECTS ==> #[trigger] final(self).threads().objs[o] == a@.threads().objs[o],
    {
        let ghost all = self.registry@;
        let ghost base = a@.threads();
        let ghost mut pins = only(index(own));
        proof {
            entries_are_settled(a@.kernel());
        }
        if let Some(obj) = own {
            let ghost s = self.threads();
            let _out = self.event(Event::Unpin { core, obj });
            proof {
                memory_is_unpinned(base, s, all, core, t@, pins, obj, _out, self.threads());
                pins = pins.update(obj as int, false);
            }
        }
        let ghost s = self.threads();
        assert(busy(base, s, all, core, t@, pins, None));
        let _out = self.event(Event::Exit { core });
        proof {
            call_ends(base, s, all, core, t@, pins, _out, self.threads());
            self.registry.registry_is_sound();
            let z = self.kernel();
            self.fits_as(a@);
            assert(self.known() == old(self).known());
            assert forall|o: int| 0 <= o < MEMORIES implies match #[trigger] z.known.all[o] {
                Some(m) => m.complete() && z.threads.objs[o].phase == Phase::Live && m.handle == number(o, z.threads.objs[o].serial),
                None => z.threads.objs[o].phase == Phase::Free,
            } by {
                assert(settled_entry(self.threads(), self.registry@, o));
            }
            assert forall|o: int| MEMORIES <= o < OBJECTS implies #[trigger] z.threads.objs[o] == base.objs[o] by {
                assert(!pins[o]);
            }
            quiet_step_fits(a@.kernel(), z);
            assert forall|u: int| 0 <= u < THREADS implies #[trigger] self.objs_fit(u) by {
                assert(a@.objs_fit(u));
            }
        }
    }

    /// The memory of all parameters, each once.
    fn pin_all(&mut self, a: Ghost<Adapter>, core: usize, thread: Ghost<usize>, w: &Waiting, q: Ghost<Request>)
        requires
            old(self).serves(a@, core, thread@, only(index(w.own)), None),
            *old(self) == (Adapter { table: old(self).table, running: old(self).running, copy: old(self).copy, window: old(self).window, ..a@ }),
            old(self).threads().objs == a@.threads().objs,
            w.own matches Some(o) ==> o < MEMORIES,
            objs_of(q@, w.objs@),
            forall|i: int| 0 <= i < PARAMS ==> param_is_inside(a@.known(), #[trigger] q@.param(i)),
        ensures
            *final(self) == (Adapter { table: final(self).table, ..*old(self) }),
            final(self).threads().objs == a@.threads().objs,
            final(self).serves(
                a@,
                core,
                thread@,
                Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (w@.own == Some(o) || names_memory(q@, o))),
                None,
            ),
    {
        let ghost k = a@.kernel();
        let ghost all = k.known.all;
        let ghost base = a@.threads();
        let ghost q = q@;
        let mut i: usize = 0;
        proof {
            assert(pins_to(index(w.own), w.objs@, 0) =~= only(index(w.own)));
            entries_are_settled(k);
        }
        while i < PARAMS
            invariant
                i <= PARAMS,
                k == a@.kernel(),
                base == a@.threads(),
                all == k.known.all,
                objs_of(q, w.objs@),
                forall|i: int| 0 <= i < PARAMS ==> param_is_inside(a@.known(), #[trigger] q.param(i)),
                *self == (Adapter { table: self.table, ..*old(self) }),
                self.registry == a@.registry,
                self.threads().objs == a@.threads().objs,
                self.serves(a@, core, thread@, pins_to(index(w.own), w.objs@, i as int), None),
            decreases PARAMS - i,
        {
            let ghost pins = pins_to(index(w.own), w.objs@, i as int);
            assert(w.objs@[i as int] == obj_of_spec(q, i as int));
            if let Some(obj) = w.objs[i] {
                assert(param_is_inside(a@.known(), q.param(i as int)));
                let (handle, _, _) = self.registry.about(obj);
                let ghost s = self.threads();
                let _out = self.event(Event::Pin { core, kind: Kind::Memory, handle });
                proof {
                    memory_is_pinned(base, s, all, core, thread@, pins, obj as int, handle, _out, self.threads());
                    assert(pins.update(obj as int, true) =~= pins_to(index(w.own), w.objs@, i + 1));
                }
            } else {
                assert(pins =~= pins_to(index(w.own), w.objs@, i + 1));
            }
            i += 1;
        }
        proof {
            named_objs_are_pinned(q, w.objs@);
            assert forall|o: int| MEMORIES <= o < OBJECTS implies !#[trigger] pins_to(index(w.own), w.objs@, 4)[o] by {}
            assert(pins_to(index(w.own), w.objs@, 4) =~= Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (w@.own == Some(o) || names_memory(q, o))));
        }
    }

    /// A call for a TA. `w` is complete but for the registrations. `first` is the copy of the message.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    fn ask<G: Glue, H: Hardware>(
        &mut self,
        a: Ghost<Adapter>,
        core: usize,
        thread: usize,
        x: [u64; 8],
        w: Waiting,
        q: Request,
        can_wait: bool,
        start: Ghost<Past>,
        first: Ghost<Moved>,
        frame: &mut Frame,
        glue: &mut G,
        hw: &mut H,
    ) -> (r: Next)
        requires
            a@.ready(old(hw)),
            old(self).serves(a@, core, thread, only(index(w.own)), None),
            *old(self) == (Adapter { table: old(self).table, running: old(self).running, copy: old(self).copy, window: old(self).window, ..a@ }),
            old(self).threads().objs == a@.threads().objs,
            takes_message(low(x[0])),
            can_wait == has_rpc_room(x),
            w.own matches Some(o) ==> o < MEMORIES,
            message_place(a@.known(), x) == Some(w.place),
            own_memory(a@.known(), x) == index(w.own),
            a@.map@.normal(w.place.page),
            w.place.offset % 8 == 0,
            32 <= w.place.room,
            w.place.offset + w.place.room <= PAGE,
            first@ == (Moved::Read { page: w.place.page, offset: w.place.offset as int, words: w@.copied }),
            request(w@.copied, w.place.room as int, can_wait) is ForTa,
            form_is_good(w@.copied),
            asks(a@.known(), w@.copied, Asked::Call { request: q, pages: pages_of(a@.known(), q) }),
            forall|i: int| 0 <= i < PARAMS ==> param_is_inside(a@.known(), #[trigger] q.param(i)),
            moves(start@, old(glue).past(), a@.window.changes(), old(self).window.changes(), seq![first@]),
        ensures
            final(self).entered(a@, core, x, *final(frame), start@, final(glue).past(), r, old(hw).log(), final(hw).log()),
    {
        hide(synced);
        hide(in_step);
        hide(asks);
        hide(begins);
        hide(fits);
        hide(call_fits);
        hide(leaves);
        hide(flushed_after_removal);
        let ghost k = a@.kernel();
        let ghost base = a@.threads();
        let ghost pages = pages_of(k.known, q);
        assert(k.calls.work.len() == THREADS) by {
            reveal(fits);
        }
        let w = Waiting { objs: [obj_of(&q, 0), obj_of(&q, 1), obj_of(&q, 2), obj_of(&q, 3)], ..w };
        assert(objs_of(q, w.objs@)) by {
            assert(w.objs@[0] == obj_of_spec(q, 0) && w.objs@[1] == obj_of_spec(q, 1) && w.objs@[2] == obj_of_spec(q, 2) && w.objs@[3] == obj_of_spec(q, 3));
        }
        self.pin_all(a, core, Ghost(thread), &w, Ghost(q));
        proof {
            entries_are_settled(k);
        }
        let ghost s = self.threads();
        let ghost pins = Seq::new(OBJECTS as nat, |o: int| o < MEMORIES && (w@.own == Some(o) || names_memory(q, o)));
        proof {
            assert(starts(k, core, thread as int, pins, s));
            assert forall|u: int| 0 <= u < THREADS && #[trigger] k.calls.work[u] is Some implies s.threads[u].run != Run::Free by {
                assert(call_fits(k, u));
            }
            transport_keeps_fits(base, s, k.calls);
            assert forall|i: int| 0 <= i < PARAMS implies match #[trigger] q.param(i) {
                Param::Memory { obj, offset, size, .. } => obj < MEMORIES && s.threads[thread as int].pins[obj as int] && offset + size <= pages[i].len() * PAGE,
                _ => true,
            } by {
                assert(param_is_inside(k.known, q.param(i)));
            }
        }
        let lists = lists_of(&self.registry, &w.objs, Ghost(k.known), Ghost(q));
        let todo = match &mut self.table {
            Some(t) => self.tas.begin(t, core, thread, q, &lists, Ghost(pages), can_wait, frame, hw),
            None => return four(RETURN_EBUSY),
        };
        self.waiting[thread] = Some(w);
        let ghost b = Kernel { threads: self.threads(), calls: self.tas@, ..k };
        proof {
            beginning_has_stage(s, k.calls, thread as int, q, pages, can_wait, todo, *frame, b.threads, b.calls);
            others_stay(k, s, b, thread as int);
            assert(self.kernel().pending =~= b.pending.update(thread as int, Some(w@)));
            assert(has_message(b, w@));
            assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] b.threads.threads[thread as int].pins[o] <==> w@.own == Some(o) || names_memory(q, o)) by {
                assert(s.threads[thread as int].pins[o] == b.threads.threads[thread as int].pins[o]);
            }
            assert forall|u: int| 0 <= u < THREADS && u != thread implies #[trigger] self.objs_fit(u) by {
                assert(a@.objs_fit(u));
                assert(same_or_told(k.calls, b.calls, u));
            }
        }
        let ghost past = glue.past();
        let ghost changes = self.window.changes();
        let ghost here = *self;
        let r = self.leave(Ghost(b), Ghost(q), core, thread, todo, glue);
        proof {
            let n = since(past, glue.past());
            moves_add_up(start@, past, glue.past(), a@.window.changes(), changes, self.window.changes(), seq![first@], n);
            let m = since(start@, glue.past());
            assert(m =~= seq![first@] + n);
            assert(m[0] == first@);
            assert(m.skip(1) =~= n);
            assert(begins(s, k.calls, thread as int, q, pages, has_rpc_room(x), todo, *frame, b.threads, b.calls));
            assert(new_call(k, core, x, q, pages, *frame, self.kernel(), m, r, self.tables()));
            left_in_order(b, core, w@, todo, self.kernel(), n, r, self.tables());
            call_is_entered(k, core, x, q, pages, *frame, self.kernel(), m, r, self.tables());
        }
        r
    }

    /// Linux resumes a call. Of what it brings, only the ticket counts.
    fn resume<G: Glue, H: Hardware>(&mut self, core: usize, ticket: u32, frame: &mut Frame, glue: &mut G, hw: &mut H) -> (r: Next)
        requires
            old(self).ready(old(hw)),
            old(self).table is Some,
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).ready(final(hw)),
            ({
                let (a, z) = (old(self).kernel(), final(self).kernel());
                let m = since(old(glue).past(), final(glue).past());
                if in_user(a, core) || core >= CORES {
                    r matches Next::Return(w) && w@ == code(RETURN_EBUSY) && z == a && m.len() == 0
                } else if !a.threads.ticket_fits(ticket) {
                    r matches Next::Return(w) && w@ == code(RETURN_ERESUME) && z == a && m.len() == 0
                } else {
                    resumed(a, core, index_of(ticket), *final(frame), z, m, r, final(self).tables())
                }
            }),
            step_keeps(old(self).kernel(), final(self).kernel(), core, r, *final(frame), old(hw).log(), final(hw).log()),
            moves_nothing(added_log(old(hw).log(), final(hw).log())),
            goes_on_from(old(glue).past(), final(glue).past()),
            synced(old(glue).past(), final(glue).past()),
            in_step(old(glue).past(), final(glue).past(), old(self).window.changes(), final(self).window.changes()),
    {
        let ghost a = *self;
        let ghost k = self.kernel();
        proof {
            nothing_moves(glue.past(), self.window.changes());
            assert(since(glue.past(), glue.past()) =~= Seq::empty());
            quiet_log(k.calls.world, hw.log());
        }
        // The core would keep these four from a thread that was interrupted. Nobody looks at them at all.
        let out = self.event(Event::Resume { core, ticket, answer: Answer { a: 0, b: 0, c: 0, d: 0 } });
        let thread = match out {
            Out::Resumed { thread, .. } => thread,
            Out::Refused(Refusal::BadTicket) => {
                proof {
                    self.is_as_before(a);
                }
                return four(RETURN_ERESUME);
            },
            _ => {
                proof {
                    self.is_as_before(a);
                }
                return four(RETURN_EBUSY);
            },
        };
        self.running[core] = thread;
        let ghost s = self.threads();
        let ghost u = thread as int;
        proof {
            assert(u == index_of(ticket));
            assert(call_fits(k, u));
            assert(thread_fits(k.threads, k.calls, u));
            assert(self.objs_fit(u)) by {
                assert(a.objs_fit(u));
            }
            assert forall|v: int| 0 <= v < THREADS && #[trigger] k.calls.work[v] is Some implies s.threads[v].run != Run::Free by {
                assert(call_fits(k, v));
            }
            transport_keeps_fits(k.threads, s, k.calls);
        }
        let ghost work = k.calls.work[u]->0;
        let ghost q = work.request;
        let w = match &self.waiting[thread] {
            Some(w) => w,
            None => return four(RETURN_ERESUME),
        };
        let ghost p = w@;
        assert(memories_are_there(k.known, q)) by {
            pinned_memories_are_there(k, u);
        }
        let lists = lists_of(&self.registry, &w.objs, Ghost(k.known), Ghost(q));
        proof {
            lists_are_kept(k, u, lists@);
        }
        let todo = match &mut self.table {
            Some(t) => self.tas.go_on(t, core, thread, &lists, frame, hw),
            None => return four(RETURN_ERESUME),
        };
        let ghost b = Kernel { threads: self.threads(), calls: self.tas@, ..k };
        proof {
            going_on_has_stage(s, k.calls, u, todo, *frame, b.threads, b.calls);
            self.step_may_leave(a, s, b, core, thread, p, todo);
            assert(s =~= taken_up(k, core, u));
            assert(resumes(k, core, u, *frame, todo, b.threads, b.calls));
        }
        self.leave(Ghost(b), Ghost(q), core, thread, todo, glue)
    }

    /// S-EL0 stopped on this core after `User`. `frame` may hold anything.
    pub fn trap<G: Glue, H: Hardware>(&mut self, core: usize, trap: Trap, frame: &mut Frame, glue: &mut G, hw: &mut H) -> (r: Next)
        requires
            old(self).ready(old(hw)),
            old(self).kernel().known.started,
            in_user(old(self).kernel(), core),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).ready(final(hw)),
            trapped(old(self).kernel(), core, trap, *old(frame), *final(frame), final(self).kernel(), since(old(glue).past(), final(glue).past()),
                added_log(old(hw).log(), final(hw).log()), r, final(self).tables()),
            step_keeps(old(self).kernel(), final(self).kernel(), core, r, *final(frame), old(hw).log(), final(hw).log()),
            goes_on_from(old(glue).past(), final(glue).past()),
            synced(old(glue).past(), final(glue).past()),
            in_step(old(glue).past(), final(glue).past(), old(self).window_spec().changes(), final(self).window_spec().changes()),
    {
        let ghost a = *self;
        let ghost k = self.kernel();
        let thread = self.running[core];
        let ghost u = thread as int;
        let ghost work = k.calls.work[u]->0;
        let ghost q = work.request;
        proof {
            assert(k.threads.cores[core as int] == Some(thread));
            assert(k.threads.threads[u].run == Run::Running(core));
            assert(call_fits(k, u));
            assert(thread_fits(k.threads, k.calls, u));
            assert(self.objs_fit(u));
            pinned_memories_are_there(k, u);
        }
        let w = match &self.waiting[thread] {
            Some(w) => w,
            None => return four(RETURN_EBUSY),
        };
        let ghost p = w@;
        let lists = lists_of(&self.registry, &w.objs, Ghost(k.known), Ghost(q));
        proof {
            lists_are_kept(k, u, lists@);
        }
        let todo = match &mut self.table {
            Some(t) => self.tas.trap(t, core, thread, trap, &lists, frame, hw),
            None => return four(RETURN_EBUSY),
        };
        let ghost b = Kernel { threads: self.threads(), calls: self.tas@, ..k };
        proof {
            trap_has_stage(k.threads, k.calls, u, trap, *old(frame), todo, *frame, b.threads, b.calls, added_log(old(hw).log(), hw.log()));
            self.step_may_leave(a, k.threads, b, core, thread, p, todo);
        }
        self.leave(Ghost(b), Ghost(q), core, thread, todo, glue)
    }

    /// After `go_on` or `trap`: `s` is the table before it.
    proof fn step_may_leave(&self, a: Adapter, s: State, b: Kernel, core: usize, thread: usize, p: Pending, todo: Todo)
        requires
            a.whole(),
            a.table is Some,
            between_steps(a.kernel()),
            thread < THREADS,
            core < CORES,
            a.calls_of(thread as int) is Some,
            a.kernel().pending[thread as int] == Some(p),
            s.cores[core as int] == Some(thread),
            s.objs == a.threads().objs,
            s.threads.len() == THREADS,
            s.threads[thread as int].pins == a.threads().threads[thread as int].pins,
            forall|v: int| 0 <= v < THREADS && v != thread ==> #[trigger] s.threads[v] == a.threads().threads[v],
            forall|c: int| 0 <= c < CORES && c != core ==> #[trigger] s.cores[c] == a.threads().cores[c],
            fits(s, a.tas@),
            inv(b.threads),
            fits(b.threads, b.calls),
            b == (Kernel { threads: self.threads(), calls: self.tas@, ..a.kernel() }),
            only_its_own(s, a.tas@, b.threads, b.calls, thread as int),
            stage_agrees(b.calls, thread as int, a.calls_of(thread as int)->0.request, a.calls_of(thread as int)->0.pages, todo),
            self.waiting == a.waiting,
            self.running@ == a.running@ || self.running@ == a.running@.update(core as int, thread),
            self.running@[core as int] == thread,
            *self == (Adapter { table: self.table, tas: self.tas, running: self.running, ..a }),
            self.table is Some,
        ensures
            may_leave(b, core, thread, p, a.calls_of(thread as int)->0.request, todo),
            self.cores_agree(),
            forall|u: int| 0 <= u < THREADS && u != thread ==> #[trigger] self.objs_fit(u),
            self.kernel() == (Kernel { pending: b.pending.update(thread as int, Some(p)), ..b }),
    {
        let k = a.kernel();
        let u = thread as int;
        let q = a.calls_of(u)->0.request;
        entries_are_settled(k);
        pinned_memories_are_there(k, u);
        assert(call_fits(k, u));
        others_stay(k, s, b, u);
        assert(self.kernel().pending =~= b.pending.update(u, Some(p)));
        assert(self.kernel().pending =~= b.pending);
        assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] b.threads.threads[u].pins[o] <==> p.own == Some(o) || names_memory(q, o)) by {
            assert(s.threads[u].pins[o] == b.threads.threads[u].pins[o]);
            assert(k.threads.threads[u].pins[o] <==> p.own == Some(o) || names_memory(q, o));
        }
        assert forall|v: int| 0 <= v < THREADS && v != u implies #[trigger] self.objs_fit(v) by {
            assert(a.objs_fit(v));
            assert(same_or_told(k.calls, b.calls, v));
        }
    }

    pub open(crate) spec fn calls_of(&self, u: int) -> Option<Work> {
        self.tas@.work[u]
    }

    /// The one place where a thread with a call leaves the kernel, for Linux or for S-EL0. `b` is what is known, but for
    /// what this thread keeps, and `q` what it was asked.
    fn leave<G: Glue>(&mut self, b: Ghost<Kernel>, q: Ghost<Request>, core: usize, thread: usize, todo: Todo, glue: &mut G) -> (r: Next)
        requires
            old(self).parts(),
            old(self).table is Some,
            old(self).cores_agree(),
            thread < THREADS,
            forall|u: int| 0 <= u < THREADS && u != thread ==> #[trigger] old(self).objs_fit(u),
            old(self).waiting@[thread as int] matches Some(w) && objs_of(q@, w.objs@) && (w.own matches Some(o) ==> o < MEMORIES) && may_leave(b@, core, thread, w@, q@, todo)
                && old(self).kernel() == (Kernel { pending: b@.pending.update(thread as int, Some(w@)), ..b@ }),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).whole(),
            final(self).table is Some,
            final(self).tas == old(self).tas,
            between_steps(final(self).kernel()),
            leaves(
                b@,
                core,
                old(self).waiting@[thread as int]->0@,
                todo,
                final(self).kernel(),
                since(old(glue).past(), final(glue).past()),
                r,
                final(self).tables(),
            ),
            moves(
                old(glue).past(),
                final(glue).past(),
                old(self).window.changes(),
                final(self).window.changes(),
                since(old(glue).past(), final(glue).past()),
            ),
    {
        let ghost p = self.waiting@[thread as int]->0@;
        let ghost old_thread = b@.threads.threads[thread as int];
        proof {
            nothing_moves(glue.past(), self.window.changes());
            assert(since(glue.past(), glue.past()) =~= Seq::empty());
            assert(self.objs_fit(thread as int));
        }
        match todo {
            Todo::Run { space } => {
                let ttbr = self.tas.spaces().root(space);
                proof {
                    stopped_fits(b@, self.kernel(), core, thread, p, q@, todo);
                }
                Next::User { ttbr }
            },
            Todo::Interrupted => {
                let ticket = self.suspend(core, Ghost(thread), Reason::Interrupt);
                proof {
                    self.fits_as(*old(self));
                    stopped_fits(b@, self.kernel(), core, thread, p, q@, todo);
                }
                let r = [RETURN_RPC_FOREIGN_INTR, 0, 0, ticket];
                assert(r@ =~= registers(Released::Interrupted, ticket));
                Next::Return(r)
            },
            Todo::Wait => self.ask_linux(b, q, core, thread, todo, false, thread, glue),
            Todo::Wake { thread: other } => self.ask_linux(b, q, core, thread, todo, true, other, glue),
            Todo::Finish(reply) => {
                let ghost past = glue.past();
                let w = match self.waiting[thread] {
                    Some(w) => w,
                    None => return four(RETURN_EBUSY),
                };
                let words = self.fill_reply(&w, &reply);
                self.put(w.place.page, w.place.offset + 8, words, glue);
                assert(since(past, glue.past()) =~= writes(p, Released::Answer { reply }));
                self.end_call(b, q, core, Ghost(thread), &w, Ghost(reply));
                self.waiting[thread] = None;
                proof {
                    assert forall|u: int| 0 <= u < THREADS implies #[trigger] self.kernel().pending[u] == b@.pending.update(thread as int, None)[u] by {
                        assert(old(self).kernel().pending[u] == b@.pending.update(thread as int, Some(p))[u]);
                    }
                    assert(self.kernel().pending =~= b@.pending.update(thread as int, None));
                    assert forall|u: int| 0 <= u < THREADS implies #[trigger] self.objs_fit(u) by {
                        assert(old(self).objs_fit(u));
                    }
                    ended_fits(b@, self.kernel(), core, thread, p, q@, reply);
                }
                four(RETURN_OK)
            },
        }
    }

    /// Leaves the thread as it is, and frees the core.
    fn suspend(&mut self, core: usize, thread: Ghost<usize>, reason: Reason) -> (ticket: u32)
        requires
            old(self).table matches Some(t) && t.wf(),
            core < CORES,
            old(self).threads().cores[core as int] == Some(thread@),
        ensures
            *final(self) == (Adapter { table: final(self).table, ..*old(self) }),
            final(self).table matches Some(t) && t.wf(),
            inv(final(self).threads()),
            final(self).threads() == is_suspended(old(self).threads(), core as int, thread@ as int, reason),
            ticket == number(thread@ as int, old(self).threads().threads[thread@ as int].serial),
    {
        match self.event(Event::Suspend { core, reason }) {
            Out::Suspended { ticket } => ticket,
            _ => 0,
        }
    }

    /// Stops with the message of an RPC: `Wait`, or `Wake` if `send`.
    fn ask_linux<G: Glue>(
        &mut self,
        b: Ghost<Kernel>,
        q: Ghost<Request>,
        core: usize,
        thread: usize,
        todo: Todo,
        send: bool,
        key: usize,
        glue: &mut G,
    ) -> (r: Next)
        requires
            old(self).parts(),
            old(self).table is Some,
            old(self).cores_agree(),
            thread < THREADS,
            forall|u: int| 0 <= u < THREADS ==> #[trigger] old(self).objs_fit(u),
            old(self).waiting@[thread as int] matches Some(w) && may_leave(b@, core, thread, w@, q@, todo) && old(self).kernel() == (Kernel {
                pending: b@.pending.update(thread as int, Some(w@)),
                ..b@
            }),
            todo == if send { Todo::Wake { thread: key } } else { Todo::Wait },
            !send ==> key == thread,
            key < THREADS,
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).whole(),
            final(self).table is Some,
            final(self).tas == old(self).tas,
            between_steps(final(self).kernel()),
            leaves(
                b@,
                core,
                old(self).waiting@[thread as int]->0@,
                todo,
                final(self).kernel(),
                since(old(glue).past(), final(glue).past()),
                r,
                final(self).tables(),
            ),
            moves(
                old(glue).past(),
                final(glue).past(),
                old(self).window.changes(),
                final(self).window.changes(),
                since(old(glue).past(), final(glue).past()),
            ),
    {
        let ghost p = self.waiting@[thread as int]->0@;
        let (page, offset) = match &self.waiting[thread] {
            Some(w) => (w.place.page, w.place.offset + 32 + 32 * high_half(w.copied[3]) as usize),
            None => return four(RETURN_EBUSY),
        };
        self.copy[0] = RPC_CMD_NOTIFICATION as u64;
        self.copy[1] = 0;
        self.copy[2] = 0;
        self.copy[3] = join(0, 1);
        self.copy[4] = 1;
        self.copy[5] = if send { 1 } else { 0 };
        self.copy[6] = key as u64 + 1;
        self.copy[7] = 0;
        assert(self.copy@.take(8) =~= rpc_words(send, key as int));
        self.put(page, offset, 8, glue);
        let ghost released = if send { Released::Wake { thread: key as int } } else { Released::WaitFor { thread: key as int } };
        assert(since(old(glue).past(), glue.past()) =~= writes(p, released));
        let ticket = self.suspend(core, Ghost(thread), Reason::Rpc(RPC_CMD_NOTIFICATION));
        proof {
            stopped_fits(b@, self.kernel(), core, thread, p, q@, todo);
            self.fits_as(*old(self));
        }
        let r = [RETURN_RPC_CMD, 0, 0, ticket];
        assert(r@ =~= registers(released, ticket));
        Next::Return(r)
    }

    /// `reply_words` for the code. Returns their number.
    fn fill_reply(&mut self, w: &Waiting, reply: &Reply) -> (words: usize)
        requires
            4 + 4 * high(w@.copied[3]) <= w@.copied.len() <= COPY_WORDS,
            32 <= w.place.room,
        ensures
            *final(self) == (Adapter { copy: final(self).copy, ..*old(self) }),
            words == 3 + 4 * high(w@.copied[3]),
            final(self).copy@.take(words as int) == reply_words(w@.copied, *reply),
    {
        let ghost c = w@.copied;
        assert(c[0] == w.copied@[0] && c[1] == w.copied@[1] && c[2] == w.copied@[2] && c[3] == w.copied@[3]);
        let n = high_half(w.copied[3]) as usize;
        let open = low_half(w.copied[0]) == CMD_OPEN_SESSION;
        let skip = if open { 2 } else { 0 };
        self.copy[0] = join(if open { reply.session } else { low_half(w.copied[1]) }, high_half(w.copied[1]));
        self.copy[1] = join(low_half(w.copied[2]), reply.ret);
        self.copy[2] = join(reply.origin, high_half(w.copied[3]));
        let ghost header = self.copy@.take(3);
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                c == w@.copied,
                n == high(c[3]),
                4 + 4 * n <= c.len() <= COPY_WORDS,
                skip == skipped(c),
                *self == (Adapter { copy: self.copy, ..*old(self) }),
                self.copy@.take(3) == header,
                forall|k: int| 3 <= k < 3 + 4 * i ==> #[trigger] self.copy@[k] == reply_word(c, *reply, (k - 3) / 4, (k - 3) % 4),
            decreases n - i,
        {
            let at = 4 + 4 * i;
            assert(c[at as int] == w.copied@[at as int] && c[at + 1] == w.copied@[at + 1] && c[at + 2] == w.copied@[at + 2] && c[at + 3] == w.copied@[at + 3]);
            let attr = w.copied[at];
            let mut one = w.copied[at + 1];
            let mut two = w.copied[at + 2];
            if i >= skip && i - skip < PARAMS {
                if let Some((a, b)) = reply.out[i - skip] {
                    if attr % 0x100 < 4 {
                        one = a;
                        two = b;
                    } else {
                        two = a;
                    }
                }
            }
            let ghost before = self.copy@;
            self.copy[3 + 4 * i] = attr;
            self.copy[4 + 4 * i] = one;
            self.copy[5 + 4 * i] = two;
            self.copy[6 + 4 * i] = w.copied[at + 3];
            assert(self.copy@.take(3) =~= before.take(3));
            proof {
                let j = i as int;
                assert(attr == reply_word(c, *reply, j, 0) && one == reply_word(c, *reply, j, 1) && two == reply_word(c, *reply, j, 2));
                assert(c[at + 3] == reply_word(c, *reply, j, 3));
                assert forall|k: int| 3 <= k < 3 + 4 * (i + 1) implies #[trigger] self.copy@[k] == reply_word(c, *reply, (k - 3) / 4, (k - 3) % 4) by {
                    if k < 3 + 4 * i {
                        assert(self.copy@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        proof {
            let r = reply_words(c, *reply);
            let filled = self.copy@.take(3 + 4 * n);
            assert(filled.len() == r.len());
            assert forall|k: int| 0 <= k < r.len() implies filled[k] == r[k] by {
                if k < 3 {
                    assert(filled[k] == header[k]);
                } else {
                    assert(filled[k] == self.copy@[k]);
                }
            }
            assert(filled =~= r);
        }
        3 + 4 * n
    }

    /// The call is over: the thread gives back all memory, and is free.
    fn end_call(&mut self, b: Ghost<Kernel>, q: Ghost<Request>, core: usize, t: Ghost<usize>, w: &Waiting, reply: Ghost<Reply>)
        requires
            old(self).parts(),
            old(self).table is Some,
            old(self).threads() == b@.threads,
            old(self).registry@ == b@.known.all,
            objs_of(q@, w.objs@),
            w.own matches Some(o) ==> o < MEMORIES,
            may_leave(b@, core, t@, w@, q@, Todo::Finish(reply@)),
        ensures
            *final(self) == (Adapter { table: final(self).table, ..*old(self) }),
            final(self).parts(),
            final(self).table is Some,
            inv(final(self).threads()),
            final(self).threads() == is_free(b@.threads, core as int, t@ as int),
    {
        let ghost all = self.registry@;
        let ghost base = is_free(b@.threads, core as int, t@ as int);
        let ghost mut pins = b@.threads.threads[t@ as int].pins;
        let ghost start = pins;
        proof {
            let s = b@.threads;
            assert(placed(s));
            assert(thread_fits(s, b@.calls, t@ as int));
            assert(base.cores.update(core as int, Some(t@)) =~= s.cores);
            assert(base.threads.update(t@ as int, Thread { run: Run::Running(core), pins, ..base.threads[t@ as int] }) =~= s.threads);
            assert forall|o: int| MEMORIES <= o < OBJECTS implies !#[trigger] pins[o] && s.objs[o] == base.objs[o] by {
                assert(!s.threads[t@ as int].pins[o]);
            }
            assert forall|o: int| 0 <= o < MEMORIES implies #[trigger] settled_entry(s, all, o) by {
                assert(b@.known.all[o] matches Some(m) ==> m.complete());
            }
            assert(busy(base, s, all, core, t@, pins, None));
        }
        if let Some(obj) = w.own {
            let ghost s = self.threads();
            let _out = self.event(Event::Unpin { core, obj });
            proof {
                memory_is_unpinned(base, s, all, core, t@, pins, obj, _out, self.threads());
                pins = pins.update(obj as int, false);
            }
        }
        let mut i: usize = 0;
        while i < PARAMS
            invariant
                i <= PARAMS,
                *self == (Adapter { table: self.table, ..*old(self) }),
                old(self).parts(),
                self.table matches Some(t) && t.wf(),
                all == self.registry@,
                busy(base, self.threads(), all, core, t@, pins, None),
                self.threads().objs == b@.threads.objs,
                objs_of(q@, w.objs@),
                start.len() == OBJECTS,
                memories_are_there(b@.known, q@),
                forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] pins[o] ==> start[o] && index(w.own) != Some(o)),
                forall|o: int, j: int| 0 <= o < MEMORIES && 0 <= j < i && #[trigger] w.objs@[j] == Some(o as usize) ==> !#[trigger] pins[o],
            decreases PARAMS - i,
        {
            assert(w.objs@[i as int] == obj_of_spec(q@, i as int));
            if let Some(obj) = w.objs[i] {
                assert(q@.param(i as int) is Memory);
                let ghost s = self.threads();
                let _out = self.event(Event::Unpin { core, obj });
                proof {
                    memory_is_unpinned(base, s, all, core, t@, pins, obj, _out, self.threads());
                    pins = pins.update(obj as int, false);
                }
            }
            i += 1;
        }
        let ghost s = self.threads();
        proof {
            assert forall|o: int| 0 <= o < MEMORIES implies !#[trigger] pins[o] by {
                if pins[o] {
                    assert(b@.threads.threads[t@ as int].pins[o]);
                    assert(names_memory(q@, o));
                    let j = choose|j: int| 0 <= j < PARAMS && (#[trigger] q@.param(j) matches Param::Memory { obj, .. } && obj == o);
                    assert(w.objs@[j] == Some(o as usize));
                }
            }
        }
        let _out = self.event(Event::Exit { core });
        proof {
            call_ends(base, s, all, core, t@, pins, _out, self.threads());
        }
    }
}

pub open spec fn obj_of_spec(q: Request, i: int) -> Option<usize> {
    match q.param(i) {
        Param::Memory { obj, .. } => Some(obj),
        _ => None,
    }
}

fn obj_of(q: &Request, i: usize) -> (r: Option<usize>)
    requires
        i < PARAMS,
    ensures
        r == obj_of_spec(*q, i as int),
{
    let p = match q {
        Request::Open { params, .. } => params[i],
        Request::Invoke { params, .. } => params[i],
        Request::Close { .. } => return None,
    };
    match p {
        verusty_calls::calls::Param::Memory { obj, .. } => Some(obj),
        _ => None,
    }
}

/// The memory of the message, and that of the first `n` parameters.
pub open spec fn pins_to(own: Option<int>, objs: Seq<Option<usize>>, n: int) -> Seq<bool> {
    Seq::new(OBJECTS as nat, |o: int| own == Some(o) || exists|i: int| 0 <= i < n && #[trigger] objs[i] == Some(o as usize))
}

proof fn named_objs_are_pinned(q: Request, objs: Seq<Option<usize>>)
    requires
        objs_of(q, objs),
    ensures
        forall|o: int| 0 <= o < OBJECTS ==> (names_memory(q, o) <==> exists|i: int| 0 <= i < 4 && #[trigger] objs[i] == Some(o as usize)),
{
    assert forall|o: int| 0 <= o < OBJECTS implies (names_memory(q, o) <==> exists|i: int| 0 <= i < 4 && #[trigger] objs[i] == Some(o as usize)) by {
        if names_memory(q, o) {
            let i = choose|i: int| 0 <= i < PARAMS && (#[trigger] q.param(i) matches Param::Memory { obj, .. } && obj == o);
            assert(objs[i] == Some(o as usize));
        }
        if exists|i: int| 0 <= i < 4 && #[trigger] objs[i] == Some(o as usize) {
            let i = choose|i: int| 0 <= i < 4 && #[trigger] objs[i] == Some(o as usize);
            assert(q.param(i) matches Param::Memory { obj, .. } && obj == o);
        }
    }
}

pub open spec fn is_suspended(s: State, core: int, t: int, reason: Reason) -> State {
    s.set_core(core, None).set_run(t, Run::Suspended(reason))
}

/// Thread `t` has no call any more.
pub open spec fn is_free(s: State, core: int, t: int) -> State {
    State {
        cores: s.cores.update(core, None),
        threads: s.threads.update(t, Thread { run: Run::Free, pins: no_pins(), ..s.threads[t] }),
        ..s
    }
}

/// The registrations of a request are there, since the thread holds them.
proof fn pinned_memories_are_there(k: Kernel, u: int)
    requires
        between_steps(k),
        0 <= u < THREADS,
        k.calls.work[u] is Some,
    ensures
        memories_are_there(k.known, k.calls.work[u]->0.request),
{
    assert(call_fits(k, u));
    assert(thread_fits(k.threads, k.calls, u));
}

proof fn lists_are_kept(k: Kernel, u: int, lists: Seq<Option<PagesOf>>)
    requires
        between_steps(k),
        0 <= u < THREADS,
        k.calls.work[u] is Some,
        lists_are(k.calls.work[u]->0.request, pages_of(k.known, k.calls.work[u]->0.request), lists),
    ensures
        lists_are(k.calls.work[u]->0.request, k.calls.work[u]->0.pages, lists),
{
    assert(call_fits(k, u));
}

/// The thread has stopped, or goes to S-EL0.
proof fn stopped_fits(b: Kernel, z: Kernel, core: usize, u: usize, p: Pending, q: Request, todo: Todo)
    requires
        may_leave(b, core, u, p, q, todo),
        !(todo is Finish),
        z == (Kernel {
            pending: b.pending.update(u as int, Some(p)),
            threads: match todo {
                Todo::Run { .. } => b.threads,
                Todo::Interrupted => is_suspended(b.threads, core as int, u as int, Reason::Interrupt),
                _ => is_suspended(b.threads, core as int, u as int, Reason::Rpc(RPC_CMD_NOTIFICATION)),
            },
            ..b
        }),
        inv(z.threads),
    ensures
        between_steps(z),
{
    let t = u as int;
    assert(placed(b.threads));
    assert forall|v: int| 0 <= v < THREADS && #[trigger] b.calls.work[v] is Some implies z.threads.threads[v].run != Run::Free by {
        if v != t {
            assert(call_fits(b, v));
        }
    }
    transport_keeps_fits(b.threads, z.threads, b.calls);
    assert forall|v: int| 0 <= v < THREADS implies #[trigger] call_fits(z, v) by {
        if v != t {
            assert(call_fits(b, v));
        } else {
            assert(z.threads.threads[t].pins == b.threads.threads[t].pins);
        }
    }
}

/// The thread is free again.
proof fn ended_fits(b: Kernel, z: Kernel, core: usize, u: usize, p: Pending, q: Request, reply: Reply)
    requires
        may_leave(b, core, u, p, q, Todo::Finish(reply)),
        z == (Kernel { pending: b.pending.update(u as int, None), threads: is_free(b.threads, core as int, u as int), ..b }),
        inv(z.threads),
    ensures
        between_steps(z),
{
    let t = u as int;
    assert(thread_fits(b.threads, b.calls, t));
    assert forall|v: int, o: int| 0 <= v < THREADS && MEMORIES <= o < OBJECTS implies #[trigger] z.threads.threads[v].pins[o] == b.threads.threads[v].pins[o] by {}
    assert forall|v: int| 0 <= v < THREADS && #[trigger] b.calls.work[v] is Some implies z.threads.threads[v].run != Run::Free by {
        assert(v != t);
        assert(call_fits(b, v));
    }
    transport_keeps_fits(b.threads, z.threads, b.calls);
    assert forall|v: int| 0 <= v < THREADS implies #[trigger] call_fits(z, v) by {
        if v != t {
            assert(call_fits(b, v));
        }
    }
}

/// What a message that needed no TA did, put together.
proof fn simple_call_is_done(
    a: Kernel,
    core: usize,
    x: [u64; 8],
    f: Frame,
    z: Kernel,
    first: Moved,
    lists: Seq<Moved>,
    last: Moved,
    ret: u32,
    tables: Spaces,
)
    requires
        a.known.started,
        takes_message(low(x[0])),
        core < CORES,
        a.threads.cores[core as int] is None,
        has_free_thread(a),
        message_place(a.known, x) matches Some(p) && first == (Moved::Read { page: p.page, offset: p.offset as int, words: first.words() })
            && first.words().len() == copy_words(p.room as int) && last == (Moved::Write { page: p.page, offset: p.offset + 8, words: answer_words(first.words(), ret) }),
        ({
            let q = request_of(a.known, x, seq![first]);
            if q is ForTa {
                asks(a.known, first.words(), Asked::Answer { ret }) && lists.len() == 0 && z == a
            } else {
                &&& settles_or_busy(a, own_memory(a.known, x), q, lists, z.known, ret)
                &&& is_busy(a, own_memory(a.known, x), q) ==> z == a
            }
        }),
        z.calls == a.calls,
        z.pending == a.pending,
        z.threads.cores == a.threads.cores,
        z.threads.threads == a.threads.threads,
    ensures
        forall|r: Next| (r matches Next::Return(w) && w@ == code(RETURN_OK)) ==> #[trigger] enters(a, core, x, f, z, seq![first] + lists + seq![last], r, tables),
{
    let m = seq![first] + lists + seq![last];
    assert(m[0] == first && m.last() == last);
    assert(m.subrange(1, m.len() - 1) =~= lists);
    assert(high(pair(low(first.words()[2]), ret)) == ret);
    assert(result_of(m) == ret);
    assert(request_of(a.known, x, m) == request_of(a.known, x, seq![first]));
    if lists.len() == 0 {
        assert(m =~= seq![first, last]);
    }
}

proof fn call_is_entered(
    a: Kernel,
    core: usize,
    x: [u64; 8],
    q: Request,
    pages: Seq<Seq<u64>>,
    f: Frame,
    z: Kernel,
    m: Seq<Moved>,
    r: Next,
    tables: Spaces,
)
    requires
        a.known.started,
        takes_message(low(x[0])),
        core < CORES,
        a.threads.cores[core as int] is None,
        has_free_thread(a),
        message_place(a.known, x) matches Some(p) && reads_message(p, m),
        is_for_ta(a.known, x, m),
        asks(a.known, m[0].words(), Asked::Call { request: q, pages }),
        new_call(a, core, x, q, pages, f, z, m, r, tables),
    ensures
        enters(a, core, x, f, z, m, r, tables),
{
    hide(new_call);
    hide(asks);
    let asked = Asked::Call { request: q, pages };
    assert(asks(a.known, m[0].words(), asked));
}

/// What `leaves` says of the cores.
proof fn left_in_order(b: Kernel, core: usize, p: Pending, todo: Todo, z: Kernel, m: Seq<Moved>, next: Next, tables: Spaces)
    requires
        leaves(b, core, p, todo, z, m, next, tables),
        core < b.threads.cores.len(),
    ensures
        z.known == b.known,
        z.calls == b.calls,
        z.threads.objs == b.threads.objs,
        next is User ==> todo is Run && z.threads.cores == b.threads.cores,
        next is Return ==> z.threads.cores == b.threads.cores.update(core as int, None),
{
}

/// Registrations that a call uses stay, whatever a message asks.
proof fn pinned_memory_is_kept(a: Kernel, own: Option<int>, q: Message, lists: Seq<Moved>, z: Known, ret: u32)
    requires
        between_steps(a),
        settles_or_busy(a, own, q, lists, z, ret),
    ensures
        forall|o: int| 0 <= o < MEMORIES && #[trigger] is_pinned(a.threads, o) ==> z.all[o] == a.known.all[o],
{
    assert forall|o: int| 0 <= o < MEMORIES && #[trigger] is_pinned(a.threads, o) implies z.all[o] == a.known.all[o] by {
        let u = choose|u: int| 0 <= u < THREADS && #[trigger] a.threads.threads[u].pins[o];
        assert(a.threads.holds(u, o));
        assert(a.known.all[o] is Some);
        if !is_busy(a, own, q) {
            match q {
                Message::Register { cookie, offset, size, .. } => {
                    let b = cleared(a.known, own, cookie);
                    assert(b.all[o] == a.known.all[o]);
                },
                _ => {},
            }
        }
    }
}

} // verus!
