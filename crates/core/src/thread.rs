//! The code: a table of threads and objects of fixed size, and one function for all events.
//!
//! The kernel calls `Table::step` while it holds a lock. `step` accepts every event with every
//! argument, and is proven to do what `model::step` says.
#[cfg(verus_only)]
use crate::invariant::*;
use crate::model::*;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
struct Slot {
    run: Run,
    /// `count` modulo `SERIALS`, which is all that a ticket can carry.
    serial: u32,
    count: Ghost<nat>,
}

#[derive(Clone, Copy)]
struct Entry {
    kind: Kind,
    phase: Phase,
    /// `count` modulo `SERIALS`.
    serial: u32,
    count: Ghost<nat>,
    parent: Option<usize>,
    inside: Option<usize>,
}

/// `C` cores, `T` threads, `O` objects of all kinds together.
pub struct Table<const C: usize, const T: usize, const O: usize> {
    cores: [Option<usize>; C],
    slots: [Slot; T],
    pins: [[bool; O]; T],
    objs: [Entry; O],
}

/// What Linux sees for an index and its serial number.
fn encode(index: usize, serial: u32, Ghost(count): Ghost<nat>) -> (r: u32)
    requires
        index < INDEXES - 1,
        serial == count % (SERIALS as nat),
    ensures
        r == number(index as int, count),
        r != 0,
{
    serial * INDEXES + index as u32 + 1
}

/// The index in a number from Linux, which may be anything.
fn decode(number: u32) -> (r: Option<usize>)
    ensures
        match r {
            None => index_of(number) == -1,
            Some(i) => i == index_of(number),
        },
{
    let i = number % INDEXES;
    if i == 0 {
        None
    } else {
        Some((i - 1) as usize)
    }
}

/// The next serial number. It starts again at 0 after `SERIALS` steps.
fn next(serial: u32, Ghost(count): Ghost<nat>) -> (r: u32)
    requires
        serial == count % (SERIALS as nat),
    ensures
        r == (count + 1) % (SERIALS as nat),
{
    if serial == SERIALS - 1 {
        0
    } else {
        serial + 1
    }
}

/// The only other user before `t` leaves is the only user after it.
proof fn only_other_is_woken(s: State, z: State, t: int, o: int, wake: Option<usize>)
    requires
        s.is_obj(o),
        z.objs == s.objs,
        forall|u: int| #[trigger] z.holds(u, o) <==> u != t && s.holds(u, o),
        s.objs[o].phase == Phase::Closing ==> only_other(s, t, o, wake),
        s.objs[o].phase != Phase::Closing ==> wake is None,
    ensures
        wakes(z, o, wake),
{
    if s.objs[o].phase == Phase::Closing && wake is None {
        assert forall|u: int| #[trigger] z.holds(u, o) implies exists|v: int| v != u && #[trigger] z.holds(v, o) by {
            assert(s.holds(u, o));
            let v = choose|v: int| v != t && v != u && #[trigger] s.holds(v, o);
            assert(z.holds(v, o));
        }
    }
    if let Some(w) = wake {
        assert forall|v: int| #[trigger] z.holds(v, o) <==> v == w by {
            assert(s.holds(v, o) && v != t <==> v == w);
        }
    }
}

/// `other` is the thread that holds `o` besides `t`, if there is exactly one.
spec fn only_other(s: State, t: int, o: int, other: Option<usize>) -> bool {
    match other {
        Some(u) => forall|v: int| #[trigger] s.holds(v, o) && v != t <==> v == u,
        None => forall|u: int| #[trigger] s.holds(u, o) && u != t ==> exists|v: int| v != t && v != u && #[trigger] s.holds(v, o),
    }
}

impl<const C: usize, const T: usize, const O: usize> View for Table<C, T, O> {
    type V = State;

    closed spec fn view(&self) -> State {
        State {
            cores: self.cores@,
            threads: Seq::new(
                T as nat,
                |t: int| Thread { run: self.slots@[t].run, serial: self.slots@[t].count@, pins: self.pins@[t]@ },
            ),
            objs: Seq::new(
                O as nat,
                |o: int| Object {
                    kind: self.objs@[o].kind,
                    phase: self.objs@[o].phase,
                    serial: self.objs@[o].count@,
                    parent: self.objs@[o].parent,
                    inside: self.objs@[o].inside,
                },
            ),
        }
    }
}

impl<const C: usize, const T: usize, const O: usize> Table<C, T, O> {
    /// True between any two calls.
    pub closed spec fn wf(&self) -> bool {
        &&& inv(self@)
        &&& self.serials_fit()
    }

    spec fn serials_fit(&self) -> bool {
        &&& forall|t: int| 0 <= t < T ==> (#[trigger] self.slots@[t]).serial == self.slots@[t].count@ % (SERIALS as nat)
        &&& forall|o: int| 0 <= o < O ==> (#[trigger] self.objs@[o]).serial == self.objs@[o].count@ % (SERIALS as nat)
    }

    /// What callers may use of `wf`.
    pub proof fn wf_gives_inv(&self)
        requires
            self.wf(),
        ensures
            inv(self@),
            self@.cores.len() == C,
            self@.threads.len() == T,
            self@.objs.len() == O,
    {
    }

    /// All free. `kinds` says how many objects of each kind there can be, and where.
    pub fn new(kinds: [Kind; O]) -> (r: Self)
        requires
            T < INDEXES,
            O < INDEXES,
        ensures
            r.wf(),
            init(r@),
            r@.cores.len() == C,
            r@.threads.len() == T,
            r@.objs.len() == O,
            forall|o: int| 0 <= o < O ==> (#[trigger] r@.objs[o]).kind == kinds@[o],
    {
        let free = Entry { kind: Kind::Memory, phase: Phase::Free, serial: 0, count: Ghost(0), parent: None, inside: None };
        // Filled in place: a second array would be as large as the rest of the stack of a debug build.
        let mut r = Table {
            cores: [None; C],
            slots: [Slot { run: Run::Free, serial: 0, count: Ghost(0) }; T],
            pins: [[false; O]; T],
            objs: [free; O],
        };
        let mut o: usize = 0;
        while o < O
            invariant
                0 <= o <= O,
                r.cores@ == Seq::new(C as nat, |c: int| None::<usize>),
                r.slots@ == Seq::new(T as nat, |t: int| Slot { run: Run::Free, serial: 0, count: Ghost(0) }),
                forall|t: int, k: int| 0 <= t < T && 0 <= k < O ==> !#[trigger] r.pins@[t]@[k],
                forall|k: int| 0 <= k < O ==> #[trigger] r.objs@[k] == if k < o { Entry { kind: kinds@[k], ..free } } else { free },
            decreases O - o,
        {
            r.objs[o] = Entry { kind: kinds[o], ..free };
            o += 1;
        }
        proof {
            assert forall|t: int| 0 <= t < T implies (#[trigger] r@.threads[t]).pins == Seq::new(O as nat, |o: int| false) by {
                assert(r@.threads[t].pins =~= Seq::new(O as nat, |o: int| false));
            }
            init_has_inv(r@);
        }
        r
    }

    /// One event, for one core, while the caller has the only access to the table.
    pub fn step(&mut self, e: Event) -> (out: Out)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            step(old(self)@, e, out, final(self)@),
    {
        let ghost s = self@;
        let out = self.act(e);
        proof {
            step_keeps_inv(s, e, out, self@);
        }
        out
    }

    fn act(&mut self, e: Event) -> (out: Out)
        requires
            old(self).wf(),
        ensures
            final(self).serials_fit(),
            step(old(self)@, e, out, final(self)@),
    {
        let core = match e {
            Event::Enter { core } => core,
            Event::Resume { core, .. } => core,
            Event::Suspend { core, .. } => core,
            Event::Exit { core } => core,
            Event::Create { core, .. } => core,
            Event::Publish { core, .. } => core,
            Event::Pin { core, .. } => core,
            Event::PinInstance { core, .. } => core,
            Event::EnterTa { core, .. } => core,
            Event::LeaveTa { core, .. } => core,
            Event::Unpin { core, .. } => core,
            Event::Close { core, .. } => core,
            Event::Kill { core, .. } => core,
            Event::Look { core, .. } => core,
            Event::Others { core, .. } => core,
            Event::Release { core, .. } => core,
        };
        if core >= C {
            return Out::Refused(Refusal::BadCore);
        }
        match e {
            Event::Enter { .. } => return self.enter(core),
            Event::Resume { ticket, answer, .. } => return self.resume(core, ticket, answer),
            _ => {},
        }
        let t = match self.cores[core] {
            None => return Out::Refused(Refusal::CoreIdle),
            Some(t) => t,
        };
        match e {
            Event::Suspend { reason, .. } => self.suspend(core, t, reason),
            Event::Exit { .. } => self.exit(core, t),
            Event::Create { kind, parent, .. } => self.create(Ghost(core), t, kind, parent),
            Event::Publish { obj, .. } => self.publish(Ghost(core), t, obj),
            Event::Pin { kind, handle, .. } => self.pin(Ghost(core), t, kind, handle),
            Event::PinInstance { session, .. } => self.pin_instance(Ghost(core), t, session),
            Event::EnterTa { obj, .. } => self.enter_ta(Ghost(core), t, obj),
            Event::LeaveTa { obj, .. } => self.leave_ta(Ghost(core), t, obj),
            Event::Unpin { obj, .. } => self.unpin(Ghost(core), t, obj),
            Event::Close { kind, handle, .. } => self.close(Ghost(core), t, kind, handle),
            Event::Kill { obj, .. } => self.kill(Ghost(core), t, obj),
            Event::Look { obj, .. } => self.look(Ghost(core), t, obj),
            Event::Others { obj, from, .. } => self.other(Ghost(core), t, obj, from),
            Event::Release { obj, .. } => self.release(Ghost(core), t, obj),
            Event::Enter { .. } | Event::Resume { .. } => Out::Refused(Refusal::BadCore),
        }
    }

    /// Core `core` runs `now` from here on, and slot `t` is in state `run`.
    fn place(&mut self, core: usize, now: Option<usize>, t: usize, run: Run)
        requires
            old(self).serials_fit(),
            core < C,
            t < T,
        ensures
            final(self).serials_fit(),
            final(self)@ == old(self)@.set_core(core as int, now).set_run(t as int, run),
    {
        let ghost s = self@;
        self.cores[core] = now;
        self.slots[t].run = run;
        assert(self@.cores =~= s.cores.update(core as int, now));
        assert(self@.threads =~= s.set_run(t as int, run).threads);
        assert(self@.objs =~= s.objs);
    }

    fn enter(&mut self, core: usize) -> (out: Out)
        requires
            old(self).wf(),
            core < C,
        ensures
            final(self).serials_fit(),
            enter(old(self)@, core as int, out, final(self)@),
    {
        if self.cores[core].is_some() {
            return Out::Refused(Refusal::CoreBusy);
        }
        let ghost s = self@;
        let mut t: usize = 0;
        while t < T && self.slots[t].run != Run::Free
            invariant
                0 <= t <= T,
                s == self@,
                *self == *old(self),
                forall|u: int| 0 <= u < t ==> (#[trigger] s.threads[u]).run != Run::Free,
            decreases T - t,
        {
            assert(s.threads[t as int].run == self.slots@[t as int].run);
            t += 1;
        }
        if t == T {
            return Out::Refused(Refusal::NoThread);
        }
        assert(s.threads[t as int].run == self.slots@[t as int].run);
        self.place(core, Some(t), t, Run::Running(core));
        Out::Started { thread: t }
    }

    fn resume(&mut self, core: usize, ticket: u32, answer: Answer) -> (out: Out)
        requires
            old(self).wf(),
            core < C,
        ensures
            final(self).serials_fit(),
            resume(old(self)@, core as int, ticket, answer, out, final(self)@),
    {
        let ghost s = self@;
        if self.cores[core].is_some() {
            return Out::Refused(Refusal::CoreBusy);
        }
        let t = match decode(ticket) {
            None => return Out::Refused(Refusal::BadTicket),
            Some(t) => t,
        };
        if t >= T {
            return Out::Refused(Refusal::BadTicket);
        }
        let slot = self.slots[t];
        assert(s.threads[t as int].run == slot.run);
        let reason = match slot.run {
            Run::Suspended(reason) => reason,
            _ => return Out::Refused(Refusal::BadTicket),
        };
        if ticket != encode(t, slot.serial, slot.count) {
            return Out::Refused(Refusal::BadTicket);
        }
        let seen = match reason {
            Reason::Interrupt => None,
            Reason::Rpc(_) => Some(answer),
        };
        self.cores[core] = Some(t);
        self.slots[t] = Slot {
            run: Run::Running(core),
            serial: next(slot.serial, slot.count),
            count: Ghost((slot.count@ + 1) as nat),
        };
        assert(self@.cores =~= s.cores.update(core as int, Some(t)));
        assert(self@.threads =~= s.threads.update(
            t as int,
            Thread { run: Run::Running(core), serial: s.threads[t as int].serial + 1, ..s.threads[t as int] },
        ));
        assert(self@.objs =~= s.objs);
        Out::Resumed { thread: t, reason, answer: seen }
    }

    /// `t` is the thread on this core.
    spec fn runs(&self, core: usize, t: usize) -> bool {
        &&& self.wf()
        &&& core < C
        &&& self@.cores[core as int] == Some(t)
    }

    fn suspend(&mut self, core: usize, t: usize, reason: Reason) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::Suspend { core, reason }, out, final(self)@),
    {
        let slot = self.slots[t];
        let ticket = encode(t, slot.serial, slot.count);
        assert(self@.threads[t as int].serial == slot.count@);
        self.place(core, None, t, Run::Suspended(reason));
        Out::Suspended { ticket }
    }

    fn exit(&mut self, core: usize, t: usize) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::Exit { core }, out, final(self)@),
    {
        let ghost s = self@;
        let mut o: usize = 0;
        while o < O
            invariant
                0 <= o <= O,
                t < T,
                s == self@,
                *self == *old(self),
                old(self).runs(core, t),
                forall|k: int| 0 <= k < o ==> !#[trigger] s.holds(t as int, k),
            decreases O - o,
        {
            if self.pins[t][o] {
                assert(s.holds(t as int, o as int));
                return Out::Refused(Refusal::HoldsPins);
            }
            o += 1;
        }
        self.place(core, None, t, Run::Free);
        Out::Exited
    }

    /// Does thread `t` hold object `o`, which may be any number?
    fn has(&self, t: usize, o: usize) -> (r: bool)
        requires
            t < T,
        ensures
            r == self@.holds(t as int, o as int),
            r ==> o < O,
    {
        o < O && self.pins[t][o]
    }

    fn set_pin(&mut self, t: usize, o: usize, pinned: bool)
        requires
            old(self).serials_fit(),
            sizes(old(self)@),
            t < T,
            o < O,
        ensures
            final(self).serials_fit(),
            final(self)@ == old(self)@.set_pin(t as int, o as int, pinned),
            final(self).objs == old(self).objs,
    {
        let ghost s = self@;
        self.pins[t][o] = pinned;
        assert(self@.threads[t as int].pins =~= s.threads[t as int].pins.update(o as int, pinned));
        assert(self@.threads =~= s.set_pin(t as int, o as int, pinned).threads);
        assert(self@ =~= s.set_pin(t as int, o as int, pinned));
    }

    fn set_entry(&mut self, o: usize, entry: Entry)
        requires
            old(self).serials_fit(),
            entry.serial == entry.count@ % (SERIALS as nat),
            o < O,
        ensures
            final(self).serials_fit(),
            final(self)@ == old(self)@.set_obj(
                o as int,
                Object {
                    kind: entry.kind,
                    phase: entry.phase,
                    serial: entry.count@,
                    parent: entry.parent,
                    inside: entry.inside,
                },
            ),
    {
        let ghost s = self@;
        self.objs[o] = entry;
        assert(self@.objs =~= s.objs.update(
            o as int,
            Object {
                kind: entry.kind,
                phase: entry.phase,
                serial: entry.count@,
                parent: entry.parent,
                inside: entry.inside,
            },
        ));
        assert(self@.threads =~= s.threads);
    }

    fn set_phase(&mut self, o: usize, phase: Phase)
        requires
            old(self).serials_fit(),
            o < O,
        ensures
            final(self).serials_fit(),
            final(self)@ == old(self)@.set_phase(o as int, phase),
    {
        let entry = self.objs[o];
        self.set_entry(o, Entry { phase, ..entry });
    }

    fn create(&mut self, Ghost(core): Ghost<usize>, t: usize, kind: Kind, parent: Option<usize>) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            create(old(self)@, t as int, kind, parent, out, final(self)@),
    {
        let ghost s = self@;
        let good = match parent {
            None => kind != Kind::Session,
            Some(p) => kind == Kind::Session && self.has(t, p) && self.objs[p].kind == Kind::Instance
                && self.objs[p].phase == Phase::Live,
        };
        if !good {
            return Out::Refused(Refusal::BadInstance);
        }
        let mut o: usize = 0;
        while o < O && (self.objs[o].kind != kind || self.objs[o].phase != Phase::Free)
            invariant
                0 <= o <= O,
                s == self@,
                *self == *old(self),
                forall|k: int| 0 <= k < o && s.objs[k].kind == kind ==> #[trigger] s.objs[k].phase != Phase::Free,
            decreases O - o,
        {
            assert(s.objs[o as int].phase == self.objs@[o as int].phase);
            o += 1;
        }
        if o == O {
            return Out::Refused(Refusal::NoObject);
        }
        let entry = self.objs[o];
        assert(s.objs[o as int].phase == entry.phase && s.objs[o as int].kind == kind);
        self.set_pin(t, o, true);
        self.set_entry(o, Entry { phase: Phase::New, parent, ..entry });
        Out::Created { obj: o, handle: encode(o, entry.serial, entry.count) }
    }

    fn publish(&mut self, Ghost(core): Ghost<usize>, t: usize, obj: usize) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::Publish { core, obj }, out, final(self)@),
    {
        if !self.has(t, obj) {
            Out::Refused(Refusal::NotHeld)
        } else if self.objs[obj].phase != Phase::New {
            Out::Refused(Refusal::WrongPhase)
        } else {
            self.set_phase(obj, Phase::Live);
            Out::Published
        }
    }

    /// The object of this kind that a handle names now. The handle may be any number.
    fn find(&self, kind: Kind, handle: u32) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            match r {
                None => !self@.names(handle, kind),
                Some(o) => o < O && o == index_of(handle) && self@.names(handle, kind),
            },
    {
        let o = match decode(handle) {
            None => return None,
            Some(o) => o,
        };
        if o >= O {
            return None;
        }
        let entry = self.objs[o];
        assert(self@.objs[o as int].phase == entry.phase);
        if entry.phase != Phase::Free && entry.kind == kind && handle == encode(o, entry.serial, entry.count) {
            Some(o)
        } else {
            None
        }
    }

    fn pin(&mut self, Ghost(core): Ghost<usize>, t: usize, kind: Kind, handle: u32) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::Pin { core, kind, handle }, out, final(self)@),
    {
        let o = match self.find(kind, handle) {
            None => return Out::Refused(Refusal::BadHandle),
            Some(o) => o,
        };
        if self.has(t, o) {
            return Out::Refused(Refusal::AlreadyHeld);
        }
        match self.objs[o].phase {
            Phase::New => Out::Refused(Refusal::NotReady),
            Phase::Closing => Out::Refused(Refusal::Ended),
            _ => {
                self.set_pin(t, o, true);
                Out::Pinned { obj: o }
            },
        }
    }

    fn pin_instance(&mut self, Ghost(core): Ghost<usize>, t: usize, session: usize) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::PinInstance { core, session }, out, final(self)@),
    {
        if !self.has(t, session) {
            return Out::Refused(Refusal::NotHeld);
        }
        if self.objs[session].kind != Kind::Session {
            return Out::Refused(Refusal::WrongKind);
        }
        proof {
            reveal(parents_live);
            assert(self@.objs[session as int].parent == self.objs@[session as int].parent);
        }
        match self.objs[session].parent {
            None => Out::Refused(Refusal::TargetDead),
            Some(o) => if self.has(t, o) {
                Out::Refused(Refusal::AlreadyHeld)
            } else {
                self.set_pin(t, o, true);
                Out::Pinned { obj: o }
            },
        }
    }

    /// The first thread from number `from` on, other than `t`, that holds `o`.
    fn next_other(&self, t: usize, o: usize, from: usize) -> (r: Option<usize>)
        requires
            o < O,
        ensures
            next_user(self@, t as int, o as int, from as int, r),
            r matches Some(u) ==> u < T,
    {
        let mut u = from;
        while u < T
            invariant
                from <= u,
                o < O,
                forall|v: int| from <= v < u && v != t ==> !#[trigger] self@.holds(v, o as int),
            decreases T - u,
        {
            if u != t && self.pins[u][o] {
                assert(self@.holds(u as int, o as int));
                return Some(u);
            }
            u += 1;
        }
        None
    }

    /// Does a thread other than `t` hold `o`?
    fn others(&self, t: usize, o: usize) -> (r: bool)
        requires
            o < O,
        ensures
            r == self@.held_by_other(t as int, o as int),
    {
        self.next_other(t, o, 0).is_some()
    }

    /// The thread that holds `o` besides `t`, if there is exactly one.
    fn only_other(&self, t: usize, o: usize) -> (r: Option<usize>)
        requires
            o < O,
        ensures
            only_other(self@, t as int, o as int, r),
    {
        let first = self.next_other(t, o, 0);
        if let Some(u) = first {
            let second = self.next_other(t, o, u + 1);
            if second.is_some() {
                assert(self@.holds(u as int, o as int) && self@.holds(second->Some_0 as int, o as int));
                return None;
            }
        }
        first
    }

    /// Is thread `t` inside the TA `o`?
    fn is_inside(&self, t: usize, o: usize) -> (r: bool)
        requires
            o < O,
        ensures
            r == (self@.objs[o as int].inside == Some(t)),
    {
        match self.objs[o].inside {
            None => false,
            Some(u) => u == t,
        }
    }

    fn enter_ta(&mut self, Ghost(core): Ghost<usize>, t: usize, obj: usize) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::EnterTa { core, obj }, out, final(self)@),
    {
        if !self.has(t, obj) {
            return Out::Refused(Refusal::NotHeld);
        }
        let entry = self.objs[obj];
        assert(self@.objs[obj as int].phase == entry.phase);
        if entry.kind != Kind::Instance {
            Out::Refused(Refusal::WrongKind)
        } else if self.is_inside(t, obj) {
            Out::Refused(Refusal::Inside)
        } else if entry.phase == Phase::Closing {
            Out::Refused(Refusal::Ended)
        } else if entry.inside.is_some() {
            Out::Refused(Refusal::Occupied)
        } else {
            self.set_entry(obj, Entry { inside: Some(t), ..entry });
            Out::Entered
        }
    }

    fn leave_ta(&mut self, Ghost(core): Ghost<usize>, t: usize, obj: usize) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::LeaveTa { core, obj }, out, final(self)@),
    {
        if !self.has(t, obj) {
            Out::Refused(Refusal::NotHeld)
        } else if !self.is_inside(t, obj) {
            Out::Refused(Refusal::NotInside)
        } else {
            let entry = self.objs[obj];
            self.set_entry(obj, Entry { inside: None, ..entry });
            Out::Left
        }
    }

    /// Is there a session of instance `o`?
    fn has_child(&self, o: usize) -> (r: bool)
        requires
            o < O,
        ensures
            r == self@.has_child(o as int),
    {
        let mut k: usize = 0;
        while k < O
            invariant
                0 <= k <= O,
                forall|j: int| 0 <= j < k ==> !#[trigger] self@.is_child(j, o as int),
            decreases O - k,
        {
            if let Some(p) = self.objs[k].parent {
                if p == o {
                    assert(self@.is_child(k as int, o as int));
                    return true;
                }
            }
            k += 1;
        }
        false
    }

    fn unpin(&mut self, Ghost(core): Ghost<usize>, t: usize, obj: usize) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::Unpin { core, obj }, out, final(self)@),
    {
        let ghost s = self@;
        if !self.has(t, obj) {
            return Out::Refused(Refusal::NotHeld);
        }
        if self.is_inside(t, obj) {
            return Out::Refused(Refusal::Inside);
        }
        let entry = self.objs[obj];
        assert(s.objs[obj as int].phase == entry.phase);
        let other = self.next_other(t, obj, 0);
        if entry.phase == Phase::Live && entry.kind != Kind::Instance || other.is_some() || self.has_child(obj) {
            let wake = if entry.phase == Phase::Closing { self.only_other(t, obj) } else { None };
            self.set_pin(t, obj, false);
            assert(forall|u: int| #[trigger] self@.holds(u, obj as int) <==> u != t && s.holds(u, obj as int));
            proof {
                only_other_is_woken(s, self@, t as int, obj as int, wake);
            }
            Out::Unpinned { wake }
        } else {
            let last_call = entry.phase == Phase::Live;
            let inside = if last_call { Some(t) } else { None };
            self.set_entry(obj, Entry { phase: Phase::Closing, inside, ..entry });
            assert(self@.objs =~= s.set_phase(obj as int, Phase::Closing).set_inside(obj as int, inside).objs);
            Out::Last { inside: last_call }
        }
    }

    fn close(&mut self, Ghost(core): Ghost<usize>, t: usize, kind: Kind, handle: u32) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::Close { core, kind, handle }, out, final(self)@),
    {
        if kind == Kind::Instance {
            return Out::Refused(Refusal::WrongKind);
        }
        let o = match self.find(kind, handle) {
            None => return Out::Refused(Refusal::BadHandle),
            Some(o) => o,
        };
        if self.has(t, o) {
            return Out::Refused(Refusal::AlreadyHeld);
        }
        match self.objs[o].phase {
            Phase::New => Out::Refused(Refusal::NotReady),
            Phase::Closing => Out::Refused(Refusal::Ended),
            _ => {
                self.set_pin(t, o, true);
                self.set_phase(o, Phase::Closing);
                Out::CloseBegun { obj: o }
            },
        }
    }

    fn kill(&mut self, Ghost(core): Ghost<usize>, t: usize, obj: usize) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::Kill { core, obj }, out, final(self)@),
    {
        if !self.has(t, obj) {
            return Out::Refused(Refusal::NotHeld);
        }
        if self.objs[obj].kind != Kind::Instance {
            return Out::Refused(Refusal::WrongKind);
        }
        if !self.is_inside(t, obj) {
            return Out::Refused(Refusal::NotInside);
        }
        let ghost s = self@;
        let ghost before = self.objs@;
        let mut k: usize = 0;
        while k < O
            invariant
                0 <= k <= O,
                before.len() == O,
                self.cores == old(self).cores,
                self.slots == old(self).slots,
                self.pins == old(self).pins,
                forall|j: int| 0 <= j < O ==> #[trigger] self.objs@[j] == if j < k && before[j].parent == Some(obj) {
                    Entry { parent: None, ..before[j] }
                } else {
                    before[j]
                },
            decreases O - k,
        {
            if let Some(p) = self.objs[k].parent {
                if p == obj {
                    self.objs[k].parent = None;
                }
            }
            k += 1;
        }
        assert(self@.objs =~= s.cut_children(obj as int).objs) by {
            assert forall|j: int| 0 <= j < O implies #[trigger] self@.objs[j] == s.cut_children(obj as int).objs[j] by {
                assert(s.is_child(j, obj as int) == (before[j].parent == Some(obj)));
            }
        }
        assert(self@.threads =~= s.threads);
        let entry = self.objs[obj];
        self.set_entry(obj, Entry { phase: Phase::Closing, inside: None, ..entry });
        assert(self@.objs =~= s.cut_children(obj as int).set_phase(obj as int, Phase::Closing).set_inside(obj as int, None).objs);
        Out::Killed
    }

    fn look(&self, Ghost(core): Ghost<usize>, t: usize, obj: usize) -> (out: Out)
        requires
            self.runs(core, t),
        ensures
            thread_step(self@, core as int, t as int, Event::Look { core, obj }, out, self@),
    {
        if self.has(t, obj) {
            Out::Seen { phase: self.objs[obj].phase, sole: !self.others(t, obj) && !self.has_child(obj) }
        } else {
            Out::Refused(Refusal::NotHeld)
        }
    }

    fn other(&self, Ghost(core): Ghost<usize>, t: usize, obj: usize, from: usize) -> (out: Out)
        requires
            self.runs(core, t),
        ensures
            thread_step(self@, core as int, t as int, Event::Others { core, obj, from }, out, self@),
    {
        if self.has(t, obj) {
            Out::Other { user: self.next_other(t, obj, from) }
        } else {
            Out::Refused(Refusal::NotHeld)
        }
    }

    fn release(&mut self, Ghost(core): Ghost<usize>, t: usize, obj: usize) -> (out: Out)
        requires
            old(self).runs(core, t),
        ensures
            final(self).serials_fit(),
            thread_step(old(self)@, core as int, t as int, Event::Release { core, obj }, out, final(self)@),
    {
        let ghost s = self@;
        if !self.has(t, obj) {
            return Out::Refused(Refusal::NotHeld);
        }
        let entry = self.objs[obj];
        assert(s.objs[obj as int].phase == entry.phase && s.objs[obj as int].parent == entry.parent);
        if entry.phase != Phase::Closing {
            return Out::Refused(Refusal::WrongPhase);
        }
        if self.others(t, obj) {
            return Out::Refused(Refusal::InUse);
        }
        if self.is_inside(t, obj) {
            return Out::Refused(Refusal::Inside);
        }
        if let Some(p) = entry.parent {
            if !self.has(t, p) {
                return Out::Refused(Refusal::BadInstance);
            }
        }
        self.set_pin(t, obj, false);
        let freed = Entry {
            phase: Phase::Free,
            serial: next(entry.serial, entry.count),
            count: Ghost((entry.count@ + 1) as nat),
            parent: None,
            ..entry
        };
        self.set_entry(obj, freed);
        Out::Released
    }
}

} // verus!
