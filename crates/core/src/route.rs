//! A small trial of the way to several cores, with 2 cores and 2 threads. Not used by the kernel.
//!
//! `Table::step` is proven for a caller that has the table to itself. Here the table sits behind a
//! lock, each core comes when it likes, and the saved registers of a thread, one number here, lie
//! outside of the table. Shown is:
//!
//! - all steps through the lock, of all cores, form one execution of the model. Each core keeps
//!   the execution up to its last step, with every answer in it, and of what any two cores keep,
//!   one is always the beginning of the other (`one_history`);
//! - between two of its steps, a core still knows which thread it runs;
//! - only the core that runs a thread can touch the registers of the thread, without the lock. So
//!   of two resumes with one ticket only one gets them.
//!
//! The lock does not wait: a core that finds it taken is told so. A real one tries again.
// To a normal build, tokens and proofs look unused.
#![allow(dead_code, unused_variables)]

#[cfg(verus_only)]
use crate::invariant::*;
use crate::model::*;
#[cfg(verus_only)]
use crate::theorems::*;
use crate::thread::Table;
use vstd::atomic_ghost::*;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostPersistentSubmap, GhostPointsTo};
use vstd::resource::Loc;

verus! {

type Small = Table<2, 2, 3>;

/// Names of the parts, to tell permissions apart.
pub ghost struct Names {
    table: CellId,
    registers: Seq<CellId>,
    cores: Loc,
    log: Loc,
    /// The state from which everything began.
    start: State,
}

/// One step of the execution, as the log keeps it: event, answer, and the state after it.
pub ghost struct Moment {
    event: Event,
    out: Out,
    state: State,
}

/// The log has exactly the steps of `x`.
spec fn logs(log: Map<int, Moment>, x: Execution) -> bool {
    &&& forall|i: int| #[trigger] log.contains_key(i) <==> 0 <= i < x.events.len()
    &&& forall|i: int| 0 <= i < x.events.len() ==> #[trigger] log[i] == moment(x, i)
}

spec fn moment(x: Execution, i: int) -> Moment {
    Moment { event: x.events[i], out: x.outs[i], state: x.states[i + 1] }
}

/// `x` is the beginning of `y`, or all of it.
pub open spec fn begins(x: Execution, y: Execution) -> bool {
    &&& x.states.is_prefix_of(y.states)
    &&& x.events.is_prefix_of(y.events)
    &&& x.outs.is_prefix_of(y.outs)
}

/// What the lock protects.
pub tracked struct Protected {
    table: PointsTo<Small>,
    /// The registers of all threads that do not run.
    registers: Map<int, PointsTo<u64>>,
    /// Who runs where. Each core has the token for its own entry, so nobody else can change it.
    cores: GhostMapAuth<int, Option<usize>>,
    /// All that happened so far, also as a log to which steps can only be added.
    ghost history: Execution,
    log: GhostMapAuth<int, Moment>,
    /// The same log, in a form that can be copied and stays true for ever.
    copy: GhostPersistentSubmap<int, Moment>,
}

/// What a core keeps when it does not hold the lock.
pub tracked struct Core {
    /// The entry of this core in `Protected::cores`.
    runs: GhostPointsTo<int, Option<usize>>,
    /// The registers of the thread that runs here.
    registers: Option<PointsTo<u64>>,
    /// What had happened when this core last held the lock, and the proof of it.
    ghost history: Execution,
    copy: GhostPersistentSubmap<int, Moment>,
}

impl Protected {
    spec fn wf(self, n: Names) -> bool {
        let s = self.table.value()@;
        &&& self.table.id() == n.table
        &&& self.table.value().wf()
        &&& self.history.valid()
        &&& self.history.states.last() == s
        &&& self.history.states[0] == n.start
        &&& self.log.id() == n.log
        &&& self.copy.id() == n.log
        &&& logs(self.log@, self.history)
        &&& logs(self.copy@, self.history)
        &&& s.cores.len() == 2
        &&& s.threads.len() == 2
        &&& self.cores.id() == n.cores
        &&& forall|c: int|
            #![trigger s.cores[c]]
            #![trigger self.cores@.contains_key(c)]
            0 <= c < 2 ==> self.cores@.contains_key(c) && self.cores@[c] == s.cores[c]
        &&& forall|t: int| 0 <= t < 2 && !((#[trigger] s.threads[t]).run is Running) ==> {
            &&& self.registers.contains_key(t)
            &&& self.registers[t].id() == n.registers[t]
        }
    }
}

impl Core {
    /// The thread that runs here.
    pub closed spec fn thread(self) -> Option<usize> {
        self.runs.value()
    }

    /// The registers of that thread.
    pub closed spec fn saved(self) -> u64 {
        *self.registers->Some_0.value()
    }

    /// All steps of all cores, up to the last step of this one.
    pub closed spec fn history(self) -> Execution {
        self.history
    }

    pub closed spec fn wf(self, n: Names, c: int) -> bool {
        &&& self.history.valid()
        &&& self.history.states[0] == n.start
        &&& self.copy.id() == n.log
        &&& logs(self.copy@, self.history)
        &&& self.runs.id() == n.cores
        &&& self.runs.key() == c
        &&& self.thread() matches Some(t) ==> {
            &&& t < 2
            &&& self.registers is Some
            &&& self.registers->Some_0.id() == n.registers[t as int]
        }
    }
}

pub struct LockPredicate;

impl AtomicInvariantPredicate<Names, bool, Option<Protected>> for LockPredicate {
    closed spec fn atomic_inv(n: Names, taken: bool, p: Option<Protected>) -> bool {
        if taken { p is None } else { p is Some && p->Some_0.wf(n) }
    }
}

pub struct Shared {
    taken: AtomicBool<Names, Option<Protected>, LockPredicate>,
    table: PCell<Small>,
    registers: [PCell<u64>; 2],
}

impl Shared {
    pub closed spec fn names(&self) -> Names {
        self.taken.constant()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.taken.well_formed()
        &&& self.names().table == self.table.id()
        &&& self.names().registers.len() == 2
        &&& forall|t: int| 0 <= t < 2 ==> self.names().registers[t] == (#[trigger] self.registers@[t]).id()
    }

    pub fn new() -> (r: (Self, Tracked<Core>, Tracked<Core>))
        ensures
            r.0.wf(),
            r.1@.wf(r.0.names(), 0),
            r.2@.wf(r.0.names(), 1),
            r.1@.thread() is None,
            r.2@.thread() is None,
    {
        let small: Small = Table::new([Kind::Instance, Kind::Session, Kind::Memory]);
        let ghost s = small@;
        let (table, Tracked(table_perm)) = PCell::new(small);
        let (r0, Tracked(p0)) = PCell::new(0u64);
        let (r1, Tracked(p1)) = PCell::new(0u64);
        let tracked mut perms = Map::<int, PointsTo<u64>>::tracked_empty();
        let tracked mut cores;
        let tracked mut c0;
        let tracked mut c1;
        let tracked protected;
        let ghost names;
        proof {
            perms.tracked_insert(0, p0);
            perms.tracked_insert(1, p1);
            let tracked (log, _) = GhostMapAuth::<int, Moment>::new(Map::empty());
            let tracked copy = log.empty().persist();
            let tracked (auth, _) = GhostMapAuth::<int, Option<usize>>::new(Map::empty());
            cores = auth;
            let history = Execution { states: seq![s], events: seq![], outs: seq![] };
            c0 = Core { runs: cores.insert(0, None), registers: None, history, copy: copy.duplicate() };
            c1 = Core { runs: cores.insert(1, None), registers: None, history, copy: copy.duplicate() };
            names = Names {
                table: table.id(),
                registers: seq![r0.id(), r1.id()],
                cores: cores.id(),
                log: log.id(),
                start: s,
            };
            protected = Protected { table: table_perm, registers: perms, cores, history, log, copy };
        }
        let taken = AtomicBool::new(Ghost(names), false, Tracked(Some(protected)));
        (Shared { taken, table, registers: [r0, r1] }, Tracked(c0), Tracked(c1))
    }

    /// One event from the core that has the token `me`. None if another core holds the lock.
    pub fn step(&self, e: Event, Tracked(me): Tracked<&mut Core>) -> (r: Option<Out>)
        requires
            self.wf(),
            e.core() < 2,
            old(me).wf(self.names(), e.core()),
        ensures
            final(me).wf(self.names(), e.core()),
            match r {
                None => *final(me) == *old(me),
                // The one execution goes on. This event is its last so far.
                Some(out) => {
                    let (old_x, x) = (old(me).history(), final(me).history());
                    let n = x.events.len() - 1;
                    &&& x.valid()
                    &&& begins(old_x, x)
                    &&& old_x.events.len() <= n
                    &&& x.events[n] == e
                    &&& x.outs[n] == out
                    &&& inv(x.states[n])
                    &&& step(x.states[n], e, out, x.states[n + 1])
                    &&& x.states[n].cores.len() == 2
                    &&& x.states[n].cores[e.core()] == old(me).thread()
                    &&& x.states[n + 1].cores[e.core()] == final(me).thread()
                },
            },
            // A thread that goes on running here keeps its registers.
            old(me).thread() is Some && final(me).thread() is Some ==> {
                &&& final(me).thread() == old(me).thread()
                &&& final(me).saved() == old(me).saved()
            },
    {
        let tracked mut got: Option<Protected> = None;
        let free = atomic_with_ghost!(&self.taken => compare_exchange(false, true); returning r; ghost p => {
            if r is Ok {
                got = p;
                p = None;
            }
        });
        if free.is_err() {
            return None;
        }
        let tracked mut p = got.tracked_unwrap();
        let ghost s = p.table.value()@;
        let ghost c = e.core();
        proof {
            p.table.value().wf_gives_inv();
            me.runs.agree(&p.cores);
            // What this core remembers is the beginning of all that happened.
            me.copy.agree(&p.log);
            remembered_is_a_beginning(me.copy@, me.history, p.log@, p.history);
        }
        let table = self.table.borrow_mut(Tracked(&mut p.table));
        let out = table.step(e);
        proof {
            let z = p.table.value()@;
            p.table.value().wf_gives_inv();
            assert(step(s, e, out, z));
            let before = p.history;
            p.history = execution_goes_on(before, e, out, z);
            let n = before.events.len() as int;
            assert(!p.log@.contains_key(n));
            let tracked entry = p.log.insert(n, Moment { event: e, out, state: z });
            p.copy.combine_points_to(entry.persist());
            assert forall|i: int| 0 <= i < n implies #[trigger] moment(p.history, i) == moment(before, i) by {}
            assert(logs(p.log@, p.history));
            assert(logs(p.copy@, p.history));
            me.history = p.history;
            me.copy = p.copy.duplicate();
            events_move_registers(s, e, out, z);
            match out {
                Out::Started { .. } | Out::Resumed { .. } => {
                    let t = z.cores[c]->Some_0 as int;
                    me.registers = Some(p.registers.tracked_remove(t));
                    me.runs.update(&mut p.cores, z.cores[c]);
                },
                Out::Suspended { .. } | Out::Exited => {
                    let t = s.cores[c]->Some_0 as int;
                    p.registers.tracked_insert(t, me.registers.tracked_take());
                    me.runs.update(&mut p.cores, None);
                },
                _ => {},
            }
            assert(p.wf(self.names()));
        }
        assert(p.history.valid() && p.history.states.last() == p.table.value()@);
        atomic_with_ghost!(&self.taken => store(false); ghost q => {
            q = Some(p);
        });
        Some(out)
    }

    /// Writes the registers of the thread that runs on this core. No lock is needed.
    pub fn save(&self, t: usize, value: u64, Tracked(me): Tracked<&mut Core>, Ghost(c): Ghost<int>)
        requires
            self.wf(),
            old(me).wf(self.names(), c),
            old(me).thread() == Some(t),
        ensures
            final(me).wf(self.names(), c),
            final(me).thread() == Some(t),
            final(me).saved() == value,
            final(me).history() == old(me).history(),
    {
        let tracked perm = me.registers.tracked_borrow_mut();
        self.registers[t].write(Tracked(perm), value);
    }
}

/// The steps that a core remembers, all of which are in the log, are the first ones in it.
proof fn remembered_is_a_beginning(part: Map<int, Moment>, x: Execution, all: Map<int, Moment>, y: Execution)
    requires
        x.valid(),
        y.valid(),
        x.states[0] == y.states[0],
        logs(part, x),
        logs(all, y),
        part <= all,
    ensures
        begins(x, y),
{
    assert forall|i: int| 0 <= i < x.events.len() implies i < y.events.len() && moment(x, i) == moment(y, i) by {
        assert(part.contains_key(i));
        assert(all.contains_key(i) && part[i] == all[i]);
    }
    if x.events.len() > 0 {
        assert(moment(x, x.events.len() - 1) == moment(y, x.events.len() - 1));
    }
    assert forall|i: int| 0 <= i < x.states.len() implies x.states[i] == y.states[i] by {
        if i > 0 {
            assert(moment(x, i - 1) == moment(y, i - 1));
        }
    }
    assert forall|i: int| 0 <= i < x.events.len() implies x.events[i] == y.events[i] && x.outs[i] == y.outs[i] by {
        assert(moment(x, i) == moment(y, i));
    }
}

/// What two cores remember belongs to one execution: whoever was later knows all that the other
/// knows, in the same order and with the same answers.
pub proof fn one_history(tracked a: &Core, tracked b: &Core, n: Names, c: int, d: int)
    requires
        a.wf(n, c),
        b.wf(n, d),
    ensures
        begins(a.history(), b.history()) || begins(b.history(), a.history()),
{
    let tracked mut copy = a.copy.duplicate();
    copy.intersection_agrees(&b.copy);
    let (x, y) = (a.history, b.history);
    if x.events.len() <= y.events.len() {
        assert(a.copy@ <= b.copy@);
        remembered_is_a_beginning(a.copy@, x, b.copy@, y);
    } else {
        assert(b.copy@ <= a.copy@);
        remembered_is_a_beginning(b.copy@, y, a.copy@, x);
    }
}

/// Only four answers change who runs, and each moves one thread onto this core or off it.
proof fn events_move_registers(s: State, e: Event, out: Out, z: State)
    requires
        inv(s),
        step(s, e, out, z),
        e.core() < s.cores.len(),
    ensures
        z.cores.len() == s.cores.len(),
        z.threads.len() == s.threads.len(),
        forall|d: int| 0 <= d < s.cores.len() && d != e.core() ==> #[trigger] z.cores[d] == s.cores[d],
        match out {
            Out::Started { thread } | Out::Resumed { thread, .. } => {
                &&& s.is_thread(thread as int)
                &&& s.cores[e.core()] is None
                &&& z.cores[e.core()] == Some(thread)
                &&& !(s.threads[thread as int].run is Running)
                &&& forall|t: int| s.is_thread(t) && t != thread ==> #[trigger] z.threads[t] == s.threads[t]
                &&& z.threads[thread as int].run is Running
            },
            Out::Suspended { .. } | Out::Exited => {
                &&& s.cores[e.core()] is Some
                &&& z.cores[e.core()] is None
                &&& forall|t: int| s.is_thread(t) && t != s.cores[e.core()]->Some_0 ==> #[trigger] z.threads[t]
                    == s.threads[t]
            },
            _ => {
                &&& z.cores == s.cores
                &&& forall|t: int| s.is_thread(t) ==> (#[trigger] z.threads[t]).run == s.threads[t].run
            },
        },
{
}

/// How a core uses it: resume, work on the registers without the lock, suspend. The suspend cannot
/// be refused, because the core knows that its thread still runs, whatever happened in between.
fn resume_and_suspend(shared: &Shared, ticket: u32, answer: Answer, Tracked(me): Tracked<&mut Core>)
    requires
        shared.wf(),
        old(me).wf(shared.names(), 1),
        old(me).thread() is None,
    ensures
        final(me).wf(shared.names(), 1),
{
    let first = shared.step(Event::Resume { core: 1, ticket, answer }, Tracked(me));
    if let Some(Out::Resumed { thread, .. }) = first {
        shared.save(thread, 7, Tracked(me), Ghost(1));
        let second = shared.step(Event::Suspend { core: 1, reason: Reason::Interrupt }, Tracked(me));
        match second {
            // Another core holds the lock. A real lock waits.
            None => assert(me.saved() == 7),
            Some(out) => assert(out is Suspended && me.thread() is None),
        }
    }
}

} // verus!
