//! The model of threads and of what they keep alive.
//!
//! `step` says which answer and which next state an event may have. One step is what one core does
//! while it holds the lock. An execution is any sequence of steps, so every interleaving is in it.
use vstd::prelude::*;

verus! {

/// Handles and tickets are one 32-bit number: ten bits for the index plus one, so that 0 is never
/// valid, and 22 bits for the serial number. `theorems::numbers_fill_the_register` fixes the sum.
pub const INDEXES: u32 = 1024;
pub const SERIALS: u32 = 0x40_0000;

/// What an object is.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Kind {
    /// Belongs to an instance until that instance dies.
    Session,
    /// A TA in memory.
    Instance,
    /// Normal memory that Linux registered.
    Memory,
}

/// Life of an object: Free, New, Live, Closing, Free. New may go to Closing directly.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Phase {
    Free,
    /// Being made. Only its maker uses it.
    New,
    Live,
    /// Nobody new gets in. The last user clears it away.
    Closing,
}

/// Why a thread stopped.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Reason {
    /// An interrupt that belongs to Linux.
    Interrupt,
    /// A request to Linux. What the number means is up to the adapter; waiting is one of them.
    Rpc(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Run {
    Free,
    /// On this core.
    Running(usize),
    Suspended(Reason),
}

/// The registers that Linux passes when it resumes. Any value is possible.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub struct Answer {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

/// What a core asks for. Linux causes `Enter` and `Resume`. The others come from the kernel, for the
/// thread on this core, but their arguments may come from Linux. So no argument is trusted.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Event {
    /// A new call from Linux.
    Enter { core: usize },
    /// Linux resumes a call. It does not say after what: neither interface has a place for that.
    Resume { core: usize, ticket: u32, answer: Answer },
    Suspend { core: usize, reason: Reason },
    /// The call is complete.
    Exit { core: usize },
    /// Make an object. A session names its instance, which the thread must hold.
    Create { core: usize, kind: Kind, parent: Option<usize> },
    /// The object is complete: others may use it from now on.
    Publish { core: usize, obj: usize },
    /// Use the object with this handle.
    Pin { core: usize, kind: Kind, handle: u32 },
    /// Use the instance of a session that the thread holds.
    PinInstance { core: usize, session: usize },
    /// Go into a TA to run it. Only one thread can be inside, also while it is suspended.
    EnterTa { core: usize, obj: usize },
    /// Come out of the TA.
    LeaveTa { core: usize, obj: usize },
    /// Stop using an object.
    Unpin { core: usize, obj: usize },
    /// Close a session or unregister memory. The caller then holds the object.
    Close { core: usize, kind: Kind, handle: u32 },
    /// The TA in which this thread is crashed. The thread is then outside.
    Kill { core: usize, obj: usize },
    /// In which phase is this object, and does nobody else use it?
    Look { core: usize, obj: usize },
    /// Which other thread uses this object? The first one from number `from` on. This is how a thread
    /// that comes out of a TA finds those who may wait for it.
    Others { core: usize, obj: usize, from: usize },
    /// The last user has cleared the object away. Its index can be used again.
    Release { core: usize, obj: usize },
}

#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Refusal {
    BadCore,
    /// A thread runs on this core already.
    CoreBusy,
    /// No thread runs on this core.
    CoreIdle,
    /// All threads are in use.
    NoThread,
    /// No suspended thread has this ticket now.
    BadTicket,
    /// The thread still holds objects.
    HoldsPins,
    /// All objects of this kind are in use.
    NoObject,
    BadInstance,
    /// No object of this kind has this handle now.
    BadHandle,
    /// The object is not complete yet.
    NotReady,
    /// The object is closing.
    Ended,
    /// The TA of this session has crashed.
    TargetDead,
    AlreadyHeld,
    NotHeld,
    WrongKind,
    WrongPhase,
    /// Others use the object.
    InUse,
    /// Another thread is inside the TA.
    Occupied,
    /// This thread is inside the TA, and must leave it first.
    Inside,
    /// This thread is not inside the TA.
    NotInside,
}

#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Out {
    Refused(Refusal),
    Started { thread: usize },
    /// `answer` is what the thread may see of the registers.
    Resumed { thread: usize, reason: Reason, answer: Option<Answer> },
    Suspended { ticket: u32 },
    Exited,
    Created { obj: usize, handle: u32 },
    Published,
    Pinned { obj: usize },
    Entered,
    Left,
    /// The thread does not hold the object any more. If the object is closing and one user is left,
    /// `wake` is that user: it may wait to be the last.
    Unpinned { wake: Option<usize> },
    /// The thread is the last user and still holds the object, which is closing. It must clear it
    /// away and then release it. If a TA ended in good order, the thread is `inside`, for the last
    /// call into it. If the TA crashed or was never complete, it is not, and nobody gets in again.
    Last { inside: bool },
    CloseBegun { obj: usize },
    Killed,
    Seen { phase: Phase, sole: bool },
    Other { user: Option<usize> },
    Released,
}

pub ghost struct Thread {
    pub run: Run,
    /// How often this slot was resumed.
    pub serial: nat,
    /// For each object: does this thread use it?
    pub pins: Seq<bool>,
}

pub ghost struct Object {
    /// Never changes.
    pub kind: Kind,
    pub phase: Phase,
    /// How often this index was released.
    pub serial: nat,
    /// The instance of a session. None after the instance died.
    pub parent: Option<usize>,
    /// The thread that is inside a TA, running or suspended.
    pub inside: Option<usize>,
}

/// Any number of cores, threads and objects.
pub ghost struct State {
    pub cores: Seq<Option<usize>>,
    pub threads: Seq<Thread>,
    pub objs: Seq<Object>,
}

/// The number that Linux sees for an index and its serial number.
pub open spec fn number(index: int, serial: nat) -> int {
    (serial % (SERIALS as nat)) * INDEXES + index + 1
}

/// The index in such a number.
pub open spec fn index_of(number: u32) -> int {
    number % INDEXES - 1
}

impl Event {
    pub open spec fn core(self) -> int {
        match self {
            Event::Enter { core } => core as int,
            Event::Resume { core, .. } => core as int,
            Event::Suspend { core, .. } => core as int,
            Event::Exit { core } => core as int,
            Event::Create { core, .. } => core as int,
            Event::Publish { core, .. } => core as int,
            Event::Pin { core, .. } => core as int,
            Event::PinInstance { core, .. } => core as int,
            Event::EnterTa { core, .. } => core as int,
            Event::LeaveTa { core, .. } => core as int,
            Event::Unpin { core, .. } => core as int,
            Event::Close { core, .. } => core as int,
            Event::Kill { core, .. } => core as int,
            Event::Look { core, .. } => core as int,
            Event::Others { core, .. } => core as int,
            Event::Release { core, .. } => core as int,
        }
    }
}

impl State {
    pub open spec fn is_thread(self, t: int) -> bool {
        0 <= t < self.threads.len()
    }

    pub open spec fn is_obj(self, o: int) -> bool {
        0 <= o < self.objs.len()
    }

    /// Thread `t` uses object `o`.
    pub open spec fn holds(self, t: int, o: int) -> bool {
        self.is_thread(t) && self.is_obj(o) && self.threads[t].pins[o]
    }

    /// Some thread other than `t` uses `o`.
    pub open spec fn held_by_other(self, t: int, o: int) -> bool {
        exists|u: int| u != t && #[trigger] self.holds(u, o)
    }

    /// Object `k` is a session of instance `o`.
    pub open spec fn is_child(self, k: int, o: int) -> bool {
        self.is_obj(k) && self.objs[k].parent == Some(o as usize)
    }

    pub open spec fn has_child(self, o: int) -> bool {
        exists|k: int| #[trigger] self.is_child(k, o)
    }

    /// The handle names this object now.
    pub open spec fn names(self, handle: u32, kind: Kind) -> bool {
        let o = index_of(handle);
        self.is_obj(o) && self.objs[o].phase != Phase::Free && self.objs[o].kind == kind
            && handle == number(o, self.objs[o].serial)
    }

    /// The ticket names a thread that is suspended now.
    pub open spec fn ticket_fits(self, ticket: u32) -> bool {
        let t = index_of(ticket);
        self.is_thread(t) && self.threads[t].run is Suspended && ticket == number(t, self.threads[t].serial)
    }

    pub open spec fn set_core(self, c: int, thread: Option<usize>) -> State {
        State { cores: self.cores.update(c, thread), ..self }
    }

    pub open spec fn set_run(self, t: int, run: Run) -> State {
        State { threads: self.threads.update(t, Thread { run, ..self.threads[t] }), ..self }
    }

    pub open spec fn set_pin(self, t: int, o: int, pinned: bool) -> State {
        let th = self.threads[t];
        State { threads: self.threads.update(t, Thread { pins: th.pins.update(o, pinned), ..th }), ..self }
    }

    pub open spec fn set_obj(self, o: int, obj: Object) -> State {
        State { objs: self.objs.update(o, obj), ..self }
    }

    pub open spec fn set_phase(self, o: int, phase: Phase) -> State {
        self.set_obj(o, Object { phase, ..self.objs[o] })
    }

    pub open spec fn set_inside(self, o: int, inside: Option<usize>) -> State {
        self.set_obj(o, Object { inside, ..self.objs[o] })
    }

    /// Every session of instance `o` loses it.
    pub open spec fn cut_children(self, o: int) -> State {
        State {
            objs: Seq::new(self.objs.len(), |k: int| if self.is_child(k, o) {
                Object { parent: None, ..self.objs[k] }
            } else {
                self.objs[k]
            }),
            ..self
        }
    }
}

/// All is free. The kinds are chosen here, once.
pub open spec fn init(s: State) -> bool {
    &&& s.cores.len() <= usize::MAX
    &&& s.threads.len() < INDEXES
    &&& s.objs.len() < INDEXES
    &&& forall|c: int| 0 <= c < s.cores.len() ==> #[trigger] s.cores[c] is None
    &&& forall|t: int| 0 <= t < s.threads.len() ==> {
        &&& (#[trigger] s.threads[t]).run == Run::Free
        &&& s.threads[t].serial == 0
        &&& s.threads[t].pins == Seq::new(s.objs.len(), |o: int| false)
    }
    &&& forall|o: int| 0 <= o < s.objs.len() ==> {
        &&& (#[trigger] s.objs[o]).phase == Phase::Free
        &&& s.objs[o].serial == 0
        &&& s.objs[o].parent is None
        &&& s.objs[o].inside is None
    }
}

/// A refusal changes nothing.
pub open spec fn refuse(s: State, why: Refusal, out: Out, z: State) -> bool {
    out == Out::Refused(why) && z == s
}

/// `out` is a possible answer to event `e` in state `s`, and `z` the state after it.
pub open spec fn step(s: State, e: Event, out: Out, z: State) -> bool {
    let c = e.core();
    if c >= s.cores.len() {
        refuse(s, Refusal::BadCore, out, z)
    } else {
        match e {
            Event::Enter { .. } => enter(s, c, out, z),
            Event::Resume { ticket, answer, .. } => resume(s, c, ticket, answer, out, z),
            _ => match s.cores[c] {
                None => refuse(s, Refusal::CoreIdle, out, z),
                Some(t) => thread_step(s, c, t as int, e, out, z),
            },
        }
    }
}

pub open spec fn enter(s: State, c: int, out: Out, z: State) -> bool {
    if s.cores[c] is Some {
        refuse(s, Refusal::CoreBusy, out, z)
    } else if forall|t: int| s.is_thread(t) ==> #[trigger] s.threads[t].run != Run::Free {
        refuse(s, Refusal::NoThread, out, z)
    } else {
        // Any free slot.
        &&& out matches Out::Started { thread }
        &&& s.is_thread(thread as int)
        &&& s.threads[thread as int].run == Run::Free
        &&& z == s.set_core(c, Some(thread)).set_run(thread as int, Run::Running(c as usize))
    }
}

pub open spec fn resume(s: State, c: int, ticket: u32, answer: Answer, out: Out, z: State) -> bool {
    let t = index_of(ticket);
    if s.cores[c] is Some {
        refuse(s, Refusal::CoreBusy, out, z)
    } else if !s.ticket_fits(ticket) {
        refuse(s, Refusal::BadTicket, out, z)
    } else {
        // The reason that was recorded decides, not Linux.
        let reason = s.threads[t].run->Suspended_0;
        // An interrupted thread asked for nothing, so it must not find changed registers.
        let seen = if reason is Rpc { Some(answer) } else { None };
        &&& out == Out::Resumed { thread: t as usize, reason, answer: seen }
        &&& z == State {
            cores: s.cores.update(c, Some(t as usize)),
            threads: s.threads.update(
                t,
                // The new serial number makes the ticket worthless.
                Thread { run: Run::Running(c as usize), serial: s.threads[t].serial + 1, ..s.threads[t] },
            ),
            ..s
        }
    }
}

/// Events of thread `t`, which runs on core `c`.
pub open spec fn thread_step(s: State, c: int, t: int, e: Event, out: Out, z: State) -> bool {
    match e {
        Event::Suspend { reason, .. } => {
            &&& out matches Out::Suspended { ticket }
            &&& ticket == number(t, s.threads[t].serial)
            &&& z == s.set_core(c, None).set_run(t, Run::Suspended(reason))
        },
        Event::Exit { .. } => if exists|o: int| #[trigger] s.holds(t, o) {
            refuse(s, Refusal::HoldsPins, out, z)
        } else {
            &&& out == Out::Exited
            &&& z == s.set_core(c, None).set_run(t, Run::Free)
        },
        Event::Create { kind, parent, .. } => create(s, t, kind, parent, out, z),
        Event::Publish { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                refuse(s, Refusal::NotHeld, out, z)
            } else if s.objs[o].phase != Phase::New {
                refuse(s, Refusal::WrongPhase, out, z)
            } else {
                out == Out::Published && z == s.set_phase(o, Phase::Live)
            }
        },
        Event::Pin { kind, handle, .. } => {
            let o = index_of(handle);
            if !s.names(handle, kind) {
                refuse(s, Refusal::BadHandle, out, z)
            } else if s.holds(t, o) {
                refuse(s, Refusal::AlreadyHeld, out, z)
            } else if s.objs[o].phase == Phase::New {
                refuse(s, Refusal::NotReady, out, z)
            } else if s.objs[o].phase == Phase::Closing {
                refuse(s, Refusal::Ended, out, z)
            } else {
                out == Out::Pinned { obj: o as usize } && z == s.set_pin(t, o, true)
            }
        },
        Event::PinInstance { session, .. } => {
            let k = session as int;
            if !s.holds(t, k) {
                refuse(s, Refusal::NotHeld, out, z)
            } else if s.objs[k].kind != Kind::Session {
                refuse(s, Refusal::WrongKind, out, z)
            } else {
                match s.objs[k].parent {
                    None => refuse(s, Refusal::TargetDead, out, z),
                    Some(o) => if s.holds(t, o as int) {
                        refuse(s, Refusal::AlreadyHeld, out, z)
                    } else {
                        out == Out::Pinned { obj: o } && z == s.set_pin(t, o as int, true)
                    },
                }
            }
        },
        Event::EnterTa { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                refuse(s, Refusal::NotHeld, out, z)
            } else if s.objs[o].kind != Kind::Instance {
                refuse(s, Refusal::WrongKind, out, z)
            } else if s.objs[o].inside == Some(t as usize) {
                refuse(s, Refusal::Inside, out, z)
            } else if s.objs[o].phase == Phase::Closing {
                refuse(s, Refusal::Ended, out, z)
            } else if s.objs[o].inside is Some {
                refuse(s, Refusal::Occupied, out, z)
            } else {
                out == Out::Entered && z == s.set_inside(o, Some(t as usize))
            }
        },
        Event::LeaveTa { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                refuse(s, Refusal::NotHeld, out, z)
            } else if s.objs[o].inside != Some(t as usize) {
                refuse(s, Refusal::NotInside, out, z)
            } else {
                out == Out::Left && z == s.set_inside(o, None)
            }
        },
        Event::Unpin { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                refuse(s, Refusal::NotHeld, out, z)
            } else if s.objs[o].inside == Some(t as usize) {
                refuse(s, Refusal::Inside, out, z)
            } else if stays_without(s, t, o) {
                &&& out matches Out::Unpinned { wake }
                &&& wakes(z, o, wake)
                &&& z == s.set_pin(t, o, false)
            } else {
                // A live instance: the TA may run once more, to end in good order.
                let last_call = s.objs[o].phase == Phase::Live;
                &&& out == Out::Last { inside: last_call }
                &&& z == s.set_phase(o, Phase::Closing).set_inside(o, if last_call { Some(t as usize) } else { None })
            }
        },
        Event::Close { kind, handle, .. } => {
            let o = index_of(handle);
            if kind == Kind::Instance {
                refuse(s, Refusal::WrongKind, out, z)
            } else if !s.names(handle, kind) {
                refuse(s, Refusal::BadHandle, out, z)
            } else if s.holds(t, o) {
                refuse(s, Refusal::AlreadyHeld, out, z)
            } else if s.objs[o].phase == Phase::New {
                refuse(s, Refusal::NotReady, out, z)
            } else if s.objs[o].phase == Phase::Closing {
                refuse(s, Refusal::Ended, out, z)
            } else {
                &&& out == Out::CloseBegun { obj: o as usize }
                &&& z == s.set_pin(t, o, true).set_phase(o, Phase::Closing)
            }
        },
        Event::Kill { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                refuse(s, Refusal::NotHeld, out, z)
            } else if s.objs[o].kind != Kind::Instance {
                refuse(s, Refusal::WrongKind, out, z)
            } else if s.objs[o].inside != Some(t as usize) {
                refuse(s, Refusal::NotInside, out, z)
            } else {
                out == Out::Killed && z == s.cut_children(o).set_phase(o, Phase::Closing).set_inside(o, None)
            }
        },
        Event::Look { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                refuse(s, Refusal::NotHeld, out, z)
            } else {
                &&& out == Out::Seen { phase: s.objs[o].phase, sole: !s.held_by_other(t, o) && !s.has_child(o) }
                &&& z == s
            }
        },
        Event::Others { obj, from, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                refuse(s, Refusal::NotHeld, out, z)
            } else {
                &&& out matches Out::Other { user }
                &&& next_user(s, t, o, from as int, user)
                &&& z == s
            }
        },
        Event::Release { obj, .. } => {
            let o = obj as int;
            if !s.holds(t, o) {
                refuse(s, Refusal::NotHeld, out, z)
            } else if s.objs[o].phase != Phase::Closing {
                refuse(s, Refusal::WrongPhase, out, z)
            } else if s.held_by_other(t, o) {
                refuse(s, Refusal::InUse, out, z)
            } else if s.objs[o].inside == Some(t as usize) {
                refuse(s, Refusal::Inside, out, z)
            } else if s.objs[o].parent matches Some(p) && !s.holds(t, p as int) {
                // Else an instance could lose its last session with nobody there to clear it away.
                refuse(s, Refusal::BadInstance, out, z)
            } else {
                &&& out == Out::Released
                &&& z == s.set_pin(t, o, false).set_obj(
                    o,
                    // The new serial number makes old handles worthless.
                    Object { phase: Phase::Free, serial: s.objs[o].serial + 1, parent: None, ..s.objs[o] },
                )
            }
        },
        // Not events of a running thread, see `step`.
        Event::Enter { .. } | Event::Resume { .. } => false,
    }
}

/// Object `o`, which `t` holds, needs no clearing away when `t` leaves it: others use it, or it is a
/// live session or registration, which stays until it is closed.
pub open spec fn stays_without(s: State, t: int, o: int) -> bool {
    ||| s.held_by_other(t, o)
    ||| s.has_child(o)
    ||| s.objs[o].phase == Phase::Live && s.objs[o].kind != Kind::Instance
}

/// `wake` is the only user of `o`, if `o` is closing and has exactly one. This thread may wait to
/// release the object, or to be alone with it.
pub open spec fn wakes(s: State, o: int, wake: Option<usize>) -> bool {
    match wake {
        Some(u) => s.objs[o].phase == Phase::Closing && forall|v: int| #[trigger] s.holds(v, o) <==> v == u,
        // Nobody, or at least two.
        None => s.objs[o].phase == Phase::Closing ==> forall|u: int| #[trigger]
            s.holds(u, o) ==> exists|v: int| v != u && #[trigger] s.holds(v, o),
    }
}

/// `next` is the first thread from number `from` on, other than `t`, that uses `o`.
pub open spec fn next_user(s: State, t: int, o: int, from: int, next: Option<usize>) -> bool {
    match next {
        Some(u) => {
            &&& from <= u && u != t && s.holds(u as int, o)
            &&& forall|v: int| from <= v < u && v != t ==> !#[trigger] s.holds(v, o)
        },
        None => forall|v: int| from <= v && v != t ==> !#[trigger] s.holds(v, o),
    }
}

pub open spec fn create(s: State, t: int, kind: Kind, parent: Option<usize>, out: Out, z: State) -> bool {
    let good_parent = match parent {
        None => kind != Kind::Session,
        Some(p) => kind == Kind::Session && s.holds(t, p as int) && s.objs[p as int].kind == Kind::Instance
            && s.objs[p as int].phase == Phase::Live,
    };
    if !good_parent {
        refuse(s, Refusal::BadInstance, out, z)
    } else if forall|o: int| s.is_obj(o) && s.objs[o].kind == kind ==> #[trigger] s.objs[o].phase != Phase::Free {
        refuse(s, Refusal::NoObject, out, z)
    } else {
        // Any free object of the kind.
        &&& out matches Out::Created { obj, handle }
        &&& s.is_obj(obj as int)
        &&& s.objs[obj as int].kind == kind
        &&& s.objs[obj as int].phase == Phase::Free
        &&& handle == number(obj as int, s.objs[obj as int].serial)
        &&& z == s.set_pin(t, obj as int, true).set_obj(
            obj as int,
            Object { phase: Phase::New, parent, ..s.objs[obj as int] },
        )
    }
}

/// What may happen, from the start, for any order of events: `events[i]` leads from `states[i]` to
/// `states[i + 1]` and is answered by `outs[i]`.
pub ghost struct Execution {
    pub states: Seq<State>,
    pub events: Seq<Event>,
    pub outs: Seq<Out>,
}

impl Execution {
    pub open spec fn valid(self) -> bool {
        &&& self.states.len() == self.events.len() + 1
        &&& self.outs.len() == self.events.len()
        &&& init(self.states[0])
        &&& forall|i: int| 0 <= i < self.events.len() ==> self.step_at(i)
    }

    pub open spec fn step_at(self, i: int) -> bool {
        step(self.states[i], self.events[i], self.outs[i], self.states[i + 1])
    }

    /// How often thread slot `t` was resumed in the first `n` steps.
    pub open spec fn resumes(self, t: int, n: int) -> nat
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            self.resumes(t, n - 1) + if self.outs[n - 1] matches Out::Resumed { thread, .. } && thread == t { 1nat } else { 0 }
        }
    }

    /// How often object `o` was released in the first `n` steps.
    pub open spec fn releases(self, o: int, n: int) -> nat
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            self.releases(o, n - 1) + if self.events[n - 1] matches Event::Release { obj, .. } && obj == o
                && self.outs[n - 1] == Out::Released { 1nat } else { 0 }
        }
    }
}

} // verus!
