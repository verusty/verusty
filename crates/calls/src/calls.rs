//! The words of this crate: requests, answers, and what is known of each call. No format of any transport.
#[cfg(verus_only)]
use verusty_core::model::{Kind, State};
use verusty_core::thread::Table;
use verusty_space::spaces::*;
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

pub const CORES: usize = 32;
pub const THREADS: usize = 8;
pub const MEMORIES: usize = 256;
pub const SESSIONS: usize = 16;
/// The kinds lie in this order in the table of the core: registrations, sessions, the one instance.
pub const INSTANCE: usize = MEMORIES + SESSIONS;
pub const OBJECTS: usize = INSTANCE + 1;

pub type Threads = Table<CORES, THREADS, OBJECTS>;

pub const PARAMS: usize = 4;

pub const SUCCESS: u32 = 0;
pub const ACCESS_DENIED: u32 = 0xffff_0001;
pub const BAD_PARAMETERS: u32 = 0xffff_0006;
pub const ITEM_NOT_FOUND: u32 = 0xffff_0008;
pub const NOT_SUPPORTED: u32 = 0xffff_000a;
pub const OUT_OF_MEMORY: u32 = 0xffff_000c;
pub const TARGET_DEAD: u32 = 0xffff_3024;
pub const ORIGIN_TEE: u32 = 3;
pub const ORIGIN_TA: u32 = 4;

/// The one TA of stage 2. It has one instance and many sessions, and ends with the last session.
#[derive(Clone, Copy)]
pub struct BuiltIn {
    /// The 16 bytes of the UUID as two little-endian words, as they lie in a message.
    pub uuid: [u64; 2],
    pub ta: Program,
    pub service: Program,
}

/// One parameter.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Param {
    None,
    Value { a: u64, b: u64, input: bool, output: bool },
    /// `size` bytes from byte `offset` of the first page of registration `obj`, which this thread has pinned.
    Memory { obj: usize, offset: u64, size: u64, input: bool, output: bool },
    /// NULL. Its size is always 0.
    Null { input: bool, output: bool },
}

#[derive(Clone, Copy)]
pub enum Request {
    Open { uuid: [u64; 2], params: [Param; PARAMS] },
    Invoke { session: u32, command: u32, params: [Param; PARAMS] },
    Close { session: u32 },
}

impl Request {
    pub open spec fn param(self, i: int) -> Param {
        match self {
            Request::Open { params, .. } => params@[i],
            Request::Invoke { params, .. } => params@[i],
            Request::Close { .. } => Param::None,
        }
    }
}

/// All that a finished call says.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub struct Reply {
    pub ret: u32,
    pub origin: u32,
    /// The handle of a new session, else 0.
    pub session: u32,
    /// For each output: both values, or the size and 0. None: Linux keeps what it had there.
    pub out: [Option<(u64, u64)>; PARAMS],
}

#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Todo {
    /// Go to S-EL0 in this space, with the frame as it is now.
    Run { space: usize },
    /// An interrupt of Linux. The frame is saved. Suspend with `Interrupt`, and `go_on` after the resume.
    Interrupted,
    /// Suspend with an RPC until another thread sends the number of this one. Then `go_on`, which asks again.
    Wait,
    /// Suspend with an RPC that sends the number of `thread`. Then `go_on`.
    Wake { thread: usize },
    Finish(Reply),
}

/// How a request ended. This and the request make the answer, see `reply_of`.
pub ghost enum End {
    /// The TA did not hear of it.
    Kernel { code: u32 },
    /// The TA answered with these registers.
    Said { x: Seq<u64> },
    /// The TA was not created, for its own reason.
    NotCreated { code: u32 },
    Crashed,
}

/// Where a call is.
#[allow(inconsistent_fields)]
pub ghost enum Stage {
    /// Somebody else is in the TA. This thread holds nothing of it, and begins anew when it goes on. `told`: its
    /// wake-up was sent.
    Waits { told: bool },
    /// In the TA, or in the service on its behalf. The only stage in which a thread holds a session or the instance.
    Inside {
        /// Why the TA was entered last, `ENTER_...`.
        entry: u64,
        /// The session, as an object of the core. None for `ENTER_CREATE` and `ENTER_DESTROY`.
        session: Option<int>,
        /// The request is over, and the TA runs for the last time.
        end: Option<(End, u32)>,
        /// The registers of the TA while the service runs.
        calling: Option<Frame>,
        /// Stopped by an interrupt of Linux, with these registers.
        stopped: Option<Frame>,
    },
    /// Out of the TA. It still has to wake these, then it answers. The number is the handle of a new session, or 0.
    Tells { left: Set<int>, end: End, handle: u32 },
}

pub ghost struct Work {
    pub request: Request,
    /// The pages of the registration behind each parameter.
    pub pages: Seq<Seq<u64>>,
    pub stage: Stage,
}

/// What is kept of a session, also after its TA crashed.
pub ghost struct Session {
    /// The TA to which it belongs.
    pub owner: [u64; 2],
    /// What the TA wants to get with each call of this session.
    pub word: u64,
    /// What Linux calls it. The core tells this only once, when it makes the session.
    pub handle: u32,
}

pub ghost struct Calls {
    pub built_in: BuiltIn,
    /// For each thread.
    pub work: Seq<Option<Work>>,
    pub sessions: Seq<Option<Session>>,
    /// The handle of the instance, with which the next open pins it. Linux never sees it.
    pub instance: Option<u32>,
    pub world: World,
}

impl Calls {
    pub open spec fn at(self, thread: int, w: Option<Work>) -> Calls {
        Calls { work: self.work.update(thread, w), ..self }
    }

    pub open spec fn stage(self, thread: int, stage: Stage) -> Calls {
        self.at(thread, Some(Work { stage, ..self.work[thread]->0 }))
    }

    pub open spec fn is_inside(self, thread: int) -> bool {
        self.work[thread] matches Some(w) && w.stage is Inside
    }
}

/// `Table::new` needs these.
pub open spec fn kind_at(o: int) -> Kind {
    if o < MEMORIES { Kind::Memory } else if o < INSTANCE { Kind::Session } else { Kind::Instance }
}

/// The parameters are as the adapter must bring them: each memory is pinned by this thread, `pages` are its pages, and
/// the buffer lies in it.
pub open spec fn params_ready(t: State, thread: int, q: Request, pages: Seq<Seq<u64>>) -> bool {
    &&& pages.len() == PARAMS
    &&& forall|i: int| 0 <= i < PARAMS ==> match #[trigger] q.param(i) {
        Param::Memory { obj, offset, size, .. } => obj < MEMORIES && t.threads[thread].pins[obj as int] && offset + size <= pages[i].len() * PAGE,
        _ => true,
    }
}

/// `lists` give the pages `pages`.
pub open spec fn lists_are<L: PageList>(q: Request, pages: Seq<Seq<u64>>, lists: Seq<Option<L>>) -> bool {
    forall|i: int| 0 <= i < PARAMS ==> (#[trigger] q.param(i) is Memory ==> (lists[i] matches Some(l) && l.good() && l.pages() == pages[i]))
}

} // verus!
