//! What each step does, as relations between the states before and after it. `tas` is proven to do this, and the
//! adapter uses nothing else. Only specifications and proofs.
use crate::calls::*;
use verusty_core::invariant::inv;
use verusty_core::model::*;
use verusty_space::hardware::Done;
use verusty_space::spaces::*;
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

// ---- The state between two steps

/// The table of the core and the calls belong together. True whenever the lock is free, and before and after each step.
pub open spec fn fits(t: State, v: Calls) -> bool {
    &&& t.cores.len() == CORES && t.threads.len() == THREADS && t.objs.len() == OBJECTS
    &&& forall|u: int| 0 <= u < THREADS ==> (#[trigger] t.threads[u]).pins.len() == OBJECTS
    &&& forall|o: int| 0 <= o < OBJECTS ==> (#[trigger] t.objs[o]).kind == kind_at(o)
    &&& v.work.len() == THREADS && v.sessions.len() == SESSIONS
    &&& v.world.sound()
    &&& forall|u: int| 0 <= u < THREADS ==> #[trigger] thread_fits(t, v, u)
    &&& forall|o: int| MEMORIES <= o < INSTANCE ==> #[trigger] session_fits(t, v, o)
    &&& instance_fits(t, v)
}

pub open spec fn thread_fits(t: State, v: Calls, u: int) -> bool {
    match v.work[u] {
        None => holds_only(t, u, None, false),
        Some(w) => {
            &&& t.threads[u].run != Run::Free
            &&& params_ready(t, u, w.request, w.pages)
            &&& match w.stage {
                // Whoever waits holds nothing of the TA, so nobody waits for it. And it will be woken: either that was
                // done, or somebody is in the TA, or somebody still has it on his list. Neither of these two waits.
                Stage::Waits { told } => holds_only(t, u, None, false) && (told || t.objs[INSTANCE as int].inside is Some || exists|x: int|
                    0 <= x < THREADS && #[trigger] has_to_wake(v, x, u)),
                Stage::Tells { left, .. } => holds_only(t, u, None, false) && forall|x: int| #[trigger] left.contains(x) ==> 0 <= x < THREADS && x != u,
                Stage::Inside { entry, session, end, .. } => {
                    &&& holds_only(t, u, session, true)
                    &&& t.objs[INSTANCE as int].inside == Some(u as usize)
                    &&& t.objs[INSTANCE as int].phase == if entry == ENTER_CREATE { Phase::New } else if entry == ENTER_DESTROY { Phase::Closing } else { Phase::Live }
                    &&& end is Some <==> entry == ENTER_DESTROY
                    &&& match w.request {
                        _ if entry == ENTER_DESTROY => session is None,
                        Request::Open { .. } => entry == ENTER_CREATE && session is None || entry == ENTER_OPEN && has_session(t, session, Phase::New),
                        Request::Invoke { session: h, .. } => entry == ENTER_INVOKE && has_session(t, session, Phase::Live) && t.names(h, Kind::Session)
                            && session == Some(index_of(h)),
                        Request::Close { .. } => entry == ENTER_CLOSE && has_session(t, session, Phase::Closing),
                    }
                },
            }
        },
    }
}

/// Of sessions and the instance, thread `u` uses exactly these.
pub open spec fn holds_only(t: State, u: int, session: Option<int>, instance: bool) -> bool {
    forall|o: int| MEMORIES <= o < OBJECTS ==> (#[trigger] t.threads[u].pins[o] <==> session == Some(o) || instance && o == INSTANCE)
}

pub open spec fn has_session(t: State, session: Option<int>, phase: Phase) -> bool {
    session matches Some(o) && MEMORIES <= o < INSTANCE && t.objs[o].phase == phase && t.objs[o].parent == Some(INSTANCE)
}

pub open spec fn has_to_wake(v: Calls, x: int, u: int) -> bool {
    v.work[x] matches Some(w) && w.stage matches Stage::Tells { left, .. } && left.contains(u)
}

pub open spec fn session_fits(t: State, v: Calls, o: int) -> bool {
    &&& v.sessions[o - MEMORIES] is Some <==> t.objs[o].phase != Phase::Free
    &&& v.sessions[o - MEMORIES] matches Some(s) ==> s.owner == v.built_in.uuid && t.names(s.handle, Kind::Session) && index_of(s.handle) == o
}

pub open spec fn instance_fits(t: State, v: Calls) -> bool {
    let o = t.objs[INSTANCE as int];
    let w = v.world;
    &&& w.ready
    &&& match v.instance {
        Some(h) => t.names(h, Kind::Instance),
        None => o.phase == Phase::Free,
    }
    &&& v.built_in.ta.fits(w.image) && v.built_in.service.fits(w.image) && v.built_in.service.zero >= 2
    // So `build` always finds enough.
    &&& v.built_in.ta.own() + v.built_in.service.own() <= SECURE_PAGES
    // No instance: no page, no table entry. What the TLBs know follows, see `old_entries_are_gone`.
    &&& if o.phase == Phase::Free {
        w.program[TA as int] is None && w.program[SERVICE as int] is None && o.inside is None
    } else {
        w.program[TA as int] == Some(v.built_in.ta) && w.program[SERVICE as int] == Some(v.built_in.service)
    }
    // A thread in the TA is one of ours, and with nobody in it the TA is whole.
    &&& o.inside matches Some(u) ==> u < THREADS && v.is_inside(u as int)
    &&& o.inside is None ==> o.phase == Phase::Free || o.phase == Phase::Live
    // The TA sees memory of Linux only while a call with it runs, and exactly what this call named. The service never.
    &&& w.shared[TA as int] == shared_now(t, v)
    &&& forall|i: int| 0 <= i < PLACES ==> #[trigger] w.shared[SERVICE as int][i] is None
}

pub open spec fn shared_now(t: State, v: Calls) -> Seq<Option<Shared>> {
    Seq::new(PLACES as nat, |i: int| match t.objs[INSTANCE as int].inside {
        Some(u) => match v.work[u as int]->0.stage {
            Stage::Inside { entry, .. } if entry == ENTER_OPEN || entry == ENTER_INVOKE => share_of(v.work[u as int]->0, i),
            _ => None,
        },
        None => None,
    })
}

/// Size 0 shows nothing.
pub open spec fn share_of(w: Work, i: int) -> Option<Shared> {
    match w.request.param(i) {
        Param::Memory { obj, offset, size, output, .. } if size > 0 => Some(shared_part(obj as int, w.pages[i], offset, size, output)),
        _ => None,
    }
}

// ---- What a program finds in its registers

/// The type of a parameter as GlobalPlatform numbers it.
pub open spec fn type_of(p: Param) -> int {
    let way = |input: bool, output: bool| (if input { 1int } else { 0 }) + if output { 2int } else { 0 };
    match p {
        Param::None => 0,
        Param::Value { input, output, .. } => way(input, output),
        Param::Memory { input, output, .. } => 4 + way(input, output),
        Param::Null { input, output } => 4 + way(input, output),
    }
}

pub open spec fn types_of(q: Request) -> int {
    type_of(q.param(0)) + 0x10 * type_of(q.param(1)) + 0x100 * type_of(q.param(2)) + 0x1000 * type_of(q.param(3))
}

/// Both values, or address and size. NULL is 0, and an empty buffer is an address that leads nowhere.
pub open spec fn words_of(q: Request, i: int) -> (u64, u64) {
    match q.param(i) {
        Param::None | Param::Null { .. } => (0, 0),
        Param::Value { a, b, .. } => (a, b),
        Param::Memory { offset, size, .. } => ((place_start(i) + offset % PAGE) as u64, size),
    }
}

/// x0 to x11 when the TA is entered. Parameters only for open and invoke.
pub open spec fn entry_words(v: Calls, w: Work, entry: u64, session: Option<int>) -> Seq<u64> {
    let q = w.request;
    let word = if entry == ENTER_INVOKE || entry == ENTER_CLOSE { v.sessions[session->0 - MEMORIES]->0.word } else { 0 };
    let command = if entry == ENTER_INVOKE { q->Invoke_command as u64 } else { 0 };
    if entry == ENTER_OPEN || entry == ENTER_INVOKE {
        seq![entry, word, command, types_of(q) as u64] + Seq::new(8, |k: int| if k % 2 == 0 { words_of(q, k / 2).0 } else { words_of(q, k / 2).1 })
    } else {
        seq![entry, word]
    }
}

pub open spec fn ta_entered(v: Calls, thread: int, f: Frame) -> bool {
    let w = v.work[thread]->0;
    let p = v.built_in.ta;
    w.stage matches Stage::Inside { entry, session, .. } && fresh(f, p.entry as int, p.top(), entry_words(v, w, entry, session))
}

/// The two pages of the service for input and output, as numbers among its own pages.
pub open spec fn service_page(p: Program, output: bool) -> int {
    p.data + if output { 1int } else { 0 }
}

/// x0 to x8: why, four words from the TA, address and length of the input, address and size of the room for output.
pub open spec fn service_words(p: Program, f: Frame) -> Seq<u64> {
    seq![
        ENTER_SERVE, f.x@[0], f.x@[1], f.x@[2], f.x@[3],
        p.own_at(service_page(p, false)) as u64, f.x@[5],
        p.own_at(service_page(p, true)) as u64, f.x@[7],
    ]
}

// ---- The start of a call

/// What the first look at a request says. The order is fixed, so each message has one answer.
#[allow(inconsistent_fields)]
pub ghost enum First {
    Refuse { code: u32 },
    /// A session of a crashed TA is closed, without the TA.
    CloseDead { session: int },
    Wait,
    /// Go into the TA, for this reason and with this session if it exists already.
    Go { entry: u64, session: Option<int> },
}

pub open spec fn live_session(t: State, handle: u32) -> Option<int> {
    let o = index_of(handle);
    if t.names(handle, Kind::Session) && t.objs[o].phase == Phase::Live { Some(o) } else { None }
}

/// A place has room for 2 MB, counted from the start of the first page.
pub open spec fn too_large(q: Request) -> bool {
    exists|i: int| 0 <= i < PARAMS && (#[trigger] q.param(i) matches Param::Memory { offset, size, .. } && offset % PAGE + size > REGION)
}

pub open spec fn first(t: State, v: Calls, q: Request) -> First {
    let ta = t.objs[INSTANCE as int];
    match q {
        Request::Open { uuid, .. } => if uuid != v.built_in.uuid {
            First::Refuse { code: ITEM_NOT_FOUND }
        } else if too_large(q) {
            First::Refuse { code: OUT_OF_MEMORY }
        } else if ta.inside is Some {
            First::Wait
        } else if forall|o: int| MEMORIES <= o < INSTANCE ==> #[trigger] t.objs[o].phase != Phase::Free {
            First::Refuse { code: OUT_OF_MEMORY }
        } else {
            First::Go { entry: if ta.phase == Phase::Free { ENTER_CREATE } else { ENTER_OPEN }, session: None }
        },
        Request::Invoke { session, .. } => match live_session(t, session) {
            None => First::Refuse { code: BAD_PARAMETERS },
            Some(o) => if t.objs[o].parent is None {
                First::Refuse { code: TARGET_DEAD }
            } else if too_large(q) {
                First::Refuse { code: OUT_OF_MEMORY }
            } else if ta.inside is Some {
                First::Wait
            } else {
                First::Go { entry: ENTER_INVOKE, session: Some(o) }
            },
        },
        Request::Close { session } => match live_session(t, session) {
            None => First::Refuse { code: ITEM_NOT_FOUND },
            Some(o) => if t.objs[o].parent is None {
                First::CloseDead { session: o }
            } else if ta.inside is Some {
                First::Wait
            } else {
                First::Go { entry: ENTER_CLOSE, session: Some(o) }
            },
        },
    }
}

/// `begin`, and `go_on` of a thread that waited. `z` and `y` are the states after it, `f` the frame. A call that has no
/// room for the message of an RPC can neither wait nor wake others, so it does not get into the TA.
pub open spec fn begins(t: State, v: Calls, thread: int, q: Request, pages: Seq<Seq<u64>>, can_wait: bool, todo: Todo, f: Frame, z: State, y: Calls) -> bool {
    if !can_wait && (first(t, v, q) is Wait || first(t, v, q) is Go) {
        todo == Todo::Finish(reply_of(q, End::Kernel { code: NOT_SUPPORTED }, 0)) && z == t && y == v.at(thread, None)
    } else {
        lets_in(t, v, thread, q, pages, todo, f, z, y)
    }
}

pub open spec fn lets_in(t: State, v: Calls, thread: int, q: Request, pages: Seq<Seq<u64>>, todo: Todo, f: Frame, z: State, y: Calls) -> bool {
    match first(t, v, q) {
        First::Refuse { code } => todo == Todo::Finish(reply_of(q, End::Kernel { code }, 0)) && z == t && y == v.at(thread, None),
        First::CloseDead { session } => {
            &&& todo == Todo::Finish(reply_of(q, End::Kernel { code: SUCCESS }, 0))
            &&& z.objs[session].phase == Phase::Free
            &&& y == Calls { sessions: v.sessions.update(session - MEMORIES, None), ..v.at(thread, None) }
        },
        First::Wait => todo is Wait && z == t && y == v.at(thread, Some(Work { request: q, pages, stage: Stage::Waits { told: false } })),
        First::Go { entry, session } => {
            &&& todo == (Todo::Run { space: TA })
            &&& y.work[thread] matches Some(w) && w.request == q && w.pages == pages && (w.stage matches Stage::Inside {
                entry: e,
                session: s,
                end: None,
                calling: None,
                stopped: None,
            } && e == entry && (session is Some ==> s == session) && (e == ENTER_OPEN ==> (s matches Some(o) && t.objs[o].phase == Phase::Free)))
            &&& ta_entered(y, thread, f)
        },
    }
}

// ---- S-EL0 stopped

/// What the kernel does without leaving the TA: the space that runs next, its frame, the saved frame of the TA.
pub ghost struct Stay {
    pub space: usize,
    pub calling: Option<Frame>,
    pub done: Seq<Done>,
}

pub open spec fn is_crash(trap: Trap, f: Frame) -> bool {
    trap matches Trap::Synchronous { esr } && (!is_system_call(esr) || f.x@[8] == PANIC)
}

/// The TA has finished what it was entered for. In the service `finish` is only its answer to the TA.
pub open spec fn is_finish(trap: Trap, f: Frame, in_service: bool) -> bool {
    trap matches Trap::Synchronous { esr } && is_system_call(esr) && f.x@[8] == FINISH && !in_service
}

/// x0 after `log`.
pub open spec fn log_answer(w: World, s: int, f: Frame) -> u32 {
    if f.x@[1] > LOG_BYTES { BAD_PARAMETERS } else if !w.allows(s, f.x@[0], f.x@[1] as int, false) { ACCESS_DENIED } else { SUCCESS }
}

/// x0 after `call_service`, unless the service is entered.
pub open spec fn service_answer(w: World, f: Frame) -> u32 {
    if f.x@[5] > PAGE || f.x@[7] > PAGE {
        BAD_PARAMETERS
    } else if !w.allows(TA as int, f.x@[4], f.x@[5] as int, false) || !w.allows(TA as int, f.x@[6], f.x@[7] as int, true) {
        ACCESS_DENIED
    } else {
        SUCCESS
    }
}

/// A system call that neither ends the entry nor the TA. `f` is the frame that stopped, `g` the one that goes on.
pub open spec fn stays(v: Calls, calling: Option<Frame>, f: Frame, g: Frame, y: Stay) -> bool {
    let w = v.world;
    let here = if calling is Some { SERVICE } else { TA };
    let p = v.built_in.service;
    let number = f.x@[8];
    if number == LOG {
        let r = log_answer(w, here as int, f);
        &&& answered(f, g, seq![r as u64])
        &&& y == Stay {
            space: here,
            calling,
            done: if r == SUCCESS && f.x@[1] > 0 { seq![Done::Printed { s: here as int, from: f.x@[0], len: f.x@[1] as int }] } else { Seq::empty() },
        }
    } else if number == CALL_SERVICE && calling is None {
        let r = service_answer(w, f);
        if r != SUCCESS {
            answered(f, g, seq![r as u64]) && y == Stay { space: TA, calling: None, done: Seq::empty() }
        } else {
            &&& fresh(g, p.entry as int, p.top(), service_words(p, f))
            &&& y == Stay {
                space: SERVICE,
                calling: Some(f),
                done: if f.x@[5] > 0 {
                    seq![Done::CopiedIn { s: TA as int, from: f.x@[4], page: w.own[SERVICE as int][service_page(p, false)], len: f.x@[5] as int }]
                } else {
                    Seq::empty()
                },
            }
        }
    } else if number == FINISH && calling is Some {
        // x0 to x3 are words for the TA, x4 is the length of the output. The TA gets as much as it has room for.
        let ta = calling->0;
        let len = if f.x@[4] < ta.x@[7] { f.x@[4] } else { ta.x@[7] };
        &&& answered(ta, g, seq![SUCCESS as u64, f.x@[0], f.x@[1], f.x@[2], f.x@[3], f.x@[4]])
        &&& y == Stay {
            space: TA,
            calling: None,
            done: if len > 0 {
                seq![Done::CopiedOut { page: w.own[SERVICE as int][service_page(p, true)], s: TA as int, to: ta.x@[6], len: len as int }]
            } else {
                Seq::empty()
            },
        }
    } else {
        answered(f, g, seq![NOT_SUPPORTED as u64]) && y == Stay { space: here, calling, done: Seq::empty() }
    }
}

/// How the request ended, if it did. A failed `create` ends an open. What comes after the end changes nothing.
pub open spec fn end_after(stage: Stage, crash: bool, f: Frame) -> Option<End> {
    match stage {
        Stage::Inside { entry, end, .. } => if end is Some {
            Some((end->0).0)
        } else if crash {
            Some(End::Crashed)
        } else if entry == ENTER_CREATE {
            if f.x@[0] as u32 == SUCCESS { None } else { Some(End::NotCreated { code: f.x@[0] as u32 }) }
        } else {
            Some(End::Said { x: f.x@ })
        },
        _ => None,
    }
}

/// The trap, from `t`, `v` to `z`, `y`. `f` is the frame that the glue brought, `g` the one that it gets.
pub open spec fn traps(t: State, v: Calls, thread: int, trap: Trap, f: Frame, todo: Todo, g: Frame, z: State, y: Calls, done: Seq<Done>) -> bool {
    let w = v.work[thread]->0;
    let c = cleaned(f);
    w.stage matches Stage::Inside { entry, session, end, calling, .. } && if trap is Foreign {
        &&& todo is Interrupted
        &&& z == t && done == Seq::<Done>::empty()
        &&& y == v.stage(thread, Stage::Inside { entry, session, end, calling, stopped: Some(c) })
    } else if is_crash(trap, c) || is_finish(trap, c, calling is Some) {
        ends(t, v, thread, is_crash(trap, c), c, todo, g, z, y) && moves_nothing(done)
    } else {
        &&& z == t
        &&& todo matches Todo::Run { space } && exists|s: Stay|
            {
                &&& #[trigger] stays(v, calling, c, g, s)
                &&& space == s.space
                &&& done == s.done
                &&& y == v.stage(thread, Stage::Inside { entry, session, end, calling: s.calling, stopped: None })
            }
    }
}

/// The entry into the TA is over. `c` has the last registers.
pub open spec fn ends(t: State, v: Calls, thread: int, crash: bool, c: Frame, todo: Todo, g: Frame, z: State, y: Calls) -> bool {
    let w = v.work[thread]->0;
    let entry = w.stage->Inside_entry;
    let opens = entry == ENTER_OPEN && !crash && c.x@[0] as u32 == SUCCESS;
    let o = w.stage->Inside_session->0;
    let handle = if w.stage->Inside_end is Some { (w.stage->Inside_end->0).1 } else if opens { number(o, t.objs[o].serial) as u32 } else { 0 };
    let last = end_after(w.stage, crash, c);
    &&& match last {
        // The TA was created: now the session is opened.
        None => {
            &&& todo == (Todo::Run { space: TA }) && ta_entered(y, thread, g)
            &&& y.work[thread] matches Some(n) && n == (Work { stage: n.stage, ..w }) && n.stage matches Stage::Inside {
                entry: ENTER_OPEN,
                end: None,
                calling: None,
                stopped: None,
                ..
            }
        },
        Some(e) => match todo {
            // No session is left.
            Todo::Run { space } => {
                &&& space == TA && !crash && (entry == ENTER_OPEN || entry == ENTER_CLOSE) && ta_entered(y, thread, g)
                &&& forall|k: int| MEMORIES <= k < INSTANCE ==> (#[trigger] z.objs[k]).parent is None
                &&& y.work[thread] == Some(
                    Work { stage: Stage::Inside { entry: ENTER_DESTROY, session: None, end: Some((e, handle)), calling: None, stopped: None }, ..w },
                )
            },
            // Others still have a session, or the TA is gone already.
            _ => z.objs[INSTANCE as int].inside is None && (!crash && (entry == ENTER_OPEN || entry == ENTER_INVOKE || entry == ENTER_CLOSE)
                ==> z.objs[INSTANCE as int].phase == Phase::Live) && answers(v, y, thread, w, e, handle, todo),
        },
    }
    &&& crash || entry == ENTER_DESTROY || entry == ENTER_CREATE && last is Some ==> z.objs[INSTANCE as int].phase == Phase::Free
    // After a crash the sessions stay, and lead nowhere.
    &&& crash ==> forall|k: int| MEMORIES <= k < INSTANCE ==> (#[trigger] z.objs[k]).parent is None
    &&& opens ==> {
        &&& z.names(handle, Kind::Session) && index_of(handle) == o && z.objs[o].phase == Phase::Live
        &&& y.sessions[o - MEMORIES] == Some(Session { owner: v.built_in.uuid, word: c.x@[9], handle })
    }
    &&& entry == ENTER_CLOSE || entry == ENTER_OPEN && !opens ==> z.objs[o].phase == Phase::Free
}

/// The thread is out of the TA. First it wakes all who wait and were not told yet, one after the other, then it answers.
pub open spec fn answers(v: Calls, y: Calls, thread: int, w: Work, e: End, handle: u32, todo: Todo) -> bool {
    tells(y, thread, Work { stage: Stage::Tells { left: waiting(v), end: e, handle }, ..w }, todo)
}

/// Threads that wait and were not told.
pub open spec fn waiting(v: Calls) -> Set<int> {
    vstd::set_lib::set_int_range(0, THREADS as int).filter(|u: int| v.work[u] matches Some(w) && w.stage == (Stage::Waits { told: false }))
}

/// `w` is in stage `Tells`, before this step.
pub open spec fn tells(y: Calls, thread: int, w: Work, todo: Todo) -> bool {
    w.stage matches Stage::Tells { left, end, handle } && match todo {
        Todo::Wake { thread: u } => {
            &&& left.contains(u as int)
            &&& y.work[thread] == Some(Work { stage: Stage::Tells { left: left.remove(u as int), end, handle }, ..w })
            &&& y.work[u as int] matches Some(x) ==> x.stage != (Stage::Waits { told: false })
        },
        Todo::Finish(r) => left.is_empty() && y.work[thread] is None && r == reply_of(w.request, end, handle),
        _ => false,
    }
}

// ---- After a resume

pub open spec fn goes_on(t: State, v: Calls, thread: int, todo: Todo, f: Frame, z: State, y: Calls) -> bool {
    let w = v.work[thread]->0;
    match w.stage {
        Stage::Inside { entry, session, end, calling, stopped } => {
            &&& todo == (Todo::Run { space: if calling is Some { SERVICE } else { TA } })
            &&& stopped == Some(f)
            &&& z == t
            &&& y == v.stage(thread, Stage::Inside { entry, session, end, calling, stopped: None })
        },
        Stage::Waits { .. } => begins(t, v.at(thread, None), thread, w.request, w.pages, true, todo, f, z, y),
        Stage::Tells { .. } => z == t && tells(y, thread, w, todo),
    }
}

// ---- The answer

pub open spec fn is_output(p: Param) -> bool {
    match p {
        Param::None => false,
        Param::Value { output, .. } => output,
        Param::Memory { output, .. } => output,
        Param::Null { output, .. } => output,
    }
}

/// The only way from a TA to the answer of a call. x10 to x17 are two words for each parameter: x8 is the
/// number of the system call, and x9 the word of the session.
pub open spec fn reply_of(q: Request, e: End, handle: u32) -> Reply {
    let nothing = |ret: u32| Reply { ret, origin: ORIGIN_TEE, session: 0, out: [None, None, None, None] };
    match e {
        End::Kernel { code } => nothing(code),
        End::Crashed => nothing(TARGET_DEAD),
        End::NotCreated { code } => Reply { origin: ORIGIN_TA, ..nothing(code) },
        End::Said { x } => if q is Close {
            // A TA cannot refuse to close.
            nothing(SUCCESS)
        } else {
            Reply { ret: x[0] as u32, origin: ORIGIN_TA, session: handle, out: [out_of(q, x, 0), out_of(q, x, 1), out_of(q, x, 2), out_of(q, x, 3)] }
        },
    }
}

pub open spec fn out_of(q: Request, x: Seq<u64>, i: int) -> Option<(u64, u64)> {
    if !is_output(q.param(i)) {
        None
    } else if q.param(i) is Value {
        Some((x[10 + 2 * i], x[11 + 2 * i]))
    } else {
        // A size, which may be larger than the buffer, as for `SHORT_BUFFER`.
        Some((x[11 + 2 * i], 0))
    }
}

// ---- What a step leaves alone

/// Of registrations and of who runs, a step of this crate changes nothing.
pub open spec fn transport_stays(a: State, b: State) -> bool {
    &&& a.cores == b.cores
    &&& a.objs.len() == b.objs.len() && a.threads.len() == b.threads.len()
    &&& forall|o: int| 0 <= o < MEMORIES ==> #[trigger] a.objs[o] == b.objs[o]
    &&& forall|u: int| 0 <= u < THREADS ==> (#[trigger] a.threads[u]).run == b.threads[u].run && a.threads[u].serial == b.threads[u].serial
    &&& forall|u: int, o: int| 0 <= u < THREADS && 0 <= o < MEMORIES ==> #[trigger] a.threads[u].pins[o] == b.threads[u].pins[o]
}

/// A step of `thread` changes no other call, but for the mark that its wake-up was sent. If another call is in the TA,
/// it also changes nothing of the TA: no page, no table entry, no session, no register.
pub open spec fn only_this(t: State, v: Calls, z: State, y: Calls, thread: int) -> bool {
    &&& transport_stays(t, z)
    &&& y.built_in == v.built_in && y.world.placed_as(v.world) && y.work.len() == v.work.len()
    &&& forall|u: int| 0 <= u < THREADS && u != thread ==> same_or_told(v, y, u)
    &&& t.objs[INSTANCE as int].inside matches Some(u) ==> u == thread || {
        &&& y.world == v.world
        &&& z.objs[INSTANCE as int] == t.objs[INSTANCE as int]
        &&& forall|o: int| MEMORIES <= o < INSTANCE && (#[trigger] t.objs[o]).parent is Some ==> z.objs[o] == t.objs[o] && y.sessions[o - MEMORIES] == v.sessions[o
            - MEMORIES]
    }
}

pub open spec fn same_or_told(v: Calls, y: Calls, u: int) -> bool {
    ||| #[trigger] y.work[u] == v.work[u]
    ||| v.work[u] matches Some(w) && w.stage is Waits && y.work[u] == Some(Work { stage: Stage::Waits { told: true }, ..w })
}

/// The hardware only filled, cleared and flushed. It copied nothing between programs and printed nothing for them.
pub open spec fn moves_nothing(done: Seq<Done>) -> bool {
    forall|i: int| 0 <= i < done.len() ==> (#[trigger] done[i] is Cleared || done[i] is Filled || done[i] is Flushed)
}

/// The session of a call that is in the TA.
pub open spec fn session_of(w: Option<Work>) -> Option<int> {
    match w {
        Some(Work { stage: Stage::Inside { session, .. }, .. }) => session,
        _ => None,
    }
}

/// Session `o` keeps its handle and the word of the TA. It can only lose its TA, by a crash, and then the TA is gone.
pub open spec fn session_stays(t: State, v: Calls, z: State, y: Calls, o: int) -> bool {
    &&& y.sessions[o - MEMORIES] == v.sessions[o - MEMORIES]
    &&& z.objs[o] == (Object { parent: z.objs[o].parent, ..t.objs[o] })
    &&& z.objs[o].parent == t.objs[o].parent || z.objs[o].parent is None && z.objs[INSTANCE as int].phase == Phase::Free
}

/// The step works on session `o`: its call was in the TA with it, or opens it in a free place, or closes it.
pub open spec fn session_is_ours(t: State, v: Calls, y: Calls, thread: int, o: int) -> bool {
    ||| session_of(v.work[thread]) == Some(o)
    ||| session_of(y.work[thread]) == Some(o) && (t.objs[o].phase == Phase::Free || y.work[thread]->0.request is Close)
}

/// Session `o` had lost its TA by a crash, and a call that has just begun, or waited until now, closes it. `begins` says
/// that it is the one that the call names.
pub open spec fn dead_session_goes(t: State, v: Calls, z: State, y: Calls, thread: int, o: int) -> bool {
    &&& t.objs[o].phase == Phase::Live && t.objs[o].parent is None
    &&& z.objs[o].phase == Phase::Free && y.sessions[o - MEMORIES] is None && y.work[thread] is None
    &&& v.work[thread] matches Some(w) ==> w.stage is Waits && (w.request matches Request::Close { session } && index_of(session) == o)
}

/// A step changes no session but its own, and one that it closes after its TA crashed.
pub open spec fn other_sessions_stay(t: State, v: Calls, z: State, y: Calls, thread: int) -> bool {
    forall|o: int| MEMORIES <= o < INSTANCE ==> #[trigger] session_stays(t, v, z, y, o) || session_is_ours(t, v, y, thread, o)
        || dead_session_goes(t, v, z, y, thread, o)
}

/// All that a step leaves alone: other calls, and other sessions.
pub open spec fn only_its_own(t: State, v: Calls, z: State, y: Calls, thread: int) -> bool {
    only_this(t, v, z, y, thread) && other_sessions_stay(t, v, z, y, thread)
}

/// A new instance has its programs as the image has them, and else only clear pages: what the hardware did between `log`
/// and `now` is all that ever happened to them.
pub open spec fn starts_fresh(t: State, v: Calls, z: State, y: Calls, log: Seq<Done>, now: Seq<Done>) -> bool {
    let (p, q) = (v.built_in.ta, v.built_in.service);
    let first = v.world.built(TA as int, p);
    t.objs[INSTANCE as int].phase == Phase::Free && z.objs[INSTANCE as int].phase != Phase::Free ==> {
        &&& y.world == first.built(SERVICE as int, q)
        &&& now == log + v.world.start_of(TA as int, p) + first.start_of(SERVICE as int, q)
    }
}

/// True after each step. `log` is the log of the hardware before it, `now` after it.
pub open spec fn step_is_good(t: State, v: Calls, z: State, y: Calls, thread: int, todo: Todo, f: Frame, log: Seq<Done>, now: Seq<Done>) -> bool {
    &&& inv(z)
    &&& fits(z, y)
    &&& only_this(t, v, z, y, thread)
    &&& todo is Run ==> is_user(f.pstate) && y.is_inside(thread)
    // Only `Wake` says that somebody was told.
    &&& forall|u: int| 0 <= u < THREADS && u != thread && #[trigger] y.work[u] != v.work[u] ==> todo == (Todo::Wake { thread: u as usize })
    &&& other_sessions_stay(t, v, z, y, thread)
    &&& starts_fresh(t, v, z, y, log, now)
    &&& log.is_prefix_of(now)
    &&& flushed_after_removal(v.world, y.world, now.skip(log.len() as int))
    &&& cleared_when_freed(v.world, y.world, now.skip(log.len() as int))
    &&& memory_stays(v.world, y.world, now.skip(log.len() as int))
    &&& free_pages_are_clear(y.world, now)
}

// ---- What follows

/// What the transport does between two steps keeps `fits`: it may start, suspend, resume and end threads, and make, pin,
/// unpin and release registrations, but a thread with work keeps its pins and stays in use.
pub proof fn transport_keeps_fits(a: State, b: State, v: Calls)
    requires
        fits(a, v),
        b.cores.len() == a.cores.len(),
        b.threads.len() == a.threads.len(),
        b.objs.len() == a.objs.len(),
        forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] b.objs[o]).kind == a.objs[o].kind,
        forall|o: int| MEMORIES <= o < OBJECTS ==> #[trigger] b.objs[o] == a.objs[o],
        forall|u: int| 0 <= u < THREADS ==> (#[trigger] b.threads[u]).pins.len() == OBJECTS,
        forall|u: int, o: int| 0 <= u < THREADS && MEMORIES <= o < OBJECTS ==> #[trigger] b.threads[u].pins[o] == a.threads[u].pins[o],
        forall|u: int| 0 <= u < THREADS && #[trigger] v.work[u] is Some ==> b.threads[u].run != Run::Free,
        forall|u: int, o: int| 0 <= u < THREADS && 0 <= o < MEMORIES && v.work[u] is Some && a.threads[u].pins[o] ==> #[trigger] b.threads[u].pins[o],
    ensures
        fits(b, v),
{
    assert forall|u: int| 0 <= u < THREADS implies #[trigger] thread_fits(b, v, u) by {
        assert(thread_fits(a, v, u));
        if let Some(w) = v.work[u] {
            assert forall|i: int| 0 <= i < PARAMS implies match #[trigger] w.request.param(i) {
                Param::Memory { obj, offset, size, .. } => obj < MEMORIES && b.threads[u].pins[obj as int] && offset + size <= w.pages[i].len() * PAGE,
                _ => true,
            } by {
                if let Param::Memory { obj, .. } = w.request.param(i) {
                    assert(a.threads[u].pins[obj as int]);
                }
            }
        }
    }
    assert forall|o: int| 0 <= o < OBJECTS implies (#[trigger] b.objs[o]).kind == kind_at(o) by {
        assert(a.objs[o].kind == kind_at(o));
    }
    assert forall|o: int| MEMORIES <= o < INSTANCE implies #[trigger] session_fits(b, v, o) by {
        assert(session_fits(a, v, o));
    }
    assert(shared_now(b, v) =~= shared_now(a, v));
}

/// The state after the start.
pub proof fn start_fits(t: State, v: Calls)
    requires
        init(t),
        t.cores.len() == CORES,
        t.threads.len() == THREADS,
        t.objs.len() == OBJECTS,
        forall|o: int| 0 <= o < OBJECTS ==> (#[trigger] t.objs[o]).kind == kind_at(o),
        v.work == Seq::new(THREADS as nat, |u: int| None::<Work>),
        v.sessions == Seq::new(SESSIONS as nat, |o: int| None::<Session>),
        v.instance is None,
        v.world.sound(),
        v.world.ready,
        forall|s: int| 0 <= s < SPACES ==> #[trigger] v.world.program[s] is None,
        v.built_in.ta.fits(v.world.image) && v.built_in.service.fits(v.world.image) && v.built_in.service.zero >= 2,
        v.built_in.ta.own() + v.built_in.service.own() <= SECURE_PAGES,
    ensures
        fits(t, v),
{
    assert(v.world.space_is_sound(TA as int) && v.world.space_is_sound(SERVICE as int));
    assert(v.world.shared[TA as int] =~= shared_now(t, v));
    assert forall|u: int| 0 <= u < THREADS implies #[trigger] thread_fits(t, v, u) by {
        assert(t.threads[u].pins == Seq::new(OBJECTS as nat, |o: int| false));
    }
}

/// Steps of others, one after the other: `s[i]` leads to `s[i + 1]`, by a thread other than `u` or by the transport.
pub open spec fn steps_of_others(s: Seq<(State, Calls)>, u: int) -> bool {
    forall|i: int| 0 <= i < s.len() - 1 ==> {
        ||| (#[trigger] s[i]).1 == s[i + 1].1
        ||| exists|x: int| x != u && #[trigger] only_this(s[i].0, s[i].1, s[i + 1].0, s[i + 1].1, x)
    }
}

/// An interrupted call finds all its registers, whatever others did meanwhile and on whatever core.
pub proof fn registers_come_back(s: Seq<(State, Calls)>, u: int, f: Frame, todo: Todo, g: Frame, z: State, y: Calls)
    requires
        s.len() > 0,
        steps_of_others(s, u),
        0 <= u < THREADS,
        s[0].1.work[u] matches Some(w) && w.stage matches Stage::Inside { stopped: Some(h), .. } && h == f,
        goes_on(s.last().0, s.last().1, u, todo, g, z, y),
    ensures
        g == f,
        todo is Run,
        s.last().1.work[u] == s[0].1.work[u],
    decreases s.len(),
{
    if s.len() > 1 {
        let r = s.skip(1);
        assert(s[0].1.work[u] == s[1].1.work[u]) by {
            if s[0].1 != s[1].1 {
                let x = choose|x: int| x != u && #[trigger] only_this(s[0].0, s[0].1, s[1].0, s[1].1, x);
                assert(same_or_told(s[0].1, s[1].1, u));
            }
        }
        assert(r.last() == s.last());
        assert forall|i: int| 0 <= i < r.len() - 1 implies {
            ||| (#[trigger] r[i]).1 == r[i + 1].1
            ||| exists|x: int| x != u && #[trigger] only_this(r[i].0, r[i].1, r[i + 1].0, r[i + 1].1, x)
        } by {
            assert(s[i + 1] == r[i] && s[i + 2] == r[i + 1]);
        }
        registers_come_back(r, u, f, todo, g, z, y);
    }
}

pub open spec fn helps(v: Calls, x: int, u: int) -> bool {
    v.is_inside(x) || has_to_wake(v, x, u)
}

/// Whoever waits is woken: it was told, or a thread that itself does not wait is in the TA or has it on its list.
pub proof fn waiters_are_not_forgotten(t: State, v: Calls, u: int)
    requires
        inv(t),
        fits(t, v),
        0 <= u < THREADS,
        v.work[u] matches Some(w) && w.stage == (Stage::Waits { told: false }),
    ensures
        exists|x: int| 0 <= x < THREADS && x != u && t.threads[x].run != Run::Free && #[trigger] helps(v, x, u),
{
    assert(thread_fits(t, v, u));
    match t.objs[INSTANCE as int].inside {
        Some(i) => {
            let x = i as int;
            assert(v.is_inside(x));
            assert(thread_fits(t, v, x));
            assert(x != u && helps(v, x, u));
        },
        None => {
            let x = choose|x: int| 0 <= x < THREADS && #[trigger] has_to_wake(v, x, u);
            assert(0 <= x < THREADS && has_to_wake(v, x, u));
            assert(thread_fits(t, v, x));
            assert(x != u);
            assert(helps(v, x, u));
        },
    }
}

/// Memory of Linux is visible only to the TA, only while a call with it runs, only what this call named, writable only
/// for an output, and the registration is pinned, so it is not unregistered meanwhile.
pub proof fn shared_only_during_a_call(t: State, v: Calls, s: int, va: u64)
    requires
        fits(t, v),
        v.world.reach(s, va) matches Reach::User { memory: Memory::Normal(_), .. },
    ensures
        s == TA,
        t.objs[INSTANCE as int].inside matches Some(u) && v.work[u as int] matches Some(w) && exists|i: int|
            0 <= i < PARAMS && (#[trigger] w.request.param(i) matches Param::Memory { obj, output, .. } && t.threads[u as int].pins[obj as int]
                && w.pages[i].contains(v.world.reach(s, va)->User_memory->Normal_0) && v.world.reach(s, va)->User_write == output),
{
    let place = (va - USER) / (REGION as int) - 1;
    let n = (va - place_start(place)) / (PAGE as int);
    assert(v.world.shared[s][place] is Some);
    let u = t.objs[INSTANCE as int].inside->0 as int;
    let w = v.work[u]->0;
    assert(v.world.shared[TA as int][place] == share_of(w, place));
    assert(thread_fits(t, v, u));
    if let Param::Memory { obj, offset, size, output, .. } = w.request.param(place) {
        let first = offset / PAGE;
        let count = span((offset % PAGE) as int, size as int);
        assert(first + count <= w.pages[place].len()) by {
            assert(offset + size <= w.pages[place].len() * PAGE);
            assert(offset == first * PAGE + offset % PAGE);
            assert((first + count - 1) * PAGE < offset + size) by (nonlinear_arith)
                requires
                    count == (offset % PAGE + size + PAGE - 1) / (PAGE as int),
                    offset == first * PAGE + offset % PAGE,
                    PAGE == 4096,
            ;
            assert(first + count - 1 < w.pages[place].len()) by (nonlinear_arith)
                requires
                    (first + count - 1) * PAGE < offset + size,
                    offset + size <= w.pages[place].len() * PAGE,
                    PAGE == 4096,
            ;
        }
        assert(w.pages[place][first + n] == v.world.reach(s, va)->User_memory->Normal_0);
    }
}

/// Without an instance no space holds a page, and none leads anywhere.
pub proof fn free_instance_has_nothing(t: State, v: Calls, s: int, va: u64)
    requires
        fits(t, v),
        t.objs[INSTANCE as int].phase == Phase::Free,
        0 <= s < SPACES,
    ensures
        v.world.own[s].len() == 0,
        !(v.world.reach(s, va) is User),
{
    assert(v.world.space_is_sound(s));
}

/// A crash answers its own request with TARGET_DEAD, or, in the last run of the TA, leaves the answer that stood.
pub proof fn crash_answer(q: Request, handle: u32)
    ensures
        reply_of(q, End::Crashed, handle) == (Reply { ret: TARGET_DEAD, origin: ORIGIN_TEE, session: 0, out: [None, None, None, None] }),
{
}

/// The first open of the TA goes into it, if one session is free and no parameter is too large. So does an open while
/// the TA lives, if nobody is in it.
pub proof fn good_open_is_accepted(t: State, v: Calls, q: Request, o: int)
    requires
        q matches Request::Open { uuid, .. } && uuid == v.built_in.uuid,
        !too_large(q),
        MEMORIES <= o < INSTANCE && t.objs[o].phase == Phase::Free,
        t.objs[INSTANCE as int].inside is None,
    ensures
        first(t, v, q) matches First::Go { entry, .. } && (entry == ENTER_CREATE || entry == ENTER_OPEN),
{
}

/// An invoke with the handle of an open session goes into the TA with that session, if nobody is in it.
pub proof fn good_invoke_is_accepted(t: State, v: Calls, q: Request, o: int)
    requires
        fits(t, v),
        MEMORIES <= o < INSTANCE && t.objs[o].phase == Phase::Live && t.objs[o].parent is Some,
        q matches Request::Invoke { session, .. } && session == (v.sessions[o - MEMORIES]->0).handle,
        !too_large(q),
        t.objs[INSTANCE as int].inside is None,
    ensures
        first(t, v, q) == (First::Go { entry: ENTER_INVOKE, session: Some(o) }),
{
    assert(session_fits(t, v, o));
}

pub proof fn good_close_is_accepted(t: State, v: Calls, q: Request, o: int)
    requires
        fits(t, v),
        MEMORIES <= o < INSTANCE && t.objs[o].phase == Phase::Live && t.objs[o].parent is Some,
        q matches Request::Close { session } && session == (v.sessions[o - MEMORIES]->0).handle,
        t.objs[INSTANCE as int].inside is None,
    ensures
        first(t, v, q) == (First::Go { entry: ENTER_CLOSE, session: Some(o) }),
{
    assert(session_fits(t, v, o));
}

} // verus!
