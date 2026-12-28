//! The model can do its work: runs from the start, step by step, with the answers they must get.
//!
//! Each run holds for every size of the system that is large enough, and whichever free slot is
//! chosen. Only `run_slot_is_used_again` is about exactly two threads, so that the next call must
//! get the same slot. These are also checks that nothing useful is refused.
use crate::invariant::*;
use crate::model::*;
use crate::theorems::*;
use vstd::prelude::*;

verus! {

/// The state after the last step.
pub open spec fn now(x: Execution) -> State {
    x.states.last()
}

/// The answer to the last step.
pub open spec fn said(x: Execution) -> Out {
    x.outs.last()
}

/// `y` is `x` and one more event.
pub open spec fn then(x: Execution, e: Event, y: Execution) -> bool {
    &&& y.valid()
    &&& y == Execution { states: x.states.push(now(y)), events: x.events.push(e), outs: x.outs.push(said(y)) }
    &&& step(now(x), e, said(y), now(y))
    &&& inv(now(y))
}

/// Any run goes on with any event.
proof fn go(x: Execution, e: Event) -> (y: Execution)
    requires
        x.valid(),
    ensures
        then(x, e, y),
        forall|t: int, o: int| o != subject(now(x), e, said(y)) ==> #[trigger] now(y).holds(t, o) == now(x).holds(t, o),
{
    let n = x.events.len() as int;
    reachable_states_are_sound(x, n);
    every_event_is_answered(now(x), e);
    let (out, z) = choose|out: Out, z: State| #[trigger] step(now(x), e, out, z);
    step_keeps_inv(now(x), e, out, z);
    events_change_only_their_own(now(x), e, out, z);
    let y = execution_goes_on(x, e, out, z);
    assert(now(y) == z && said(y) == out);
    y
}

/// If the threads did not change, everybody holds what they held.
proof fn same_holders(s: State, z: State)
    requires
        z.threads == s.threads,
        z.objs.len() == s.objs.len(),
    ensures
        forall|t: int, o: int| #[trigger] z.holds(t, o) == s.holds(t, o),
{
}

/// A start with two cores, two threads, and one object of each kind.
pub open spec fn roomy(s: State) -> bool {
    &&& init(s)
    &&& s.cores.len() >= 2
    &&& s.threads.len() >= 2
    &&& exists|o: int| s.is_obj(o) && #[trigger] s.objs[o].kind == Kind::Instance
    &&& exists|o: int| s.is_obj(o) && #[trigger] s.objs[o].kind == Kind::Session
    &&& exists|o: int| s.is_obj(o) && #[trigger] s.objs[o].kind == Kind::Memory
}

/// Thread `t` is the only one that holds `o`.
spec fn only(s: State, t: int, o: int) -> bool {
    forall|u: int| #[trigger] s.holds(u, o) <==> u == t
}

/// Where a run stands after thread `a` on core 0 has made an instance `i`, a session `k` and a
/// registration `m`, all live, and uses them. All other slots are free.
spec fn set_up(s: State, a: int, i: int, k: int, m: int) -> bool {
    &&& inv(s)
    &&& s.cores.len() >= 2
    &&& s.threads.len() >= 2
    &&& s.is_thread(a)
    &&& s.cores[0] == Some(a as usize)
    &&& s.cores[1] is None
    &&& s.threads[a].run == Run::Running(0)
    &&& forall|t: int| s.is_thread(t) && t != a ==> (#[trigger] s.threads[t]).run == Run::Free
    &&& forall|t: int| s.is_thread(t) ==> (#[trigger] s.threads[t]).serial == 0
    &&& s.is_obj(i) && s.is_obj(k) && s.is_obj(m)
    &&& s.objs[i] == Object { kind: Kind::Instance, phase: Phase::Live, serial: 0, parent: None, inside: None }
    &&& s.objs[k] == Object { kind: Kind::Session, phase: Phase::Live, serial: 0, parent: Some(i as usize), inside: None }
    &&& s.objs[m] == Object { kind: Kind::Memory, phase: Phase::Live, serial: 0, parent: None, inside: None }
    &&& forall|j: int| #[trigger] s.is_child(j, i) ==> j == k
    &&& only(s, a, i)
    &&& only(s, a, k)
    &&& only(s, a, m)
}

/// Seven events set the scene: enter, make and publish an instance, a session and a registration.
#[verifier::rlimit(20)]
#[verifier::spinoff_prover]
proof fn setting_up(s0: State) -> (r: (Execution, int, int, int, int))
    requires
        roomy(s0),
    ensures
        r.0.valid(),
        r.0.states[0] == s0,
        r.0.events.len() == 7,
        set_up(now(r.0), r.1, r.2, r.3, r.4),
{
    let x0 = Execution { states: seq![s0], events: seq![], outs: seq![] };
    init_has_inv(s0);
    assert(forall|t: int, o: int| !#[trigger] s0.holds(t, o));
    let x1 = go(x0, Event::Enter { core: 0 });
    assert(s0.threads[0].run == Run::Free);
    let a = said(x1)->Started_thread as int;
    let s1 = now(x1);
    assert(s1.cores[0] == Some(a as usize));

    let x2 = go(x1, Event::Create { core: 0, kind: Kind::Instance, parent: None });
    let i = said(x2)->Created_obj as int;
    let s2 = now(x2);
    assert(said(x2) is Created) by {
        let o = choose|o: int| s0.is_obj(o) && #[trigger] s0.objs[o].kind == Kind::Instance;
        assert(s1.objs[o].phase == Phase::Free);
    }
    let x3 = go(x2, Event::Publish { core: 0, obj: i as usize });
    let s3 = now(x3);
    assert(s2.holds(a, i));
    assert(said(x3) == Out::Published);
    assert(s3.holds(a, i));

    let x4 = go(x3, Event::Create { core: 0, kind: Kind::Session, parent: Some(i as usize) });
    let k = said(x4)->Created_obj as int;
    let s4 = now(x4);
    assert(said(x4) is Created) by {
        let o = choose|o: int| s0.is_obj(o) && #[trigger] s0.objs[o].kind == Kind::Session;
        assert(s3.objs[o].phase == Phase::Free);
    }
    let x5 = go(x4, Event::Publish { core: 0, obj: k as usize });
    let s5 = now(x5);
    assert(s4.holds(a, k));
    assert(said(x5) == Out::Published);

    let x6 = go(x5, Event::Create { core: 0, kind: Kind::Memory, parent: None });
    let m = said(x6)->Created_obj as int;
    let s6 = now(x6);
    assert(said(x6) is Created) by {
        let o = choose|o: int| s0.is_obj(o) && #[trigger] s0.objs[o].kind == Kind::Memory;
        assert(s5.objs[o].phase == Phase::Free);
    }
    let x7 = go(x6, Event::Publish { core: 0, obj: m as usize });
    let s7 = now(x7);
    assert(s6.holds(a, m));
    assert(said(x7) == Out::Published);
    assert(forall|t: int, o: int| #[trigger] s7.holds(t, o) <==> t == a && (o == i || o == k || o == m));
    assert(x7.states[0] == s0);
    (x7, a, i, k, m)
}

/// What Linux answers to a request, in these runs.
pub open spec fn some_answer() -> Answer {
    Answer { a: 1, b: 2, c: 3, d: 4 }
}

/// The request with which a thread waits for another, in these runs.
pub open spec fn wait() -> Reason {
    Reason::Rpc(1)
}

/// Another request, which a TA causes.
pub open spec fn load() -> Reason {
    Reason::Rpc(7)
}

/// Memory is unregistered while a suspended call uses it. The one who closes waits as a suspended
/// thread. The call goes on, on another core, and leaves the memory. Then it is released, and its old
/// handle is worth nothing.
#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
pub proof fn run_close_while_suspended(s0: State) -> (x: Execution)
    requires
        roomy(s0),
    ensures
        x.valid(),
        x.states[0] == s0,
        x.outs.len() == 19,
        ({
            let a = x.outs[7]->Suspended_ticket;
            let b = x.outs[11]->Suspended_ticket;
            let m = x.outs[9]->CloseBegun_obj;
            // After the seven events of `setting_up`, thread A stops for an interrupt of Linux.
            &&& x.events[7] == Event::Suspend { core: 0, reason: Reason::Interrupt }
            &&& x.outs[7] is Suspended
            // Thread B starts on the same core, and unregisters the memory that A uses.
            &&& x.events[8] == Event::Enter { core: 0 }
            &&& x.outs[8] is Started
            &&& x.events[9] is Close && x.outs[9] is CloseBegun
            // It cannot be released yet, so B waits.
            &&& x.events[10] == Event::Release { core: 0, obj: m }
            &&& x.outs[10] == Out::Refused(Refusal::InUse)
            &&& x.events[11] == Event::Suspend { core: 0, reason: wait() }
            &&& x.outs[11] is Suspended
            // Linux resumes A on the other core, and then a second time.
            &&& x.events[12] is Resume && x.events[12].core() == 1 && x.events[12]->Resume_ticket == a
            &&& x.outs[12] == Out::Resumed { thread: index_of(a) as usize, reason: Reason::Interrupt, answer: None }
            &&& x.events[13] is Resume && x.events[13].core() == 0 && x.events[13]->Resume_ticket == a
            &&& x.outs[13] == Out::Refused(Refusal::BadTicket)
            // A leaves the memory, and is told that B may wait. B goes on and releases it.
            &&& x.events[14] == Event::Unpin { core: 1, obj: m }
            &&& x.outs[14] == Out::Unpinned { wake: Some(index_of(b) as usize) }
            &&& x.events[15] is Resume && x.events[15].core() == 0 && x.events[15]->Resume_ticket == b
            &&& x.outs[15] == Out::Resumed { thread: index_of(b) as usize, reason: wait(), answer: Some(some_answer()) }
            &&& x.events[16] == Event::Release { core: 0, obj: m }
            &&& x.outs[16] == Out::Released
            // The old handle is refused.
            &&& x.events[17] is Pin && x.events[17]->Pin_handle == x.events[9]->Close_handle
            &&& x.outs[17] == Out::Refused(Refusal::BadHandle)
            &&& x.events[18] == Event::Exit { core: 0 }
            &&& x.outs[18] == Out::Exited
            // A still runs on core 1. The slot of B is free, and its ticket was used once.
            &&& x.states[19].cores[0] is None
            &&& x.states[19].is_thread(index_of(b))
            &&& x.states[19].threads[index_of(b)].run == Run::Free
            &&& x.states[19].threads[index_of(b)].serial == 1
            &&& forall|t: int| x.states[19].is_thread(t) && t != index_of(b) && s0.threads.len() == 2 ==> (
                #[trigger] x.states[19].threads[t]).run is Running
            &&& b == number(index_of(b), 0)
        }),
{
    let (x7, a, i, k, m) = setting_up(s0);
    let s7 = now(x7);
    let hm = number(m, 0) as u32;
    let x8 = go(x7, Event::Suspend { core: 0, reason: Reason::Interrupt });
    let ta = said(x8)->Suspended_ticket;
    let s8 = now(x8);
    let x9 = go(x8, Event::Enter { core: 0 });
    let s9 = now(x9);
    assert(said(x9) is Started) by {
        let t = if a == 0 { 1int } else { 0int };
        assert(s8.threads[t].run == Run::Free);
    }
    let b = said(x9)->Started_thread as int;
    assert(a != b);
    let x10 = go(x9, Event::Close { core: 0, kind: Kind::Memory, handle: hm });
    let s10 = now(x10);
    assert(s7.holds(a, m));
    assert(s8.holds(a, m));
    assert(s9.holds(a, m));
    assert(!s8.holds(b, m) && !s9.holds(b, m));
    assert(said(x10) == Out::CloseBegun { obj: m as usize });
    let x11 = go(x10, Event::Release { core: 0, obj: m as usize });
    let s11 = now(x11);
    assert(s10.holds(b, m) && s10.holds(a, m));
    assert(said(x11) == Out::Refused(Refusal::InUse));
    let x12 = go(x11, Event::Suspend { core: 0, reason: wait() });
    let tb = said(x12)->Suspended_ticket;
    let s12 = now(x12);
    assert(index_of(ta) == a && index_of(tb) == b);
    let x13 = go(x12, Event::Resume { core: 1, ticket: ta, answer: some_answer() });
    let s13 = now(x13);
    assert(said(x13) is Resumed);
    let x14 = go(x13, Event::Resume { core: 0, ticket: ta, answer: some_answer() });
    assert(said(x14) == Out::Refused(Refusal::BadTicket));
    let x15 = go(x14, Event::Unpin { core: 1, obj: m as usize });
    let s15 = now(x15);
    assert(s13.holds(a, m) && s13.holds(b, m));
    waiting_closer_is_woken(now(x14), Event::Unpin { core: 1, obj: m as usize }, said(x15), s15, b as usize, m);
    assert(said(x15) == Out::Unpinned { wake: Some(b as usize) });
    let x16 = go(x15, Event::Resume { core: 0, ticket: tb, answer: some_answer() });
    let s16 = now(x16);
    assert(said(x16) is Resumed);
    let x17 = go(x16, Event::Release { core: 0, obj: m as usize });
    let s17 = now(x17);
    assert(only(s16, b, m));
    assert(said(x17) == Out::Released);
    let x18 = go(x17, Event::Pin { core: 0, kind: Kind::Memory, handle: hm });
    assert(said(x18) == Out::Refused(Refusal::BadHandle));
    let x19 = go(x18, Event::Exit { core: 0 });
    let s19 = now(x19);
    assert(forall|o: int| !#[trigger] s17.holds(b, o));
    assert(said(x19) == Out::Exited);
    assert(s19.threads[b].run == Run::Free && s19.threads[b].serial == 1);
    assert(s13.threads[a].run == Run::Running(1));
    assert(s19.threads[a].run == Run::Running(1));
    assert(x19.states[19] == s19);
    sizes_stay(x19, 0, 19);
    assert(forall|t: int| s19.is_thread(t) && t != b && s0.threads.len() == 2 ==> t == a);
    x19
}

/// The slot of a call that is complete is used for the next call. The ticket of the old call is
/// refused while the slot is free, while the new call runs, and while the new call is suspended. The
/// new call has a ticket of its own.
pub proof fn run_slot_is_used_again(s0: State) -> (x: Execution)
    requires
        roomy(s0),
        s0.threads.len() == 2,
    ensures
        x.valid(),
        x.states[0] == s0,
        x.outs.len() == 26,
        ({
            // The first 19 events are those of `run_close_while_suspended`.
            let old = x.outs[11]->Suspended_ticket;
            let new = x.outs[22]->Suspended_ticket;
            &&& x.outs[18] == Out::Exited
            &&& x.events[19] is Resume && x.events[19]->Resume_ticket == old
            &&& x.outs[19] == Out::Refused(Refusal::BadTicket)
            &&& x.events[20] == Event::Enter { core: 0 }
            &&& x.outs[20] == Out::Started { thread: index_of(old) as usize }
            &&& x.events[21] is Resume && x.events[21]->Resume_ticket == old
            &&& x.outs[21] is Refused
            &&& x.events[22] == Event::Suspend { core: 0, reason: Reason::Interrupt }
            &&& x.outs[22] is Suspended && new != old && index_of(new) == index_of(old)
            &&& x.events[23] is Resume && x.events[23]->Resume_ticket == old
            &&& x.outs[23] == Out::Refused(Refusal::BadTicket)
            &&& x.events[24] is Resume && x.events[24]->Resume_ticket == new
            &&& x.outs[24] is Resumed
            &&& x.events[25] == Event::Exit { core: 0 }
            &&& x.outs[25] == Out::Exited
        }),
{
    let x19 = run_close_while_suspended(s0);
    let s19 = now(x19);
    assert(s19 == x19.states[19]);
    reachable_states_are_sound(x19, 19);
    sizes_stay(x19, 0, 19);
    let old = x19.outs[11]->Suspended_ticket;
    let b = index_of(old);
    let x20 = go(x19, Event::Resume { core: 0, ticket: old, answer: some_answer() });
    assert(said(x20) == Out::Refused(Refusal::BadTicket));
    let x21 = go(x20, Event::Enter { core: 0 });
    let s21 = now(x21);
    assert(s19.threads[b].run == Run::Free);
    assert(said(x21) is Started);
    // The other slot is in use, by a thread on core 1.
    assert(said(x21) == Out::Started { thread: b as usize });
    let x22 = go(x21, Event::Resume { core: 0, ticket: old, answer: some_answer() });
    assert(said(x22) is Refused);
    let x23 = go(x22, Event::Suspend { core: 0, reason: Reason::Interrupt });
    let s23 = now(x23);
    let new = said(x23)->Suspended_ticket;
    assert(s21.threads[b].serial == 1);
    assert(new == number(b, 1));
    let x24 = go(x23, Event::Resume { core: 0, ticket: old, answer: some_answer() });
    assert(said(x24) == Out::Refused(Refusal::BadTicket));
    let x25 = go(x24, Event::Resume { core: 0, ticket: new, answer: some_answer() });
    let s25 = now(x25);
    assert(said(x25) is Resumed);
    let x26 = go(x25, Event::Exit { core: 0 });
    assert forall|o: int| !#[trigger] s25.holds(b, o) by {
        assert(!s19.holds(b, o));
    }
    assert(said(x26) == Out::Exited);
    x26
}

/// Where `run_crash_while_another_waits` stands after 18 events: thread A, on core 1, has left the TA
/// that crashed. Thread B is suspended, and is its last user.
spec fn waits_at_dead_ta(s: State, a: int, b: int, i: int, k: int, m: int) -> bool {
    &&& inv(s)
    &&& a != b
    &&& s.cores.len() >= 2
    &&& s.cores[0] is None
    &&& s.cores[1] == Some(a as usize)
    &&& s.is_thread(b)
    &&& s.threads[b].run == Run::Suspended(wait())
    &&& s.threads[b].serial == 0
    &&& s.is_obj(i) && s.is_obj(k) && s.is_obj(m)
    &&& i != k && k != m && i != m
    &&& s.objs[i] == Object { kind: Kind::Instance, phase: Phase::Closing, serial: 0, parent: None, inside: None }
    &&& s.objs[k] == Object { kind: Kind::Session, phase: Phase::Live, serial: 0, parent: None, inside: None }
    &&& only(s, b, i)
    &&& forall|t: int| #[trigger] s.holds(t, k) <==> t == a || t == b
    &&& s.holds(a, m)
    &&& forall|o: int| #[trigger] s.holds(b, o) ==> o == i || o == k
}

/// The first 18 events of `run_crash_while_another_waits`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn crash_while_another_waits(s0: State) -> (r: (Execution, int, int, int, int, int))
    requires
        roomy(s0),
    ensures
        r.0.valid(),
        r.0.states[0] == s0,
        r.0.outs.len() == 18,
        waits_at_dead_ta(now(r.0), r.1, r.2, r.3, r.4, r.5),
        ({
            let (x, i, k, b) = (r.0, r.3 as usize, r.4 as usize, r.2 as usize);
            // Thread A asks Linux for something inside the TA.
            &&& x.events[7] == Event::EnterTa { core: 0, obj: i } && x.outs[7] == Out::Entered
            &&& x.events[8] == Event::Suspend { core: 0, reason: load() } && x.outs[8] is Suspended
            // Thread B uses the same session, but cannot enter the TA, so it waits.
            &&& x.events[9] == Event::Enter { core: 1 } && x.outs[9] is Started
            &&& x.events[10] is Pin && x.outs[10] is Pinned
            &&& x.events[11] == Event::PinInstance { core: 1, session: k } && x.outs[11] == Out::Pinned { obj: i }
            &&& x.events[12] == Event::EnterTa { core: 1, obj: i } && x.outs[12] == Out::Refused(Refusal::Occupied)
            &&& x.events[13] == Event::Suspend { core: 1, reason: wait() } && x.outs[13] is Suspended
            // A goes on, on another core and for its own reason. The TA crashes.
            &&& x.events[14] is Resume && x.events[14].core() == 1
            &&& x.events[14]->Resume_ticket == x.outs[8]->Suspended_ticket
            &&& x.outs[14] matches Out::Resumed { reason, answer, .. } && reason == load() && answer == Some(some_answer())
            &&& x.events[15] == Event::Kill { core: 1, obj: i } && x.outs[15] == Out::Killed
            // A finds B, which it must wake, and leaves.
            &&& x.events[16] == Event::Others { core: 1, obj: i, from: 0 } && x.outs[16] == Out::Other { user: Some(b) }
            &&& x.events[17] == Event::Unpin { core: 1, obj: i } && x.outs[17] == Out::Unpinned { wake: Some(b) }
            &&& x.outs[9] == Out::Started { thread: b }
            &&& x.outs[10] == Out::Pinned { obj: k }
            &&& x.outs[13] == Out::Suspended { ticket: number(r.2, 0) as u32 }
        }),
{
    let (x7, a, i, k, m) = setting_up(s0);
    let s7 = now(x7);
    let hk = number(k, 0) as u32;
    let (ui, uk) = (i as usize, k as usize);
    assert(s7.holds(a, i) && s7.holds(a, k) && s7.holds(a, m));
    let x8 = go(x7, Event::EnterTa { core: 0, obj: ui });
    let s8 = now(x8);
    assert(said(x8) == Out::Entered);
    assert(s8.holds(a, i) && s8.holds(a, k) && s8.holds(a, m));
    let x9 = go(x8, Event::Suspend { core: 0, reason: load() });
    let ta = said(x9)->Suspended_ticket;
    let s9 = now(x9);
    assert(index_of(ta) == a);
    let x10 = go(x9, Event::Enter { core: 1 });
    let s10 = now(x10);
    assert(said(x10) is Started) by {
        let t = if a == 0 { 1int } else { 0int };
        assert(s9.threads[t].run == Run::Free);
    }
    let b = said(x10)->Started_thread as int;
    assert(a != b);
    assert forall|o: int| !#[trigger] s10.holds(b, o) by {
        assert(!s9.holds(b, o));
    }
    let x11 = go(x10, Event::Pin { core: 1, kind: Kind::Session, handle: hk });
    let s11 = now(x11);
    assert(said(x11) == Out::Pinned { obj: uk });
    assert(s11.holds(b, k) && !s11.holds(b, i));
    let x12 = go(x11, Event::PinInstance { core: 1, session: uk });
    let s12 = now(x12);
    assert(said(x12) == Out::Pinned { obj: ui });
    assert(s12.holds(b, i));
    let x13 = go(x12, Event::EnterTa { core: 1, obj: ui });
    assert(said(x13) == Out::Refused(Refusal::Occupied));
    let x14 = go(x13, Event::Suspend { core: 1, reason: wait() });
    let tb = said(x14)->Suspended_ticket;
    let s14 = now(x14);
    assert(index_of(tb) == b);
    let x15 = go(x14, Event::Resume { core: 1, ticket: ta, answer: some_answer() });
    let s15 = now(x15);
    assert(said(x15) is Resumed);
    // Only A and B use the TA and its session.
    assert(forall|t: int| #[trigger] s15.holds(t, i) <==> t == a || t == b);
    assert(forall|t: int| #[trigger] s15.holds(t, k) <==> t == a || t == b);
    let x16 = go(x15, Event::Kill { core: 1, obj: ui });
    let s16 = now(x16);
    assert(said(x16) == Out::Killed);
    assert(s15.is_child(k, i));
    assert(s16.objs[k].parent is None);
    assert(forall|j: int| !#[trigger] s16.is_child(j, i)) by {
        crash_cuts_all_sessions(s15, Event::Kill { core: 1, obj: ui }, said(x16), s16);
    }
    assert(forall|t: int| #[trigger] s16.holds(t, i) <==> t == a || t == b);
    let x17 = go(x16, Event::Others { core: 1, obj: ui, from: 0 });
    let s17 = now(x17);
    assert(s16.holds(b, i) && s16.holds(a, i));
    assert(said(x17)->Other_user is Some);
    assert(said(x17) == Out::Other { user: Some(b as usize) });
    let x18 = go(x17, Event::Unpin { core: 1, obj: ui });
    let s18 = now(x18);
    assert(only(s18, b, i));
    waiting_closer_is_woken(s17, Event::Unpin { core: 1, obj: ui }, said(x18), s18, b as usize, i);
    assert(!s10.holds(b, m));
    assert forall|o: int| #[trigger] s18.holds(b, o) implies o == i || o == k by {
        assert(!s10.holds(b, o));
    }
    (x18, a, b, i, k, m)
}

/// Where that run stands after 22 events: the TA is released, and its session is left.
spec fn dead_ta_is_gone(s: State, a: int, b: int, i: int, k: int, m: int) -> bool {
    &&& inv(s)
    &&& a != b
    &&& s.cores.len() >= 2
    &&& s.cores[0] == Some(b as usize)
    &&& s.cores[1] == Some(a as usize)
    &&& s.is_obj(i) && s.is_obj(k) && s.is_obj(m)
    &&& i != k && k != m && i != m
    &&& s.objs[i].phase == Phase::Free
    &&& s.objs[k] == Object { kind: Kind::Session, phase: Phase::Live, serial: 0, parent: None, inside: None }
    &&& forall|t: int| #[trigger] s.holds(t, k) <==> t == a || t == b
    &&& s.holds(a, m)
    &&& forall|o: int| #[trigger] s.holds(b, o) ==> o == k
}

/// No session leads to a TA that is not alive.
proof fn dead_has_no_child(s: State, i: int)
    requires
        inv(s),
        s.is_obj(i),
        s.objs[i].phase != Phase::Live,
    ensures
        !s.has_child(i),
{
    assert forall|j: int| !#[trigger] s.is_child(j, i) by {
        if s.is_child(j, i) {
            parent_is_live(s, j);
        }
    }
}

/// The first 22 events of `run_crash_while_another_waits`: thread B, now on core 0, has cleared away the
/// TA that crashed.
#[verifier::rlimit(20)]
#[verifier::spinoff_prover]
proof fn dead_ta_is_cleared(s0: State) -> (r: (Execution, int, int, int, int, int))
    requires
        roomy(s0),
    ensures
        r.0.valid(),
        r.0.states[0] == s0,
        r.0.outs.len() == 22,
        dead_ta_is_gone(now(r.0), r.1, r.2, r.3, r.4, r.5),
        ({
            let (x, i, k, b) = (r.0, r.3 as usize, r.4 as usize, r.2 as usize);
            // Thread A asks Linux for something inside the TA.
            &&& x.events[7] == Event::EnterTa { core: 0, obj: i } && x.outs[7] == Out::Entered
            &&& x.events[8] == Event::Suspend { core: 0, reason: load() } && x.outs[8] is Suspended
            // Thread B uses the same session, but cannot enter the TA, so it waits.
            &&& x.events[9] == Event::Enter { core: 1 } && x.outs[9] is Started
            &&& x.events[10] is Pin && x.outs[10] is Pinned
            &&& x.events[11] == Event::PinInstance { core: 1, session: k } && x.outs[11] == Out::Pinned { obj: i }
            &&& x.events[12] == Event::EnterTa { core: 1, obj: i } && x.outs[12] == Out::Refused(Refusal::Occupied)
            &&& x.events[13] == Event::Suspend { core: 1, reason: wait() } && x.outs[13] is Suspended
            // A goes on, on another core and for its own reason. The TA crashes.
            &&& x.events[14] is Resume && x.events[14].core() == 1
            &&& x.events[14]->Resume_ticket == x.outs[8]->Suspended_ticket
            &&& x.outs[14] matches Out::Resumed { reason, answer, .. } && reason == load() && answer == Some(some_answer())
            &&& x.events[15] == Event::Kill { core: 1, obj: i } && x.outs[15] == Out::Killed
            // A finds B, which it must wake, and leaves.
            &&& x.events[16] == Event::Others { core: 1, obj: i, from: 0 } && x.outs[16] == Out::Other { user: Some(b) }
            &&& x.events[17] == Event::Unpin { core: 1, obj: i } && x.outs[17] == Out::Unpinned { wake: Some(b) }
            &&& x.outs[9] == Out::Started { thread: b }
            &&& x.outs[10] == Out::Pinned { obj: k }
            // B goes on, finds the TA dead, and as the last user clears it away.
            &&& x.events[18] is Resume && x.outs[18] == Out::Resumed { thread: b, reason: wait(), answer: Some(some_answer()) }
            &&& x.events[19] == Event::EnterTa { core: 0, obj: i } && x.outs[19] == Out::Refused(Refusal::Ended)
            &&& x.events[20] == Event::Unpin { core: 0, obj: i } && x.outs[20] == Out::Last { inside: false }
            &&& x.events[21] == Event::Release { core: 0, obj: i } && x.outs[21] == Out::Released
        }),
{
    let (x18, a, b, i, k, m) = crash_while_another_waits(s0);
    let s18 = now(x18);
    let tb = number(b, 0) as u32;
    let (ui, uk) = (i as usize, k as usize);
    let x19 = go(x18, Event::Resume { core: 0, ticket: tb, answer: some_answer() });
    let s19 = now(x19);
    assert(said(x19) is Resumed);
    assert(only(s19, b, i));
    let x20 = go(x19, Event::EnterTa { core: 0, obj: ui });
    assert(said(x20) == Out::Refused(Refusal::Ended));
    let x21 = go(x20, Event::Unpin { core: 0, obj: ui });
    let s21 = now(x21);
    dead_has_no_child(s19, i);
    assert(said(x21) == Out::Last { inside: false });
    same_holders(s19, s21);
    assert(only(s21, b, i));
    let x22 = go(x21, Event::Release { core: 0, obj: ui });
    let s22 = now(x22);
    assert(said(x22) == Out::Released);
    assert(s22.holds(a, m)) by {
        assert(s18.holds(a, m));
    }
    assert forall|o: int| #[trigger] s22.holds(b, o) implies o == k by {
        assert(s18.holds(b, o));
    }
    (x22, a, b, i, k, m)
}

/// A call is suspended inside a TA. A second call wants to enter the same TA and must wait. The first
/// call goes on, the TA crashes, and the one who waits is found and told. It finds the TA dead and, as
/// the last user, clears it away without entering it. The session stays, as an answer to its client,
/// until the client closes it.
#[verifier::rlimit(20)]
#[verifier::spinoff_prover]
pub proof fn run_crash_while_another_waits(s0: State) -> (x: Execution)
    requires
        roomy(s0),
    ensures
        x.valid(),
        x.states[0] == s0,
        x.outs.len() == 29,
        ({
            let i = x.events[7]->EnterTa_obj;
            let k = x.outs[10]->Pinned_obj;
            let b = x.outs[9]->Started_thread;
            // Thread A asks Linux for something inside the TA.
            &&& x.events[7] == Event::EnterTa { core: 0, obj: i } && x.outs[7] == Out::Entered
            &&& x.events[8] == Event::Suspend { core: 0, reason: load() } && x.outs[8] is Suspended
            // Thread B uses the same session, but cannot enter the TA, so it waits.
            &&& x.events[9] == Event::Enter { core: 1 } && x.outs[9] is Started
            &&& x.events[10] is Pin && x.outs[10] is Pinned
            &&& x.events[11] == Event::PinInstance { core: 1, session: k } && x.outs[11] == Out::Pinned { obj: i }
            &&& x.events[12] == Event::EnterTa { core: 1, obj: i } && x.outs[12] == Out::Refused(Refusal::Occupied)
            &&& x.events[13] == Event::Suspend { core: 1, reason: wait() } && x.outs[13] is Suspended
            // A goes on, on another core and for its own reason. The TA crashes.
            &&& x.events[14] is Resume && x.events[14].core() == 1
            &&& x.events[14]->Resume_ticket == x.outs[8]->Suspended_ticket
            &&& x.outs[14] matches Out::Resumed { reason, answer, .. } && reason == load() && answer == Some(some_answer())
            &&& x.events[15] == Event::Kill { core: 1, obj: i } && x.outs[15] == Out::Killed
            // A finds B, which it must wake, and leaves.
            &&& x.events[16] == Event::Others { core: 1, obj: i, from: 0 } && x.outs[16] == Out::Other { user: Some(b) }
            &&& x.events[17] == Event::Unpin { core: 1, obj: i } && x.outs[17] == Out::Unpinned { wake: Some(b) }
            // B goes on, finds the TA dead, and as the last user clears it away.
            &&& x.events[18] is Resume && x.outs[18] == Out::Resumed { thread: b, reason: wait(), answer: Some(some_answer()) }
            &&& x.events[19] == Event::EnterTa { core: 0, obj: i } && x.outs[19] == Out::Refused(Refusal::Ended)
            &&& x.events[20] == Event::Unpin { core: 0, obj: i } && x.outs[20] == Out::Last { inside: false }
            &&& x.events[21] == Event::Release { core: 0, obj: i } && x.outs[21] == Out::Released
            // From now on the session leads nowhere. Its client closes it.
            &&& x.events[22] == Event::PinInstance { core: 0, session: k }
            &&& x.outs[22] == Out::Refused(Refusal::TargetDead)
            &&& x.events[23] == Event::Unpin { core: 0, obj: k } && x.outs[23] == Out::Unpinned { wake: None }
            &&& x.events[24] == Event::Unpin { core: 1, obj: k } && x.outs[24] == Out::Unpinned { wake: None }
            &&& x.events[25] is Close && x.outs[25] == Out::CloseBegun { obj: k }
            &&& x.events[26] == Event::Release { core: 0, obj: k } && x.outs[26] == Out::Released
            &&& x.states[27].objs[i as int].phase == Phase::Free && x.states[27].objs[k as int].phase == Phase::Free
            &&& x.events[27] == Event::Exit { core: 0 } && x.outs[27] == Out::Exited
            // A still holds the registration of memory, so it cannot end yet.
            &&& x.events[28] == Event::Exit { core: 1 } && x.outs[28] == Out::Refused(Refusal::HoldsPins)
        }),
{
    let (x22, a, b, i, k, m) = dead_ta_is_cleared(s0);
    let s22 = now(x22);
    let hk = number(k, 0) as u32;
    let (ui, uk) = (i as usize, k as usize);
    assert(s22.holds(b, k) && s22.holds(a, k));
    assert(forall|t: int| #[trigger] s22.holds(t, k) <==> t == a || t == b);
    let x23 = go(x22, Event::PinInstance { core: 0, session: uk });
    assert(said(x23) == Out::Refused(Refusal::TargetDead));
    let x24 = go(x23, Event::Unpin { core: 0, obj: uk });
    let s24 = now(x24);
    assert(said(x24) == Out::Unpinned { wake: None });
    assert(forall|t: int| #[trigger] s24.holds(t, k) <==> t != b && s22.holds(t, k));
    assert(only(s24, a, k));
    let x25 = go(x24, Event::Unpin { core: 1, obj: uk });
    let s25 = now(x25);
    assert(said(x25) == Out::Unpinned { wake: None });
    assert(forall|t: int| #[trigger] s25.holds(t, k) <==> t != a && s24.holds(t, k));
    assert(forall|t: int| !#[trigger] s25.holds(t, k));
    let x26 = go(x25, Event::Close { core: 0, kind: Kind::Session, handle: hk });
    let s26 = now(x26);
    assert(said(x26) == Out::CloseBegun { obj: uk });
    let x27 = go(x26, Event::Release { core: 0, obj: uk });
    let s27 = now(x27);
    assert(forall|t: int| #[trigger] s26.holds(t, k) <==> t == b || s25.holds(t, k));
    assert(only(s26, b, k));
    assert(said(x27) == Out::Released);
    assert forall|o: int| !#[trigger] s27.holds(b, o) by {
        assert(s27.holds(b, o) ==> s22.holds(b, o));
    }
    assert(s27.holds(a, m));
    let x28 = go(x27, Event::Exit { core: 0 });
    let s28 = now(x28);
    assert(said(x28) == Out::Exited);
    assert(s28.holds(a, m));
    let x29 = go(x28, Event::Exit { core: 1 });
    assert(said(x29) == Out::Refused(Refusal::HoldsPins));
    x29
}

/// Where `run_ta_ends_with_its_last_session` stands after 10 events: thread A closes the session, and
/// nobody uses the instance.
spec fn closes_session(s: State, a: int, i: int, k: int) -> bool {
    &&& inv(s)
    &&& s.cores.len() >= 1
    &&& s.cores[0] == Some(a as usize)
    &&& s.is_obj(i) && s.is_obj(k) && i != k
    &&& s.objs[i] == Object { kind: Kind::Instance, phase: Phase::Live, serial: 0, parent: None, inside: None }
    &&& s.objs[k] == Object { kind: Kind::Session, phase: Phase::Closing, serial: 0, parent: Some(i as usize), inside: None }
    &&& forall|j: int| #[trigger] s.is_child(j, i) ==> j == k
    &&& forall|t: int| !#[trigger] s.holds(t, i)
    &&& only(s, a, k)
}

/// The first 10 events of `run_ta_ends_with_its_last_session`.
proof fn last_session_is_closed(s0: State) -> (r: (Execution, int, int, int))
    requires
        roomy(s0),
    ensures
        r.0.valid(),
        r.0.states[0] == s0,
        r.0.outs.len() == 10,
        closes_session(now(r.0), r.1, r.2, r.3),
        ({
            let (x, i, k) = (r.0, r.2 as usize, r.3 as usize);
            // The call that made TA and session leaves them. Both stay.
            &&& x.events[7] == Event::Unpin { core: 0, obj: k } && x.outs[7] == Out::Unpinned { wake: None }
            &&& x.events[8] == Event::Unpin { core: 0, obj: i } && x.outs[8] == Out::Unpinned { wake: None }
            // The session is closed, and the TA is told.
            &&& x.events[9] is Close && x.outs[9] == Out::CloseBegun { obj: k }
        }),
{
    let (x7, a, i, k, m) = setting_up(s0);
    let s7 = now(x7);
    let hk = number(k, 0) as u32;
    let (ui, uk) = (i as usize, k as usize);
    assert(s7.holds(a, i) && s7.holds(a, k) && s7.holds(a, m));
    assert(s7.is_child(k, i));
    let x8 = go(x7, Event::Unpin { core: 0, obj: uk });
    let s8 = now(x8);
    assert(said(x8) == Out::Unpinned { wake: None });
    assert(forall|t: int| !#[trigger] s8.holds(t, k));
    assert(s8.is_child(k, i));
    assert(only(s8, a, i));
    let x9 = go(x8, Event::Unpin { core: 0, obj: ui });
    let s9 = now(x9);
    assert(said(x9) == Out::Unpinned { wake: None });
    assert(forall|t: int| !#[trigger] s9.holds(t, i));
    assert(forall|t: int| !#[trigger] s9.holds(t, k));
    let x10 = go(x9, Event::Close { core: 0, kind: Kind::Session, handle: hk });
    let s10 = now(x10);
    assert(said(x10) == Out::CloseBegun { obj: uk });
    assert(only(s10, a, k));
    assert(forall|j: int| #[trigger] s10.is_child(j, i) ==> s7.is_child(j, i));
    assert(forall|t: int| #[trigger] s10.holds(t, i) ==> s9.holds(t, i));
    (x10, a, i, k)
}

/// The first 15 events: the TA has heard of the end of the session, which is released.
proof fn last_session_ends(s0: State) -> (r: (Execution, int, int, int))
    requires
        roomy(s0),
    ensures
        r.0.valid(),
        r.0.states[0] == s0,
        r.0.outs.len() == 15,
        ({
            let s = now(r.0);
            let (x, i, k) = (r.0, r.2 as usize, r.3 as usize);
            &&& inv(s)
            &&& s.cores.len() >= 1
            &&& s.cores[0] == Some(r.1 as usize)
            &&& s.is_obj(r.2) && s.is_obj(r.3) && r.2 != r.3
            &&& s.objs[r.2] == Object { kind: Kind::Instance, phase: Phase::Live, serial: 0, parent: None, inside: None }
            &&& s.objs[r.3].phase == Phase::Free
            &&& !s.has_child(r.2)
            &&& only(s, r.1, r.2)
            // The call that made TA and session leaves them. Both stay.
            &&& x.events[7] == Event::Unpin { core: 0, obj: k } && x.outs[7] == Out::Unpinned { wake: None }
            &&& x.events[8] == Event::Unpin { core: 0, obj: i } && x.outs[8] == Out::Unpinned { wake: None }
            // The session is closed, and the TA is told.
            &&& x.events[9] is Close && x.outs[9] == Out::CloseBegun { obj: k }
            &&& x.events[10] == Event::Look { core: 0, obj: k }
            &&& x.outs[10] == Out::Seen { phase: Phase::Closing, sole: true }
            &&& x.events[11] == Event::PinInstance { core: 0, session: k } && x.outs[11] == Out::Pinned { obj: i }
            &&& x.events[12] == Event::EnterTa { core: 0, obj: i } && x.outs[12] == Out::Entered
            &&& x.events[13] == Event::LeaveTa { core: 0, obj: i } && x.outs[13] == Out::Left
            &&& x.events[14] == Event::Release { core: 0, obj: k } && x.outs[14] == Out::Released
        }),
{
    let (x10, a, i, k) = last_session_is_closed(s0);
    let s10 = now(x10);
    let (ui, uk) = (i as usize, k as usize);
    assert(!s10.has_child(k)) by {
        reveal(parents_live);
        assert(forall|j: int| #[trigger] s10.is_child(j, k) ==> s10.objs[j].parent == Some(uk));
    }
    let x11 = go(x10, Event::Look { core: 0, obj: uk });
    assert(s10.holds(a, k));
    assert(said(x11) == Out::Seen { phase: Phase::Closing, sole: true });
    let x12 = go(x11, Event::PinInstance { core: 0, session: uk });
    let s12 = now(x12);
    assert(!s10.holds(a, i));
    assert(said(x12) == Out::Pinned { obj: ui });
    assert(forall|t: int| #[trigger] s12.holds(t, i) <==> t == a || s10.holds(t, i));
    assert(forall|t: int| #[trigger] s12.holds(t, k) == s10.holds(t, k));
    assert(only(s12, a, i) && only(s12, a, k));
    let x13 = go(x12, Event::EnterTa { core: 0, obj: ui });
    let s13 = now(x13);
    assert(said(x13) == Out::Entered);
    same_holders(s12, s13);
    assert(only(s13, a, i) && only(s13, a, k));
    let x14 = go(x13, Event::LeaveTa { core: 0, obj: ui });
    let s14 = now(x14);
    assert(said(x14) == Out::Left);
    same_holders(s13, s14);
    assert(only(s14, a, i) && only(s14, a, k));
    let x15 = go(x14, Event::Release { core: 0, obj: uk });
    let s15 = now(x15);
    assert(said(x15) == Out::Released);
    assert(only(s15, a, i));
    assert(!s15.has_child(i)) by {
        assert(forall|j: int| #[trigger] s15.is_child(j, i) ==> s10.is_child(j, i) && j != k);
    }
    (x15, a, i, k)
}

/// The last session of a TA is closed. The thread that closes it calls the TA twice more: to end the
/// session, and then, as the last user of the TA, to end the TA. Then it clears the memory away.
pub proof fn run_ta_ends_with_its_last_session(s0: State) -> (x: Execution)
    requires
        roomy(s0),
    ensures
        x.valid(),
        x.states[0] == s0,
        x.outs.len() == 19,
        ({
            let i = x.events[8]->Unpin_obj;
            let k = x.events[7]->Unpin_obj;
            // The call that made TA and session leaves them. Both stay.
            &&& x.events[7] == Event::Unpin { core: 0, obj: k } && x.outs[7] == Out::Unpinned { wake: None }
            &&& x.events[8] == Event::Unpin { core: 0, obj: i } && x.outs[8] == Out::Unpinned { wake: None }
            // The session is closed, and the TA is told.
            &&& x.events[9] is Close && x.outs[9] == Out::CloseBegun { obj: k }
            &&& x.events[10] == Event::Look { core: 0, obj: k }
            &&& x.outs[10] == Out::Seen { phase: Phase::Closing, sole: true }
            &&& x.events[11] == Event::PinInstance { core: 0, session: k } && x.outs[11] == Out::Pinned { obj: i }
            &&& x.events[12] == Event::EnterTa { core: 0, obj: i } && x.outs[12] == Out::Entered
            &&& x.events[13] == Event::LeaveTa { core: 0, obj: i } && x.outs[13] == Out::Left
            &&& x.events[14] == Event::Release { core: 0, obj: k } && x.outs[14] == Out::Released
            // Nobody uses the TA any more. It gets its last call.
            &&& x.events[15] == Event::Unpin { core: 0, obj: i } && x.outs[15] == Out::Last { inside: true }
            &&& x.events[16] == Event::LeaveTa { core: 0, obj: i } && x.outs[16] == Out::Left
            &&& x.events[17] == Event::EnterTa { core: 0, obj: i } && x.outs[17] == Out::Refused(Refusal::Ended)
            &&& x.events[18] == Event::Release { core: 0, obj: i } && x.outs[18] == Out::Released
            &&& x.states[19].objs[i as int].phase == Phase::Free && x.states[19].objs[k as int].phase == Phase::Free
        }),
{
    let (x15, a, i, k) = last_session_ends(s0);
    let s15 = now(x15);
    let (ui, uk) = (i as usize, k as usize);
    let x16 = go(x15, Event::Unpin { core: 0, obj: ui });
    let s16 = now(x16);
    assert(s15.holds(a, i));
    assert(said(x16) == Out::Last { inside: true });
    same_holders(s15, s16);
    assert(only(s16, a, i));
    let x17 = go(x16, Event::LeaveTa { core: 0, obj: ui });
    let s17 = now(x17);
    assert(said(x17) == Out::Left);
    same_holders(s16, s17);
    assert(only(s17, a, i));
    let x18 = go(x17, Event::EnterTa { core: 0, obj: ui });
    assert(said(x18) == Out::Refused(Refusal::Ended));
    let x19 = go(x18, Event::Release { core: 0, obj: ui });
    assert(said(x19) == Out::Released);
    x19
}

/// There is a start that is large enough for these runs.
pub proof fn roomy_starts_exist() -> (s: State)
    ensures
        roomy(s),
{
    let none = Seq::new(3, |o: int| false);
    let t = Thread { run: Run::Free, serial: 0, pins: none };
    let o = |kind: Kind| Object { kind, phase: Phase::Free, serial: 0, parent: None, inside: None };
    let s = State {
        cores: seq![None, None],
        threads: seq![t, t],
        objs: seq![o(Kind::Instance), o(Kind::Session), o(Kind::Memory)],
    };
    assert(s.objs[0].kind == Kind::Instance);
    assert(s.objs[1].kind == Kind::Session);
    assert(s.objs[2].kind == Kind::Memory);
    s
}

} // verus!
