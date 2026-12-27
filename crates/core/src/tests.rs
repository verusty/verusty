//! Tests of the compiled code on the host. The proofs say more, but they are about the source.
use crate::model::*;
use crate::route::Shared;
use crate::thread::Table;

const KINDS: [Kind; 3] = [Kind::Instance, Kind::Session, Kind::Memory];
const ANSWER: Answer = Answer {
    a: 1,
    b: 2,
    c: 3,
    d: 4,
};
const WAIT: Reason = Reason::Rpc(1);

/// Several cores can only use the lock if this compiles.
const _: () = {
    const fn sync<T: Sync>() {}
    sync::<Shared>()
};

fn resume(core: usize, ticket: u32) -> Event {
    Event::Resume {
        core,
        ticket,
        answer: ANSWER,
    }
}

fn check<const C: usize, const T: usize, const O: usize>(
    t: &mut Table<C, T, O>,
    steps: &[(Event, Out)],
) {
    for (n, (event, out)) in steps.iter().enumerate() {
        assert_eq!(t.step(*event), *out, "step {n}: {event:?}");
    }
}

/// The run of `runs::run_close_while_suspended`, and the slot used again.
#[test]
fn close_while_suspended() {
    let mut t = Table::<2, 2, 3>::new(KINDS);
    let memory = 3;
    let steps = [
        (Event::Enter { core: 0 }, Out::Started { thread: 0 }),
        (
            Event::Create {
                core: 0,
                kind: Kind::Memory,
                parent: None,
            },
            Out::Created {
                obj: 2,
                handle: memory,
            },
        ),
        (Event::Publish { core: 0, obj: 2 }, Out::Published),
        (
            Event::Suspend {
                core: 0,
                reason: Reason::Interrupt,
            },
            Out::Suspended { ticket: 1 },
        ),
        (Event::Enter { core: 0 }, Out::Started { thread: 1 }),
        (
            Event::Close {
                core: 0,
                kind: Kind::Memory,
                handle: memory,
            },
            Out::CloseBegun { obj: 2 },
        ),
        (
            Event::Release { core: 0, obj: 2 },
            Out::Refused(Refusal::InUse),
        ),
        (
            Event::Suspend {
                core: 0,
                reason: WAIT,
            },
            Out::Suspended { ticket: 2 },
        ),
        (
            resume(1, 1),
            Out::Resumed {
                thread: 0,
                reason: Reason::Interrupt,
                answer: None,
            },
        ),
        (resume(0, 1), Out::Refused(Refusal::BadTicket)),
        (
            Event::Unpin { core: 1, obj: 2 },
            Out::Unpinned { wake: Some(1) },
        ),
        (Event::Exit { core: 1 }, Out::Exited),
        (
            resume(0, 2),
            Out::Resumed {
                thread: 1,
                reason: WAIT,
                answer: Some(ANSWER),
            },
        ),
        (Event::Release { core: 0, obj: 2 }, Out::Released),
        (
            Event::Pin {
                core: 0,
                kind: Kind::Memory,
                handle: memory,
            },
            Out::Refused(Refusal::BadHandle),
        ),
        (
            Event::Create {
                core: 0,
                kind: Kind::Memory,
                parent: None,
            },
            Out::Created {
                obj: 2,
                handle: INDEXES + 3,
            },
        ),
        (Event::Exit { core: 0 }, Out::Refused(Refusal::HoldsPins)),
        (
            Event::Unpin { core: 0, obj: 2 },
            Out::Last { inside: false },
        ),
        (Event::Release { core: 0, obj: 2 }, Out::Released),
        (Event::Exit { core: 0 }, Out::Exited),
        (Event::Enter { core: 0 }, Out::Started { thread: 0 }),
        (
            Event::Suspend {
                core: 0,
                reason: WAIT,
            },
            Out::Suspended {
                ticket: INDEXES + 1,
            },
        ),
        (resume(0, 1), Out::Refused(Refusal::BadTicket)),
    ];
    check(&mut t, &steps);
}

/// Two sessions of one TA. The second is closed while a call in the first is suspended inside the TA.
/// The thread that closes is the only user of its session, but must still wait to enter the TA.
#[test]
fn close_beside_a_suspended_call() {
    let mut t = Table::<2, 2, 3>::new([Kind::Instance, Kind::Session, Kind::Session]);
    let second = 3;
    let session = |obj, handle| {
        [
            (
                Event::Create {
                    core: 0,
                    kind: Kind::Session,
                    parent: Some(0),
                },
                Out::Created { obj, handle },
            ),
            (Event::Publish { core: 0, obj }, Out::Published),
        ]
    };
    check(
        &mut t,
        &[
            (Event::Enter { core: 0 }, Out::Started { thread: 0 }),
            (
                Event::Create {
                    core: 0,
                    kind: Kind::Instance,
                    parent: None,
                },
                Out::Created { obj: 0, handle: 1 },
            ),
            (Event::Publish { core: 0, obj: 0 }, Out::Published),
        ],
    );
    check(&mut t, &session(1, 2));
    check(&mut t, &session(2, second));
    check(
        &mut t,
        &[
            (
                Event::Unpin { core: 0, obj: 2 },
                Out::Unpinned { wake: None },
            ),
            (Event::EnterTa { core: 0, obj: 0 }, Out::Entered),
            (
                Event::Suspend {
                    core: 0,
                    reason: Reason::Rpc(7),
                },
                Out::Suspended { ticket: 1 },
            ),
            (Event::Enter { core: 1 }, Out::Started { thread: 1 }),
            (
                Event::Close {
                    core: 1,
                    kind: Kind::Session,
                    handle: second,
                },
                Out::CloseBegun { obj: 2 },
            ),
            (
                Event::PinInstance {
                    core: 1,
                    session: 2,
                },
                Out::Pinned { obj: 0 },
            ),
            (
                Event::Look { core: 1, obj: 2 },
                Out::Seen {
                    phase: Phase::Closing,
                    sole: true,
                },
            ),
            (
                Event::EnterTa { core: 1, obj: 0 },
                Out::Refused(Refusal::Occupied),
            ),
            (
                Event::Kill { core: 1, obj: 0 },
                Out::Refused(Refusal::NotInside),
            ),
            (
                Event::Suspend {
                    core: 1,
                    reason: WAIT,
                },
                Out::Suspended { ticket: 2 },
            ),
            (
                resume(0, 1),
                Out::Resumed {
                    thread: 0,
                    reason: Reason::Rpc(7),
                    answer: Some(ANSWER),
                },
            ),
            (
                Event::Unpin { core: 0, obj: 0 },
                Out::Refused(Refusal::Inside),
            ),
            (Event::LeaveTa { core: 0, obj: 0 }, Out::Left),
            (
                Event::Others {
                    core: 0,
                    obj: 0,
                    from: 0,
                },
                Out::Other { user: Some(1) },
            ),
            (
                Event::Others {
                    core: 0,
                    obj: 0,
                    from: 2,
                },
                Out::Other { user: None },
            ),
            (
                Event::Others {
                    core: 0,
                    obj: 0,
                    from: usize::MAX,
                },
                Out::Other { user: None },
            ),
            (
                Event::Unpin { core: 0, obj: 0 },
                Out::Unpinned { wake: None },
            ),
            (
                resume(1, 2),
                Out::Resumed {
                    thread: 1,
                    reason: WAIT,
                    answer: Some(ANSWER),
                },
            ),
            (Event::EnterTa { core: 1, obj: 0 }, Out::Entered),
            (
                Event::Release { core: 1, obj: 0 },
                Out::Refused(Refusal::WrongPhase),
            ),
            (Event::LeaveTa { core: 1, obj: 0 }, Out::Left),
            (Event::Release { core: 1, obj: 2 }, Out::Released),
            (
                Event::Unpin { core: 1, obj: 0 },
                Out::Unpinned { wake: None },
            ),
            (Event::Exit { core: 1 }, Out::Exited),
        ],
    );
}

/// The last call into a TA crashes. Nobody enters it again.
#[test]
fn crash_in_the_last_call() {
    let mut t = Table::<1, 1, 1>::new([Kind::Instance]);
    check(
        &mut t,
        &[
            (Event::Enter { core: 0 }, Out::Started { thread: 0 }),
            (
                Event::Create {
                    core: 0,
                    kind: Kind::Instance,
                    parent: None,
                },
                Out::Created { obj: 0, handle: 1 },
            ),
            (Event::Publish { core: 0, obj: 0 }, Out::Published),
            (Event::Unpin { core: 0, obj: 0 }, Out::Last { inside: true }),
            (
                Event::Release { core: 0, obj: 0 },
                Out::Refused(Refusal::Inside),
            ),
            (Event::Kill { core: 0, obj: 0 }, Out::Killed),
            (
                Event::EnterTa { core: 0, obj: 0 },
                Out::Refused(Refusal::Ended),
            ),
            (
                Event::Unpin { core: 0, obj: 0 },
                Out::Last { inside: false },
            ),
            (Event::Release { core: 0, obj: 0 }, Out::Released),
            (Event::Exit { core: 0 }, Out::Exited),
        ],
    );
}

vstd::prelude::verus! {

fn two_resumes() -> [Option<Out>; 4] {
    let (shared, Tracked(mut c0), Tracked(mut c1)) = Shared::new();
    [
        shared.step(Event::Enter { core: 0 }, Tracked(&mut c0)),
        shared.step(Event::Suspend { core: 0, reason: WAIT }, Tracked(&mut c0)),
        shared.step(resume(1, 1), Tracked(&mut c1)),
        shared.step(resume(0, 1), Tracked(&mut c0)),
    ]
}

} // verus!

/// Two resumes with one ticket, through the lock.
#[test]
fn one_winner_through_the_lock() {
    let outs = [
        Out::Started { thread: 0 },
        Out::Suspended { ticket: 1 },
        Out::Resumed {
            thread: 0,
            reason: WAIT,
            answer: Some(ANSWER),
        },
        Out::Refused(Refusal::BadTicket),
    ];
    assert_eq!(two_resumes(), outs.map(Some));
}

/// Many events with arguments that are often right and often wrong. Nothing panics, and each kind
/// of answer occurs. The test keeps its own record of who is inside which TA.
#[test]
fn hostile_events() {
    let kinds = [
        Kind::Instance,
        Kind::Instance,
        Kind::Session,
        Kind::Session,
        Kind::Session,
        Kind::Memory,
        Kind::Memory,
    ];
    let mut t = Table::<3, 4, 7>::new(kinds);
    let mut seed = 1u64;
    let mut random = |n: u32| {
        // xorshift
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 32) as u32 % n
    };
    // The last number that was given out for each index, and some older ones.
    let mut tickets = [0u32; 4];
    let mut handles = [0u32; 7];
    let mut old = [0u32; 8];
    let mut seen = [0u32; 17];
    let mut runs: [Option<usize>; 3] = [None; 3];
    let mut inside: [Option<usize>; 7] = [None; 7];
    for _ in 0..1_000_000 {
        let core = random(4) as usize;
        let obj = random(8) as usize;
        let (ticket, handle) = match random(20) {
            0 => (random(u32::MAX), random(u32::MAX)),
            1 | 2 => (old[random(8) as usize], old[random(8) as usize]),
            _ => (tickets[random(4) as usize], handles[random(7) as usize]),
        };
        let kind = [Kind::Session, Kind::Instance, Kind::Memory][random(3) as usize];
        let reason = if random(2) == 0 {
            Reason::Interrupt
        } else {
            WAIT
        };
        let event = match random(20) {
            0 => Event::Enter { core },
            1 | 2 => Event::Resume {
                core,
                ticket,
                answer: ANSWER,
            },
            3 => Event::Suspend { core, reason },
            4 | 5 => Event::Exit { core },
            6 => Event::Create {
                core,
                kind,
                parent: if kind == Kind::Session {
                    Some(obj)
                } else {
                    None
                },
            },
            7 => Event::Publish { core, obj },
            8 => Event::Pin { core, kind, handle },
            9 => Event::PinInstance { core, session: obj },
            10 | 11 => Event::Unpin { core, obj },
            12 => Event::Close { core, kind, handle },
            13 => {
                if random(4) == 0 {
                    Event::Kill { core, obj }
                } else {
                    Event::Look { core, obj }
                }
            }
            14 | 15 => Event::EnterTa { core, obj },
            16 => Event::LeaveTa { core, obj },
            17 => Event::Others {
                core,
                obj,
                from: random(6) as usize,
            },
            _ => Event::Release { core, obj },
        };
        let out = t.step(event);
        let class = match out {
            Out::Refused(_) => 0,
            Out::Started { .. } => 1,
            Out::Resumed { .. } => 2,
            Out::Suspended { ticket } => {
                old[random(8) as usize] =
                    core::mem::replace(&mut tickets[(ticket % INDEXES - 1) as usize], ticket);
                3
            }
            Out::Exited => 4,
            Out::Created { obj, handle } => {
                old[random(8) as usize] = core::mem::replace(&mut handles[obj], handle);
                5
            }
            Out::Published => 6,
            Out::Pinned { .. } => 7,
            Out::Unpinned { .. } => 8,
            Out::Last { .. } => 9,
            Out::CloseBegun { .. } => 10,
            Out::Killed => 11,
            Out::Seen { .. } => 12,
            Out::Released => 13,
            Out::Entered => 14,
            Out::Left => 15,
            Out::Other { .. } => 16,
        };
        match out {
            Out::Started { thread } | Out::Resumed { thread, .. } => runs[core] = Some(thread),
            Out::Suspended { .. } | Out::Exited => runs[core] = None,
            Out::Entered => {
                assert_eq!(inside[obj], None);
                inside[obj] = runs[core];
            }
            Out::Last { inside: true } => {
                assert_eq!(inside[obj], None);
                inside[obj] = runs[core];
            }
            Out::Left | Out::Killed => {
                assert_eq!(inside[obj], runs[core]);
                inside[obj] = None;
            }
            Out::Released => assert_eq!(inside[obj], None),
            _ => {}
        }
        seen[class] += 1;
    }
    assert!(seen.iter().all(|&n| n > 100), "{seen:?}");
}
