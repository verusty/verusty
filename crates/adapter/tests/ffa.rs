//! The way by FF-A on the host, with a manager that is only a list.
mod common;
use common::*;
use std::collections::BTreeMap;
use verusty_adapter::asks::NO_MEMORY;
use verusty_adapter::config::*;
use verusty_adapter::ffa::tell;
use verusty_adapter::message::*;
use verusty_adapter::promise::{Manager, Offer};
use verusty_adapter::step::Next;
use verusty_space::user::*;

/// The pages of each share, and how many of them the endpoint knows of those that it has.
#[derive(Default)]
struct Shares {
    all: BTreeMap<u64, Vec<u64>>,
    held: BTreeMap<u64, usize>,
    /// Gives up after so many pages.
    fails_at: Option<usize>,
}

impl Manager for Shares {
    type Rest = ();

    fn retrieve(&mut self, id: u64) -> Option<Offer> {
        assert!(!self.held.contains_key(&id));
        for (id, n) in &self.held {
            assert_eq!(*n, self.all[id].len());
        }
        let pages = self.all.get(&id)?.len() as u64;
        self.held.insert(id, 0);
        Some(Offer {
            pages,
            write: true,
            secure: false,
        })
    }

    fn more(&mut self, id: u64, into: &mut Page) -> Option<usize> {
        let n = self.held.get_mut(&id).unwrap();
        if self.fails_at.is_some_and(|most| *n >= most) {
            self.held.remove(&id);
            return None;
        }
        let pages = &self.all[&id][*n..];
        let count = pages.len().min(PAGE_WORDS / 2);
        assert!(count > 0);
        for (i, page) in pages[..count].iter().enumerate() {
            into[2 * i..][..2].copy_from_slice(&[*page, 1]);
        }
        *n += count;
        Some(count)
    }

    fn relinquish(&mut self, id: u64) {
        assert_eq!(self.held.remove(&id), Some(self.all[&id].len()));
    }
}

struct Ffa {
    m: Machine,
    lender: Shares,
}

/// The share of the page `MESSAGE`.
const OWN: u64 = 1 << 62 | 5;
const SVC: Trap = Trap::Synchronous { esr: 0x15 << 26 };

impl Ffa {
    fn new() -> Self {
        let mut m = Machine::off();
        assert!(start_for(true, &mut m.adapter, LEAF_AT, &mut m.pool));
        let mut lender = Shares::default();
        lender.all.insert(OWN, vec![page(MESSAGE)]);
        Ffa { m, lender }
    }

    fn call(&mut self, core: usize, words: &[u64]) -> Next {
        self.m.linux.writes.clear();
        self.m.linux.memory[MESSAGE][..words.len()].copy_from_slice(words);
        let m = &mut self.m;
        m.adapter.message(
            core,
            OWN,
            0,
            &mut m.frames[core],
            &mut m.linux,
            &mut m.pool,
            &mut self.lender,
        )
    }

    fn stop(&mut self, core: usize, trap: Trap, f: Frame) -> Next {
        let m = &mut self.m;
        m.frames[core] = f;
        m.adapter.stopped(
            core,
            trap,
            &mut m.frames[core],
            &mut m.linux,
            &mut m.pool,
            &mut self.lender,
        )
    }

    fn resume(&mut self, core: usize, ticket: u32) -> Next {
        let m = &mut self.m;
        m.adapter.go_on(
            core,
            ticket,
            &mut m.frames[core],
            &mut m.linux,
            &mut m.pool,
            &mut self.lender,
        )
    }

    fn ret(&self) -> u32 {
        (self.m.linux.memory[MESSAGE][2] >> 32) as u32
    }
}

fn finish() -> Frame {
    let mut f = frame_of(0);
    f.x[8] = FINISH;
    f
}

fn words(next: Next) -> [u32; 5] {
    match next {
        Next::Return(w) => tell(w),
        Next::User { .. } => panic!("runs"),
    }
}

fn runs(next: Next) {
    assert!(matches!(next, Next::User { .. }));
}

/// A buffer of the client, read and write.
fn buffer(low: u64, inside: u64, size: u64, id: u64) -> [u64; 4] {
    [7, low | inside << 48, size, id]
}

fn invoke(session: u32, params: &[[u64; 4]]) -> Vec<u64> {
    let mut w = message(CMD_INVOKE_COMMAND, params);
    w[0] = CMD_INVOKE_COMMAND as u64;
    w[1] = session as u64;
    w
}

fn open(f: &mut Ffa) -> u32 {
    let mut next = f.call(0, &open_of(UUID, &[]));
    while let Next::User { .. } = next {
        assert!(f.lender.held.contains_key(&OWN));
        next = f.stop(0, SVC, finish());
    }
    assert_eq!((words(next), f.ret()), ([0; 5], TEE_SUCCESS));
    assert!(f.lender.held.is_empty());
    f.m.linux.memory[MESSAGE][1] as u32
}

#[test]
fn memory_is_held_from_the_start_to_the_end_of_a_call() {
    let mut f = Ffa::new();
    let session = open(&mut f);
    // Longer than one answer of the manager.
    let long: Vec<u64> = (0..300).map(|i| page(20 + i % 20)).collect();
    f.lender.all.insert(9, long);
    f.lender.all.insert(10, vec![page(20)]);
    let sent = invoke(
        session,
        &[
            buffer(4096, 24, 100, 9),
            buffer(0, 0, 0, NO_MEMORY),
            buffer(8, 0, 8, 10),
        ],
    );
    runs(f.call(1, &sent));
    assert_eq!(
        f.lender.held.keys().copied().collect::<Vec<_>>(),
        [9, 10, OWN]
    );
    assert_eq!(f.m.frames[1].x[4] % 4096, 24);
    // An interrupt, and another call without a thread of its own for this TA. Then this one ends on another core.
    let w = words(f.stop(1, Trap::Foreign, frame_of(1)));
    assert_eq!(w[..4], [0, 2, 0, 0]);
    assert_eq!(f.lender.held.len(), 3);
    runs(f.resume(3, w[4]));
    assert_eq!(
        words(f.resume(2, w[4])),
        [TEE_ERROR_BAD_PARAMETERS, 0, 0, 0, 0]
    );
    assert_eq!(words(f.stop(3, SVC, finish())), [0; 5]);
    assert_eq!(f.ret(), TEE_SUCCESS);
    assert!(f.lender.held.is_empty());
}

#[test]
fn what_is_of_no_use_goes_back_at_once() {
    let mut f = Ffa::new();
    let session = open(&mut f);
    f.lender
        .all
        .insert(9, (0..600).map(|i| page(20 + i % 20)).collect());
    let mut bad = f.lender.all[&9].clone();
    bad[1] = SECURE.start;
    f.lender.all.insert(10, bad);
    f.lender.all.insert(11, vec![page(20); MOST_PAGES + 1]);
    let one = |id| invoke(session, &[buffer(0, 0, 8, id)]);
    for id in [10, 11, 12] {
        assert_eq!(words(f.call(1, &one(id))), [0; 5]);
        assert_eq!(f.ret(), TEE_ERROR_OUT_OF_MEMORY, "{id}");
        assert!(f.lender.held.is_empty());
    }
    f.lender.fails_at = Some(256);
    assert_eq!(words(f.call(1, &one(9))), [0; 5]);
    assert_eq!(f.ret(), TEE_ERROR_OUT_OF_MEMORY);
    f.lender.fails_at = None;
    runs(f.call(1, &one(9)));
    assert_eq!(f.lender.held.len(), 2);
    // Outside of the share, and the forms of the way by SMC.
    assert_eq!(words(f.stop(1, SVC, finish())), [0; 5]);
    for p in [
        buffer(600 * 4096 - 7, 0, 8, 9),
        buffer(600 * 4096 - 8, 1, 8, 9),
        [10, page(20), 8, 0],
        [0x20a, page(20), 4096, 9],
    ] {
        assert_eq!(words(f.call(1, &invoke(session, &[p]))), [0; 5]);
        assert_ne!(f.ret(), TEE_SUCCESS);
    }
    for m in [
        message(CMD_REGISTER_SHM, &[[ATTR_PAGE_LIST, page(1), 4096, 77]]),
        message(CMD_UNREGISTER_SHM, &[[ATTR_RMEM_INPUT, 0, 0, OWN]]),
    ] {
        assert_eq!(words(f.call(1, &m)), [0; 5]);
        assert_eq!(f.ret(), TEE_ERROR_BAD_PARAMETERS);
    }
    assert!(f.lender.held.is_empty());
    // No such message page.
    f.lender.all.clear();
    assert_eq!(words(f.call(1, &one(9)))[0], TEE_ERROR_BAD_PARAMETERS);
}

#[test]
fn a_message_that_changes_between_the_two_copies() {
    let mut f = Ffa::new();
    let session = open(&mut f);
    for id in [9, 10] {
        f.lender.all.insert(id, vec![page(20 + id as usize)]);
    }
    // After the first copy Linux names another share, which was not asked for.
    f.m.linux.after_read = |memory, p| {
        if p == MESSAGE {
            memory[p][7] = 10;
        }
    };
    assert_eq!(
        words(f.call(1, &invoke(session, &[buffer(0, 0, 8, 9)]))),
        [0; 5]
    );
    assert_eq!(f.ret(), TEE_ERROR_OUT_OF_MEMORY);
    assert!(f.lender.held.is_empty());
}
