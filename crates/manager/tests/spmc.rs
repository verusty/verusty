//! Whole sequences of calls by FF-A, as Linux, TF-A and hostile callers make them, with the real shares, and the same `Spmc` by
//! SMC. The registers are written down from docs/FFA.md, not taken from the code.
#[path = "../../adapter/tests/common/mod.rs"]
mod common;
use common::*;
use verusty_adapter::config::*;
use verusty_adapter::message::*;
use verusty_adapter::smc::*;
use verusty_manager::spmc::{Spmc, Step};
use verusty_space::user::*;

const ERROR: u64 = 0x8400_0060;
const SUCCESS: u64 = 0x8400_0061;
const DIRECT: u64 = 0x8400_006f;
const REPLY: u64 = 0x8400_0070;
const MAP: u64 = 0xc400_0066;
const SHARE: u64 = 0xc400_0073;
const RECLAIM: u64 = 0x8400_0077;
const FRAGMENT: u64 = 0x8400_007b;
const LINUX: u64 = 0x8001;
const TF_A: u64 = 0xffff_8000;

const NOT_SUPPORTED: i32 = -1;
const INVALID: i32 = -2;
const NO_MEMORY: i32 = -3;
const DENIED: i32 = -6;

/// Pages of Linux: the two buffers, and more of them for the clients. `MESSAGE` is the first.
const TX: usize = 1;
const RX: usize = 2;
const DATA: usize = 20;

const SVC: Trap = Trap::Synchronous { esr: 0x15 << 26 };
const BUSY: u64 = 0xffff_000d;
const BAD: u64 = 0xffff_0006;

struct World {
    spmc: Box<Spmc>,
    linux: Fake,
    pool: Pool,
    frames: Vec<Frame>,
}

fn is_running(step: &Step) -> bool {
    matches!(step, Step::User { .. })
}

fn answer(step: Step) -> [u64; 8] {
    match step {
        Step::Return(x) => x,
        Step::User { .. } => panic!("runs"),
    }
}

fn failed(code: i32) -> [u64; 8] {
    [ERROR, 0, code as u32 as u64, 0, 0, 0, 0, 0]
}

fn done() -> [u64; 8] {
    [SUCCESS, 0, 0, 0, 0, 0, 0, 0]
}

fn reply(w: [u64; 5]) -> [u64; 8] {
    [REPLY, 0x8001_0000, 0, w[0], w[1], w[2], w[3], w[4]]
}

fn regs(words: &[u64]) -> [u64; 8] {
    let mut x = [0; 8];
    x[..words.len()].copy_from_slice(words);
    x
}

fn finish() -> Frame {
    let mut f = frame_of(0);
    f.x[8] = FINISH;
    f
}

fn halves(id: u64) -> (u64, u64) {
    (id & 0xffff_ffff, id >> 32)
}

impl World {
    fn new(ffa: bool) -> Self {
        let mut w = World {
            spmc: Box::new(Spmc::empty()),
            linux: Fake::new(),
            pool: Pool::new(),
            frames: vec![frame_of(0); ALL_CORES],
        };
        let image = (0x0e50_0000, 0x0e51_0000);
        assert!(w.spmc.start(
            ffa,
            ram(),
            LEAF_AT,
            BUILT_IN,
            TABLES_AT,
            POOL_AT,
            0x0e40_0003,
            image,
            &mut w.pool
        ));
        w
    }

    /// Linux has mapped the buffers.
    fn ready() -> Self {
        let mut w = World::new(true);
        assert_eq!(w.call(&[MAP, page(TX), page(RX), 1]), done());
        w
    }

    /// Whatever a step was, no page of Linux may be left in the window.
    fn after(&self, step: Step) -> Step {
        assert_eq!(self.spmc.endpoint().window().leaf(), &[0; PAGE_WORDS]);
        assert_eq!(self.linux.remembered, 0);
        assert!(self.linux.writes.len() <= 1);
        step
    }

    fn step(&mut self, core: usize, words: &[u64]) -> Step {
        self.linux.reads.clear();
        self.linux.writes.clear();
        let slot = core.min(ALL_CORES - 1);
        let step = self.spmc.call(
            core,
            regs(words),
            &mut self.frames[slot],
            &mut self.linux,
            &mut self.pool,
        );
        self.after(step)
    }

    /// One that needs no TA.
    fn call(&mut self, words: &[u64]) -> [u64; 8] {
        answer(self.step(1, words))
    }

    fn stop(&mut self, core: usize, trap: Trap, f: Frame) -> Step {
        self.linux.writes.clear();
        self.frames[core] = f;
        let step = self.spmc.trap(
            core,
            trap,
            &mut self.frames[core],
            &mut self.linux,
            &mut self.pool,
        );
        self.after(step)
    }

    /// The description of these ranges in the buffer, as Linux writes it.
    fn describe(&mut self, ranges: &[(u64, u32)]) -> Vec<u64> {
        let pages: u32 = ranges.iter().map(|r| r.1).sum();
        let mut w = vec![
            0x2f_0000,
            0,
            0,
            0x1_0000_0010,
            0x30,
            0,
            0x40_0002_8001,
            0,
            u64::from(pages) | (ranges.len() as u64) << 32,
            0,
        ];
        for (start, count) in ranges {
            w.extend([*start, u64::from(*count)]);
        }
        w
    }

    fn put(&mut self, words: &[u64]) {
        self.linux.memory[TX] = [0x5555_5555_5555_5555; PAGE_WORDS];
        self.linux.memory[TX][..words.len()].copy_from_slice(words);
    }

    /// Shares in one piece, and gives the handle.
    fn share(&mut self, ranges: &[(u64, u32)]) -> u64 {
        let w = self.describe(ranges);
        self.put(&w);
        let size = w.len() as u64 * 8;
        let x = self.call(&[SHARE, size, size]);
        assert_eq!((x[0], x[1], x[4..].to_vec()), (SUCCESS, 0, vec![0; 4]));
        assert_eq!(
            self.linux.reads,
            [(page(TX), 0, w.len())],
            "one copy, and no byte more"
        );
        x[2] | x[3] << 32
    }

    fn reclaim(&mut self, id: u64) -> [u64; 8] {
        let (low, high) = halves(id);
        self.call(&[RECLAIM, low, high])
    }

    /// A message for the TA, at the start of the share `id`, which is the page `MESSAGE`.
    fn send(&mut self, core: usize, id: u64, words: &[u64]) -> Step {
        self.linux.memory[MESSAGE][..words.len()].copy_from_slice(words);
        let (low, high) = halves(id);
        self.step(core, &[DIRECT, LINUX, 0, 0x8000_0000, low, high, 0])
    }

    fn resume(&mut self, core: usize, ticket: u64) -> Step {
        self.step(core, &[DIRECT, LINUX, 0, 0x8000_0001, 0, 0, 0, ticket])
    }

    fn uses(&mut self, id: u64) -> bool {
        let (low, high) = halves(id);
        match self.call(&[DIRECT, LINUX, 0, 3, low, high]) {
            x if x == reply([0; 5]) => false,
            x if x == reply([0xffff_fffc, 0, 0, 0, 0]) => true,
            x => panic!("{x:x?}"),
        }
    }

    fn ret(&self) -> u32 {
        (self.linux.memory[MESSAGE][2] >> 32) as u32
    }

    fn open(&mut self, own: u64) -> u32 {
        let mut step = self.send(0, own, &open_of(UUID, &[]));
        while is_running(&step) {
            step = self.stop(0, SVC, finish());
        }
        assert_eq!((answer(step), self.ret()), (reply([0; 5]), TEE_SUCCESS));
        self.linux.memory[MESSAGE][1] as u32
    }
}

fn invoke(session: u32, buffers: &[u64]) -> Vec<u64> {
    let params: Vec<_> = buffers.iter().map(|id| [7, 0, 64, *id]).collect();
    let mut w = message(CMD_INVOKE_COMMAND, &params);
    w[0] = CMD_INVOKE_COMMAND as u64;
    w[1] = session as u64;
    w
}

#[test]
fn what_linux_does_at_boot() {
    let mut w = World::new(true);
    // TF-A asks first, for whatever version. Then the driver of FF-A.
    let version = [DIRECT, TF_A, 0x8000_0008, 0x1_0002];
    assert_eq!(
        w.call(&version),
        [REPLY, 0x8000_ffff, 0x8000_0009, 0x1_0001, 0, 0, 0, 0]
    );
    for f in [SHARE, MAP, 0x8400_0085, DIRECT, 0x8400_0069, 0x8400_007a] {
        assert_eq!(w.call(&[0x8400_0064, f]), done(), "{f:x}");
    }
    for f in [0xc400_0084, 0x8400_0062, 0x8400_007c, 0, 0x8400_0078] {
        assert_eq!(w.call(&[0x8400_0064, f]), failed(NOT_SUPPORTED), "{f:x}");
    }
    assert_eq!(w.call(&[0x8400_0065]), failed(DENIED));
    assert_eq!(w.call(&[0x8400_0067]), failed(INVALID));
    // More than one page is refused, so Linux takes one.
    assert_eq!(w.call(&[MAP, page(TX), page(RX), 16]), failed(INVALID));
    assert_eq!(w.call(&[MAP, page(TX), page(RX), 1]), done());
    assert_eq!(w.call(&[MAP, page(3), page(4), 1]), failed(DENIED));
    let uuid = [0xe078_6148, 0xe311_f8e7, 0x0200_5ebc, 0x1bc5_d5a5];
    let info = |uuid: [u64; 4], w5| [0x8400_0068, uuid[0], uuid[1], uuid[2], uuid[3], w5];
    w.linux.memory[RX] = [7; PAGE_WORDS];
    assert_eq!(w.call(&info([0; 4], 1)), [SUCCESS, 0, 1, 0, 0, 0, 0, 0]);
    assert_eq!(w.linux.memory[RX], [7; PAGE_WORDS]);
    for uuid in [[0; 4], uuid] {
        w.linux.memory[RX] = [7; PAGE_WORDS];
        assert_eq!(w.call(&info(uuid, 0)), [SUCCESS, 0, 1, 24, 0, 0, 0, 0]);
        // Our number, 32 contexts, direct requests and 64 bits, and the UUID.
        assert_eq!(
            w.linux.memory[RX][..4],
            [
                0x0000_0101_0020_8001,
                0xe311_f8e7_e078_6148,
                0x1bc5_d5a5_0200_5ebc,
                7
            ]
        );
        assert_eq!(w.call(&[0x8400_0065]), done());
    }
    assert_eq!(w.call(&info([1, 0, 0, 0], 0)), failed(INVALID));
    assert_eq!(w.call(&info([0; 4], 2)), failed(INVALID));
    // The driver of OP-TEE.
    let ask = |w3| [DIRECT, LINUX, 0, w3];
    assert_eq!(w.call(&ask(0)), reply([1, 0, 0, 0, 0]));
    assert_eq!(w.call(&ask(1)), reply([0, 1, 0, 0, 0]));
    assert_eq!(w.call(&ask(2)), reply([0, 4, 1, 0, 0]));
    assert_eq!(w.call(&ask(4)), reply([BAD, 0, 0, 0, 0]));
    let own = w.share(&[(page(MESSAGE), 1)]);
    w.open(own);
    // A core goes off.
    assert_eq!(
        w.call(&[DIRECT, TF_A, 0x8000_0000]),
        [REPLY, 0x8000_ffff, 0x8000_0002, 0, 0, 0, 0, 0]
    );
    assert_eq!(w.call(&[0x8400_0067]), done());
    assert_eq!(w.call(&[0x8400_0067]), failed(INVALID));
}

#[test]
fn a_call_with_a_buffer_from_share_to_reclaim() {
    let mut w = World::ready();
    let own = w.share(&[(page(MESSAGE), 1)]);
    let session = w.open(own);
    assert!(!w.uses(own));
    // Scattered pages, so this one is in the table.
    let ranges: Vec<_> = (0..5).map(|i| (page(DATA + 2 * i), 1)).collect();
    let data = w.share(&ranges);
    assert!(is_running(&w.send(1, own, &invoke(session, &[data]))));
    // All that the call has stays, on every way.
    for id in [own, data] {
        assert!(w.uses(id));
        assert_eq!(w.reclaim(id), failed(DENIED));
    }
    // An interrupt. Linux resumes on another core, once.
    let x = answer(w.stop(1, Trap::Foreign, frame_of(0x5ec_2e7)));
    assert_eq!(x[..7], reply([0, 2, 0, 0, 0])[..7]);
    assert!(x[7] < 0x1_0000_0000 && x[7] != 0);
    assert_eq!(w.reclaim(data), failed(DENIED));
    assert!(is_running(&w.resume(2, x[7])));
    assert_eq!(answer(w.resume(3, x[7])), reply([BAD, 0, 0, 0, 0]));
    assert_eq!(answer(w.stop(2, SVC, finish())), reply([0; 5]));
    assert_eq!(w.ret(), TEE_SUCCESS);
    for id in [own, data] {
        assert!(!w.uses(id));
        assert_eq!(w.reclaim(id), done());
    }
    // A share in the table is gone. One range is never in it, so its handle stays good.
    assert_eq!(w.reclaim(data), failed(INVALID));
    assert_eq!(w.reclaim(own), done());
}

#[test]
fn two_calls_share_a_buffer() {
    let mut w = World::ready();
    let own = w.share(&[(page(MESSAGE), 1)]);
    let session = w.open(own);
    let data = w.share(&[(page(DATA), 1), (page(DATA + 2), 1)]);
    assert!(is_running(&w.send(1, own, &invoke(session, &[data]))));
    // The second one waits for the TA. Its message is the same page.
    let x = answer(w.send(2, own, &invoke(session, &[data])));
    assert_eq!(x[3..7], [0, 1, 0, 0]);
    // The end of the first call leaves the memory of the second.
    let first = answer(w.stop(1, SVC, finish()));
    assert_eq!((first[0], first[3]), (REPLY, 0));
    assert_eq!(w.reclaim(data), failed(DENIED));
    let mut step = w.resume(2, x[7]);
    while is_running(&step) {
        step = w.stop(2, SVC, finish());
    }
    // It may have to wake somebody first.
    let mut x = answer(step);
    while x[4] != 0 {
        x = answer(w.resume(2, x[7]));
    }
    let mut last = first;
    while last[4] != 0 {
        last = answer(w.resume(1, last[7]));
    }
    assert_eq!((x, last), (reply([0; 5]), reply([0; 5])));
    assert_eq!(w.reclaim(data), done());
}

/// Linux may share the same pages as often as it likes. Each share has its own handle, goes back alone, and only once.
#[test]
fn each_share_has_its_own_handle() {
    let mut w = World::ready();
    let two = [(page(DATA), 1), (page(DATA + 2), 1)];
    let mut ids = Vec::new();
    for _ in 0..20 {
        for ranges in [&[(page(DATA), 1)][..], &[(page(DATA), 3)], &two] {
            ids.push(w.share(ranges));
        }
    }
    let mut different = ids.clone();
    different.sort();
    different.dedup();
    assert_eq!(different.len(), ids.len());
    // What has gone back leaves its number unused.
    assert_eq!(w.reclaim(ids[0]), done());
    assert_eq!(w.reclaim(ids[2]), done());
    for ranges in [&[(page(DATA), 1)][..], &two] {
        let id = w.share(ranges);
        assert!(!ids.contains(&id));
        assert_eq!(w.reclaim(id), done());
    }
    for (n, id) in ids.into_iter().enumerate() {
        // The handle of one range says all by itself, so nobody notes that it was given back.
        if n == 0 {
            continue;
        }
        let first = if n == 2 { failed(INVALID) } else { done() };
        assert_eq!(w.reclaim(id), first, "share {n}");
        if n % 3 == 2 {
            assert_eq!(w.reclaim(id), failed(INVALID), "share {n} twice");
        }
    }
}

#[test]
fn a_share_in_fragments() {
    let mut w = World::ready();
    let own = w.share(&[(page(MESSAGE), 1)]);
    let session = w.open(own);
    let ranges: Vec<_> = (0..600).map(|i| (page(DATA + 2 * (i % 10)), 1)).collect();
    let all = w.describe(&ranges);
    let size = all.len() as u64 * 8;
    w.put(&all[..512]);
    let x = w.call(&[SHARE, size, 4096]);
    assert_eq!((x[0], x[3], x[4]), (0x8400_007a, 4096, 0));
    let id = x[1] | x[2] << 32;
    // Half a share is none: not for a call, and not to reclaim.
    assert_eq!(w.reclaim(id), failed(INVALID));
    assert_eq!(
        answer(w.send(1, id, &invoke(session, &[]))),
        reply([BAD, 0, 0, 0, 0])
    );
    let (low, high) = halves(id);
    // A wrong handle does no harm.
    assert_eq!(w.call(&[FRAGMENT, low ^ 1, high, 4096]), failed(INVALID));
    w.put(&all[512..1024]);
    let x = w.call(&[FRAGMENT, low, high, 4096]);
    assert_eq!(x, [0x8400_007a, low, high, 8192, 0, 0, 0, 0]);
    let rest = &all[1024..];
    w.put(rest);
    let x = w.call(&[FRAGMENT, low, high, rest.len() as u64 * 8]);
    assert_eq!(x, [SUCCESS, 0, low, high, 0, 0, 0, 0]);
    assert_eq!(w.call(&[FRAGMENT, low, high, 16]), failed(INVALID));
    assert!(is_running(&w.send(1, own, &invoke(session, &[id]))));
    assert_eq!(answer(w.stop(1, SVC, finish())), reply([0; 5]));
    assert_eq!(w.reclaim(id), done());
}

#[test]
fn linux_starts_anew_in_the_middle() {
    let mut w = World::ready();
    let own = w.share(&[(page(MESSAGE), 1)]);
    let session = w.open(own);
    let data = w.share(&[(page(DATA), 1), (page(DATA + 2), 1)]);
    assert!(is_running(&w.send(1, own, &invoke(session, &[data]))));
    let ranges: Vec<_> = (0..600).map(|i| (page(DATA + 2 * (i % 10)), 1)).collect();
    let all = w.describe(&ranges);
    w.put(&all[..512]);
    let x = w.call(&[SHARE, all.len() as u64 * 8, 4096]);
    assert_eq!(x[0], 0x8400_007a);
    // The version, as at boot. Buffers and the unfinished share are gone, what a call has is not.
    assert_eq!(w.call(&[DIRECT, TF_A, 0x8000_0008, 0])[3], 0x1_0001);
    assert_eq!(w.call(&[SHARE, 96, 96]), failed(INVALID));
    assert_eq!(w.call(&[MAP, page(5), page(6), 1]), done());
    assert_eq!(w.call(&[FRAGMENT, x[1], x[2], 4096]), failed(INVALID));
    assert_eq!(w.reclaim(data), failed(DENIED));
    assert_eq!(answer(w.stop(1, SVC, finish())), reply([0; 5]));
    assert_eq!(w.reclaim(data), done());
}

#[test]
fn what_is_refused_changes_nothing() {
    let mut w = World::new(true);
    let bad_pages = [
        (0, page(RX)),
        (page(TX), page(TX)),
        (page(TX) + 8, page(RX)),
        (page(TX), SECURE.start),
        (page(RAM_PAGES), page(RX)),
        (1 << 63 | page(TX), page(RX)),
    ];
    for (tx, rx) in bad_pages {
        assert_eq!(w.call(&[MAP, tx, rx, 1]), failed(INVALID), "{tx:x} {rx:x}");
    }
    // Without buffers.
    assert_eq!(w.call(&[SHARE, 96, 96]), failed(INVALID));
    assert_eq!(w.call(&[FRAGMENT, 0, 0, 16]), failed(INVALID));
    assert_eq!(w.call(&[0x8400_0068]), failed(INVALID));
    assert!(w.linux.reads.is_empty());
    assert_eq!(w.call(&[MAP, page(TX), page(RX), 1]), done());
    let one = w.describe(&[(page(DATA), 1)]);
    w.put(&one);
    for x in [
        [SHARE, 96, 96, 1, 0],
        [SHARE, 96, 96, 1 << 32, 0],
        [SHARE, 96, 96, 0, 1],
        [SHARE, 80, 96, 0, 0],
        [SHARE, 96, 88, 0, 0],
        [SHARE, 8192, 4112, 0, 0],
        [FRAGMENT, 0, 0, 0, 0],
        [FRAGMENT, 0, 0, 8, 0],
        [FRAGMENT, 0, 0, 4112, 0],
        [FRAGMENT, 0, 0, 16, 1],
        [RECLAIM, 0, 0, 0, 0],
        [RECLAIM, 0, 0, 1, 0],
    ] {
        assert_eq!(w.call(&x), failed(INVALID), "{x:x?}");
        assert!(w.linux.reads.is_empty(), "{x:x?}");
    }
    // Others, and functions that are none.
    for (x, code) in [
        ([DIRECT, 0x8002, 0, 0], INVALID),
        ([DIRECT, 0x1_8001, 0, 0], INVALID),
        ([DIRECT, 0, 0, 0], INVALID),
        ([DIRECT, LINUX, 1, 0], INVALID),
        ([DIRECT, TF_A, 1, 0], NOT_SUPPORTED),
        ([REPLY, LINUX, 0, 0], NOT_SUPPORTED),
        ([0xc400_006f, LINUX, 0, 0], NOT_SUPPORTED),
        ([0x3200_0004, 0, 0, 0], NOT_SUPPORTED),
        ([0, 0, 0, 0], NOT_SUPPORTED),
    ] {
        assert_eq!(w.call(&x), failed(code), "{x:x?}");
    }
    // A secure interrupt was handled before.
    assert_eq!(
        w.call(&[0x8400_0062, 0, 0]),
        [0x8400_007c, 0, 0, 0, 0, 0, 0, 0]
    );
    // Memory that is not Linux's, and a list that says too little.
    for ranges in [
        &[(SECURE.start, 1)][..],
        &[(page(DATA), 0)],
        &[(page(DATA), 1), (page(RAM_PAGES - 1), 2)],
    ] {
        let words = w.describe(ranges);
        w.put(&words);
        let size = words.len() as u64 * 8;
        assert_eq!(w.call(&[SHARE, size, size]), failed(INVALID));
    }
    let own = w.share(&[(page(MESSAGE), 1)]);
    let (low, high) = halves(own);
    // Not at a multiple of 8, or too close to the end.
    for at in [4, 4088, 4096] {
        let x = [DIRECT, LINUX, 0, 0x8000_0000, low, high, at];
        assert_eq!(w.call(&x), reply([BAD, 0, 0, 0, 0]));
        assert!(!w.uses(own));
    }
    assert_eq!(answer(w.resume(1, 7)), reply([BAD, 0, 0, 0, 0]));
}

#[test]
fn more_calls_than_threads() {
    let mut w = World::ready();
    let own = w.share(&[(page(MESSAGE), 1)]);
    let session = w.open(own);
    assert!(is_running(&w.send(0, own, &invoke(session, &[]))));
    // All others wait for the TA, each with a thread and with its own two buffers.
    let mut shares = vec![];
    for i in 1..THREADS {
        let id = w.share(&[(page(DATA), 1), (page(DATA + 1 + i), 1)]);
        let x = answer(w.send(1, own, &invoke(session, &[id])));
        assert_eq!(x[4], 1, "{x:x?}");
        shares.push(id);
    }
    // The next one finds no thread, and takes no share with it.
    let more = w.share(&[(page(DATA), 1), (page(DATA + 15), 1)]);
    assert_eq!(
        answer(w.send(1, own, &invoke(session, &[more]))),
        reply([BUSY, 0, 0, 0, 0])
    );
    assert!(w.linux.reads.is_empty() && w.linux.writes.is_empty());
    assert_eq!(w.reclaim(more), done());
    for id in shares {
        assert_eq!(w.reclaim(id), failed(DENIED));
    }
}

#[test]
fn the_table_is_full_and_calls_go_on() {
    let mut w = World::ready();
    let own = w.share(&[(page(MESSAGE), 1)]);
    let session = w.open(own);
    let two = |i: usize| [(page(DATA + i % 5), 1), (page(DATA + 10 + i % 7), 1)];
    let mut all = vec![];
    let refused = loop {
        let words = w.describe(&two(all.len()));
        w.put(&words);
        let x = w.call(&[SHARE, 112, 112]);
        if x[0] == ERROR {
            break x;
        }
        all.push(x[2] | x[3] << 32);
        assert!(all.len() <= MEMORIES);
    };
    assert_eq!(refused, failed(NO_MEMORY));
    // One range needs no place, and a call with a buffer from the table goes as before.
    let page_of_its_own = w.share(&[(page(DATA), 1)]);
    let sent = invoke(session, &[all[0], page_of_its_own, all[1]]);
    assert!(is_running(&w.send(1, own, &sent)));
    assert_eq!(answer(w.stop(1, SVC, finish())), reply([0; 5]));
    assert_eq!(w.ret(), TEE_SUCCESS);
    for id in &all {
        assert_eq!(w.reclaim(*id), done());
    }
    w.share(&two(0));
}

/// The way by SMC through the same `Spmc`.
#[test]
fn by_smc_as_before() {
    let mut w = World::new(false);
    let mut enter = |core: usize, x: [u64; 8], words: &[u64], stops: usize| {
        w.linux.memory[MESSAGE][..words.len()].copy_from_slice(words);
        let mut step = w
            .spmc
            .smc(core, x, &mut w.frames[core], &mut w.linux, &mut w.pool);
        let mut n = 0;
        while is_running(&step) {
            n += 1;
            step = w.stop(core, SVC, finish());
        }
        assert_eq!(n, stops);
        (answer(step), w.ret(), w.linux.memory[MESSAGE][1])
    };
    let here = at(CALL_WITH_ARG, page(MESSAGE));
    let ok = [0; 8];
    let list = message(CMD_REGISTER_SHM, &[[ATTR_PAGE_LIST, page(TX), 4096, 77]]);
    // The list is empty, so this is refused in the message, and the call as such is not.
    let (x, ret, _) = enter(1, here, &list, 0);
    assert_eq!((x, ret), (ok, TEE_ERROR_BAD_PARAMETERS));
    // A session, with the message of an RPC behind it. `trap` leads out as `smc` does.
    let here = at(CALL_WITH_RPC_ARG, page(MESSAGE));
    let (x, ret, session) = enter(2, here, &open_of(UUID, &[]), 2);
    assert_eq!((x, ret), (ok, TEE_SUCCESS));
    let (x, ret, _) = enter(0, here, &invoke(session as u32, &[]), 1);
    assert_eq!((x, ret), (ok, TEE_SUCCESS));
    let mut unknown = here;
    unknown[0] = 0xb200_ffff;
    assert_eq!(
        enter(1, unknown, &[], 0).0[0],
        RETURN_UNKNOWN_FUNCTION as u64
    );
    let mut far = here;
    far[2] = 4;
    assert_eq!(enter(1, far, &[], 0).0, regs(&[RETURN_EBADADDR as u64]));
}

/// Anything from Linux and from the TA, for a long time. The seed is fixed.
#[test]
fn anything_at_all() {
    let mut w = World::ready();
    let own = [MESSAGE, 7].map(|p| w.share(&[(page(p), 1)]));
    let mut seed = 0x1234_5678_9abc_def1u64;
    let mut random = move |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 11) % n
    };
    let mut running = [false; CORES];
    let (mut ids, mut tickets) = (vec![0u64], vec![0u64]);
    let (mut calls, mut ends, mut shared) = (0, 0, 0);
    for _ in 0..60_000 {
        let core = random(CORES as u64) as usize;
        if running[core] {
            let trap = [SVC, Trap::Foreign, Trap::Synchronous { esr: 0x24 << 26 }];
            let mut f = finish();
            f.x[8] = if random(4) == 0 { random(12) } else { FINISH };
            f.x[0] = random(8);
            let step = w.stop(core, trap[random(3) as usize], f);
            running[core] = is_running(&step);
            if let Step::Return(x) = step {
                assert_eq!(x[..3], [REPLY, 0x8001_0000, 0]);
                ends += 1;
                tickets.extend(Some(x[7]).filter(|t| *t != 0));
            }
            tickets.drain(..tickets.len().saturating_sub(6));
            continue;
        }
        let id = ids[random(ids.len() as u64) as usize];
        let (low, high) = halves(id);
        let mut x = match random(12) {
            0 => [MAP, page(TX), page(RX), 1, 0, 0, 0, 0],
            1 | 2 => {
                let ranges: Vec<_> = (0..1 + random(3))
                    .map(|_| {
                        (
                            page(random(RAM_PAGES as u64) as usize),
                            1 + random(2) as u32,
                        )
                    })
                    .collect();
                let words = w.describe(&ranges);
                w.put(&words);
                let size = words.len() as u64 * 8;
                [SHARE, size, size, 0, 0, 0, 0, 0]
            }
            3 => [RECLAIM, low, high, 0, 0, 0, 0, 0],
            4..=6 => {
                let other = ids[random(ids.len() as u64) as usize];
                let words = if random(3) == 0 {
                    open_of(UUID, &[])
                } else {
                    let session = w.linux.memory[MESSAGE][1] as u32;
                    invoke(session, &[other][..random(2) as usize])
                };
                let (low, high) = if random(4) == 0 {
                    (low, high)
                } else {
                    halves(own[random(2) as usize])
                };
                let at = random(3) as usize * 512;
                for m in [MESSAGE, 7] {
                    w.linux.memory[m][at / 8..][..words.len()].copy_from_slice(&words);
                }
                [DIRECT, LINUX, 0, 0x8000_0000, low, high, at as u64, 0]
            }
            7 | 8 => {
                let t = tickets[random(tickets.len() as u64) as usize];
                [DIRECT, LINUX, 0, 0x8000_0001, 0, 0, 0, t]
            }
            9 => [DIRECT, TF_A, 0x8000_0008, 0, 0, 0, 0, 0],
            10 => [0x8400_0068, 0, 0, 0, 0, random(2), 0, 0],
            _ => [0x8400_0060 + random(0x30), low, high, random(3), 0, 0, 0, 0],
        };
        if random(20) == 0 {
            x[random(8) as usize] ^= 1 << random(64);
        }
        let before = w.linux.memory.clone();
        let step = w.step(core, &x);
        for (p, offset, words) in w.linux.writes.clone() {
            let list = p == page(RX) && offset == 0 && words == 3;
            assert!(list || x[0] as u32 as u64 == DIRECT, "{x:x?}");
        }
        if w.linux.writes.is_empty() {
            assert!(before == w.linux.memory);
        }
        running[core] = is_running(&step);
        calls += usize::from(is_running(&step));
        if let Step::Return(y) = step {
            match y[0] {
                ERROR => assert!([1, 2, 3, 6].contains(&(y[2] as u32 as i32).wrapping_neg())),
                SUCCESS => {
                    if x[0] == SHARE {
                        shared += 1;
                        ids.push(y[2] | y[3] << 32);
                    }
                }
                REPLY if y[1] == 0x8001_0000 => tickets.extend(Some(y[7]).filter(|t| *t != 0)),
                REPLY => assert_eq!(y[1], 0x8000_ffff),
                0x8400_007a | 0x8400_007c => {}
                _ => panic!("{y:x?}"),
            }
        }
    }
    assert!(
        calls > 500 && ends > 500 && shared > 500,
        "{calls} {ends} {shared}"
    );
}
