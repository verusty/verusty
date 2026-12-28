//! A Linux whose memory is only an array, and the adapter that serves it.
#![allow(dead_code)]
use verusty_adapter::config::*;
use verusty_adapter::machine::{Adapter, Glue};
use verusty_adapter::message::*;
use verusty_adapter::ram::{RamMap, Range};
use verusty_adapter::smc::*;
use verusty_adapter::step::Next;
use verusty_adapter::window::{Window, ADDRESS, NON_SECURE, READ_ONLY, VALID};
use verusty_calls::calls::BuiltIn;
use verusty_space::hardware::Hardware;
use verusty_space::spaces::{Program, Spaces, SECURE_PAGES, USER};
use verusty_space::user::{Frame, Trap};

pub const SECURE: Range = Range {
    start: 0x0e00_0000,
    end: 0x0f00_0000,
};
pub const RAM_START: u64 = 0x4000_0000;
pub const RAM_PAGES: usize = 40;
/// Any page will do: the fake memory has no secure side.
pub const LEAF_AT: u64 = 0x0e10_0000;
pub const TABLES_AT: u64 = 0x0e20_0000;
pub const POOL_AT: u64 = 0x0e30_0000;
const KERNEL: u64 = 0x0e40_0003;
const IMAGE: u64 = 0x0e50_0000;
pub const OK: [u32; 4] = [RETURN_OK, 0, 0, 0];

/// As the words lie in a message.
pub const UUID: [u64; 2] = [0x5340_dede_88a6_1170, 0xb813_df4d_3c7b_a9a5];
pub const BUILT_IN: BuiltIn = BuiltIn {
    uuid: UUID,
    ta: Program {
        image: IMAGE,
        code: 3,
        constants: 1,
        data: 1,
        zero: 2,
        stack: 2,
        entry: USER + 4096,
    },
    service: Program {
        image: IMAGE + 8 * 4096,
        code: 1,
        constants: 1,
        data: 1,
        zero: 2,
        stack: 1,
        entry: USER + 4096,
    },
};

/// A core with the wrong number has to get an answer as well.
pub const ALL_CORES: usize = CORES + 2;

pub type Page = [u64; PAGE_WORDS];

/// Normal memory, and Linux on another core.
pub struct Fake {
    pub memory: Vec<Page>,
    /// The entry that the hardware uses: the one that the last `sync` saw.
    pub remembered: u64,
    /// Page, offset and number of words.
    pub reads: Vec<(u64, usize, usize)>,
    pub writes: Vec<(u64, usize, usize)>,
    /// Runs after each read, with the number of the page, as if Linux wrote just then.
    pub after_read: fn(&mut Vec<Page>, usize),
}

impl Fake {
    pub fn new() -> Self {
        Fake {
            memory: vec![[0; PAGE_WORDS]; RAM_PAGES],
            remembered: 0,
            reads: vec![],
            writes: vec![],
            after_read: |_, _| {},
        }
    }

    fn entry(&mut self, window: &Window) -> u64 {
        let e = self.remembered;
        assert_eq!(e, window.leaf()[0]);
        assert!(e & VALID != 0 && e & NON_SECURE != 0);
        e
    }

    pub fn page(&mut self, address: u64) -> &mut Page {
        &mut self.memory[((address - RAM_START) / PAGE) as usize]
    }
}

impl Glue for Fake {
    fn sync(&mut self, window: &Window) {
        let e = window.leaf()[0];
        // Between two pages the hardware has to see that there is none.
        assert!(e & VALID == 0 || self.remembered & VALID == 0);
        self.remembered = e;
    }

    fn read(&mut self, window: &Window, offset: usize, words: usize, into: &mut Page) {
        let page = self.entry(window) & ADDRESS;
        self.reads.push((page, offset, words));
        into[..words].copy_from_slice(&self.page(page)[offset / 8..][..words]);
        (self.after_read)(&mut self.memory, ((page - RAM_START) / PAGE) as usize);
    }

    fn write(&mut self, window: &Window, offset: usize, words: usize, from: &Page) {
        let e = self.entry(window);
        assert_eq!(e & READ_ONLY, 0);
        self.writes.push((e & ADDRESS, offset, words));
        self.page(e & ADDRESS)[offset / 8..][..words].copy_from_slice(&from[..words]);
    }
}

/// The tests of `crates/calls` play the hardware in full. Here only that no page is handed on with content.
pub struct Pool {
    dirty: Vec<bool>,
}

impl Hardware for Pool {
    fn clear(&mut self, _: &Spaces, page: usize) {
        self.dirty[page] = false;
    }
    fn fill(&mut self, _: &Spaces, page: usize, _: u64) {
        assert!(!self.dirty[page]);
        self.dirty[page] = true;
    }
    fn flush(&mut self, _: &Spaces, _: usize) {}
    fn copy_in(&mut self, _: &Spaces, _: usize, _: u64, page: usize, len: usize) {
        assert!(len <= 4096);
        self.dirty[page] = true;
    }
    fn copy_out(&mut self, _: &Spaces, _: usize, _: usize, _: u64, len: usize) {
        assert!(len <= 4096);
    }
    fn print(&mut self, _: &Spaces, _: usize, _: u64, len: usize) {
        assert!(len <= 256);
    }
}

pub struct Machine {
    pub adapter: Box<Adapter>,
    pub linux: Fake,
    pub pool: Pool,
    /// What each core would load or has just saved.
    pub frames: Vec<Frame>,
}

pub fn page(i: usize) -> u64 {
    RAM_START + i as u64 * PAGE
}

/// Where the tests put their message.
pub const MESSAGE: usize = 0;

pub fn frame_of(word: u64) -> Frame {
    Frame {
        x: [word; 31],
        sp: word,
        pc: word,
        pstate: 0,
        thread: word,
        fpcr: word,
        fpsr: word,
        unused: word,
        v: [word; 64],
    }
}

pub fn ram() -> RamMap {
    let mut map = RamMap::new(SECURE);
    assert!(map.add(RAM_START, RAM_PAGES as u64 * PAGE));
    map
}

pub fn start(adapter: &mut Adapter, leaf_at: u64, pool: &mut Pool) -> bool {
    start_for(false, adapter, leaf_at, pool)
}

/// By FF-A or by SMC.
pub fn start_for(ffa: bool, adapter: &mut Adapter, leaf_at: u64, pool: &mut Pool) -> bool {
    let image = (IMAGE, IMAGE + 16 * 4096);
    adapter.start_all(
        ffa,
        ram(),
        leaf_at,
        BUILT_IN,
        TABLES_AT,
        POOL_AT,
        KERNEL,
        image,
        pool,
    )
}

impl Pool {
    pub fn new() -> Self {
        Pool {
            dirty: vec![false; SECURE_PAGES],
        }
    }
}

impl Machine {
    /// Started nowhere: `start` was not called.
    pub fn off() -> Self {
        Machine {
            adapter: Box::new(Adapter::empty()),
            linux: Fake::new(),
            pool: Pool::new(),
            frames: vec![frame_of(0); ALL_CORES],
        }
    }

    pub fn new() -> Self {
        let mut m = Self::off();
        assert!(start(&mut m.adapter, LEAF_AT, &mut m.pool));
        m
    }

    /// Whatever a step was, no page may be left in the window.
    fn after(&mut self, next: &Next) {
        assert_eq!(self.adapter.window().leaf(), &[0; PAGE_WORDS]);
        assert_eq!(self.linux.remembered, 0);
        assert!(self.linux.writes.len() <= 1);
        if let Next::Return(r) = next {
            assert_eq!(r[1..3], [0; 2]);
        }
    }

    /// An SMC on core `core`. Before it, the frame holds garbage.
    pub fn enter(&mut self, core: usize, x: [u64; 8]) -> Next {
        self.linux.reads.clear();
        self.linux.writes.clear();
        let slot = core.min(ALL_CORES - 1);
        self.frames[slot] = frame_of(0xbad_bad_bad);
        let next = self.adapter.enter(
            core,
            x,
            &mut self.frames[slot],
            &mut self.linux,
            &mut self.pool,
        );
        self.after(&next);
        next
    }

    /// S-EL0 stops on core `core` with these registers.
    pub fn trap(&mut self, core: usize, trap: Trap, f: Frame) -> Next {
        self.linux.reads.clear();
        self.linux.writes.clear();
        self.frames[core] = f;
        let next = self.adapter.trap(
            core,
            trap,
            &mut self.frames[core],
            &mut self.linux,
            &mut self.pool,
        );
        assert!(self.linux.reads.is_empty());
        self.after(&next);
        next
    }

    /// A call that needs no TA.
    pub fn smc(&mut self, x: [u64; 8]) -> [u32; 4] {
        match self.enter(1, x) {
            Next::Return(r) => r,
            Next::User { .. } => panic!("the TA runs for {x:x?}"),
        }
    }

    pub fn call_at(&mut self, function: u32, address: u64) -> [u32; 4] {
        self.smc(at(function, address))
    }

    /// Sends a message, and returns `ret`.
    pub fn send(&mut self, message: &[u64]) -> u32 {
        self.send_with(CALL_WITH_ARG, message)
    }

    pub fn send_with(&mut self, function: u32, message: &[u64]) -> u32 {
        self.linux.memory[MESSAGE] = [0x5555_5555_5555_5555; PAGE_WORDS];
        self.linux.memory[MESSAGE][..message.len()].copy_from_slice(message);
        assert_eq!(self.call_at(function, page(MESSAGE)), OK);
        let words = self.linux.memory[MESSAGE];
        assert_eq!(self.linux.writes.len(), 1);
        assert_eq!(self.linux.writes[0].0, page(MESSAGE));
        assert_eq!(words[0], message[0]);
        assert_eq!(words[1] >> 32, message[1] >> 32);
        assert_eq!(words[2] as u32, message[2] as u32);
        assert_eq!(words[3], message[3] >> 32 << 32 | TEE_ORIGIN_TEE as u64);
        assert_eq!(words[4..message.len()], message[4..]);
        assert!(words[message.len()..]
            .iter()
            .all(|w| *w == 0x5555_5555_5555_5555));
        (words[2] >> 32) as u32
    }

    /// `list` is the address of the list and the offset.
    pub fn register(&mut self, cookie: u64, list: u64, size: u64) -> u32 {
        self.send(&message(
            CMD_REGISTER_SHM,
            &[[ATTR_PAGE_LIST, list, size, cookie]],
        ))
    }

    pub fn unregister(&mut self, cookie: u64) -> u32 {
        self.send(&message(
            CMD_UNREGISTER_SHM,
            &[[ATTR_RMEM_INPUT, 0, 0, cookie]],
        ))
    }

    /// A list of `total` pages over the pages `nodes`, as the driver of Linux makes it. The pages repeat.
    pub fn lay_list(&mut self, nodes: &[usize], total: usize) {
        for (n, node) in nodes.iter().enumerate() {
            for (i, word) in self.linux.memory[*node].iter_mut().enumerate() {
                // What lies after the last entry must not matter.
                let at = n * (PAGE_WORDS - 1) + i;
                *word = if at < total { page(20 + at % 20) } else { 3 };
            }
            self.linux.memory[*node][PAGE_WORDS - 1] =
                nodes.get(n + 1).map_or(5, |next| page(*next));
        }
    }
}

pub fn at(function: u32, address: u64) -> [u64; 8] {
    let (high, low) = (address >> 32, address & 0xffff_ffff);
    [function as u64, high, low, 0, 0, 0, 0, 0]
}

pub fn message(cmd: u32, params: &[[u64; 4]]) -> Vec<u64> {
    let mut m = vec![
        cmd as u64 | 0x77 << 32,
        0x1234 | 0x99 << 32,
        0x66,
        (params.len() as u64) << 32,
    ];
    m.extend(params.iter().flatten());
    m
}

/// An open of the TA with this UUID.
pub fn open_of(uuid: [u64; 2], params: &[[u64; 4]]) -> Vec<u64> {
    let mut all = vec![[ATTR_SESSION, uuid[0], uuid[1], 0], [ATTR_SESSION, 0, 0, 0]];
    all.extend(params);
    message(CMD_OPEN_SESSION, &all)
}

/// Repeatable, and good enough to vary a test.
pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: usize) -> usize {
        ((self.next() >> 11) % n as u64) as usize
    }
}
