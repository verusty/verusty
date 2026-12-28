//! Random calls, interrupts, resumes and traps through the compiled code, on four cores, with a TA that does anything.
//!
//! What has to come out is written down here once more, from TA.md and not from the code: `Model`. The hardware is
//! played by `Machine`, which walks the real tables through a TLB that forgets only what is flushed. The proofs
//! cover more, but they are about the source.
use std::collections::{BTreeSet, HashMap};
use verusty_calls::calls::*;
use verusty_calls::tas::Tas;
use verusty_core::model::{Answer, Event, Kind, Out, Reason};
use verusty_space::hardware::Hardware;
use verusty_space::spaces::*;
use verusty_space::user::*;
use vstd::prelude::Ghost;

const POOL: u64 = 0x0e60_0000;
const IMAGE: u64 = 0x0e20_0000;
const KERNEL: u64 = 0x0e10_0000 | 3;
/// Linux has the same numbers for its addresses. Only the non-secure bit tells them apart.
const LINUX: u64 = POOL;
const UUID: [u64; 2] = [0x1122_3344_5566_7788, 0x99aa_bbcc_ddee_ff00];
const USED_CORES: usize = 4;
const BUFFERS: usize = 6;
const EMPTY: [u8; 4096] = [0; 4096];
/// Pages of each buffer. More than a place can show, so that some requests are too large.
const BUFFER_PAGES: u64 = 520;

const TA_PROGRAM: Program = Program {
    image: IMAGE,
    code: 3,
    constants: 2,
    data: 2,
    zero: 3,
    stack: 4,
    entry: USER + 4096 + 64,
};
const SERVICE_PROGRAM: Program = Program {
    image: IMAGE + 16 * 4096,
    code: 1,
    constants: 1,
    data: 1,
    zero: 2,
    stack: 2,
    entry: USER + 4096,
};

// ---- Things to play with

/// Repeatable, and good enough to vary a test.
struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }

    fn any(&mut self) -> u64 {
        self.below(1 << 32) << 32 | self.below(1 << 32)
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }

    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len() as u64) as usize]
    }
}

struct List(Vec<u64>);

impl PageList for List {
    fn page(&self, i: u64) -> u64 {
        self.0[i as usize]
    }
}

fn buffer_page(obj: usize, n: u64) -> u64 {
    LINUX + (obj as u64 * BUFFER_PAGES * 3 + n * 3) * 4096
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Found {
    address: u64,
    non_secure: bool,
    write: bool,
}

struct Machine {
    pool: Vec<[u8; 4096]>,
    /// By space and page. What the hardware once found, until somebody flushes.
    tlb: HashMap<(usize, u64), Found>,
    at: u64,
    copies: usize,
    printed: Option<(usize, u64, usize)>,
}

impl Machine {
    /// Pages of 4 KB for S-EL0, from the second GB on. crates/space tests every bit; here only what matters for calls.
    fn walk(&self, spaces: &Spaces, s: usize, va: u64) -> Option<Found> {
        let tables = spaces.tables();
        let mut table = spaces.root(s) & 0xffff_ffff_f000;
        if va >> 30 != 1 {
            return None;
        }
        for shift in [30, 21] {
            let e = tables[((table - self.at) / 4096) as usize][(va >> shift & 511) as usize];
            if e & 1 == 0 {
                return None;
            }
            table = e & 0xffff_ffff_f000;
        }
        let e = tables[((table - self.at) / 4096) as usize][(va >> 12 & 511) as usize];
        (e & 1 != 0).then_some(Found {
            address: e & 0xffff_ffff_f000,
            non_secure: e & 1 << 5 != 0,
            write: e & 1 << 7 == 0,
        })
    }

    fn find(&mut self, spaces: &Spaces, s: usize, va: u64) -> Option<Found> {
        let key = (s, va >> 12);
        if !self.tlb.contains_key(&key) {
            let found = self.walk(spaces, s, va)?;
            self.tlb.insert(key, found);
        }
        self.tlb.get(&key).copied()
    }

    /// The secure page and the byte in it, if this is memory of the program itself.
    fn own(&mut self, spaces: &Spaces, s: usize, va: u64) -> Option<(usize, usize)> {
        let f = self.find(spaces, s, va)?;
        let end = POOL + SECURE_PAGES as u64 * 4096;
        (!f.non_secure && f.write && (POOL..end).contains(&f.address))
            .then(|| (((f.address - POOL) / 4096) as usize, (va % 4096) as usize))
    }

    fn may(&mut self, spaces: &Spaces, s: usize, va: u64, len: u64, write: bool) -> bool {
        let Some(end) = va.checked_add(len) else {
            return false;
        };
        // One byte of each page.
        let mut a = va;
        while a < end {
            let found = self.find(spaces, s, a);
            if !found.is_some_and(|f| !f.non_secure && (f.write || !write)) {
                return false;
            }
            a = (a | 4095).saturating_add(1);
        }
        true
    }

    fn no_way_to(&self, page: usize) {
        let at = POOL + page as u64 * 4096;
        assert!(
            self.tlb.values().all(|f| f.non_secure || f.address != at),
            "a TLB still leads to page {page}"
        );
    }
}

impl Hardware for Machine {
    fn clear(&mut self, _spaces: &Spaces, page: usize) {
        self.no_way_to(page);
        self.pool[page] = [0; 4096];
    }

    fn fill(&mut self, _spaces: &Spaces, page: usize, from: u64) {
        self.no_way_to(page);
        assert_eq!(self.pool[page], [0; 4096], "a dirty page for a new TA");
        self.pool[page] = [((from - IMAGE) / 4096 + 1) as u8; 4096];
    }

    fn flush(&mut self, _spaces: &Spaces, s: usize) {
        self.tlb.retain(|key, _| key.0 != s);
    }

    fn copy_in(&mut self, spaces: &Spaces, s: usize, from: u64, page: usize, len: usize) {
        assert!(0 < len && len <= 4096);
        assert_eq!(s, TA);
        self.copies += 1;
        for i in 0..len {
            let va = from + i as u64;
            assert!(self.may(spaces, s, va, 1, false));
            // A constant page has the number of the page in each byte, as `fill` does it.
            self.pool[page][i] = match self.own(spaces, s, va) {
                Some((p, b)) => self.pool[p][b],
                None => 0xcc,
            };
        }
    }

    fn copy_out(&mut self, spaces: &Spaces, page: usize, s: usize, to: u64, len: usize) {
        assert!(0 < len && len <= 4096);
        assert_eq!(s, TA);
        self.copies += 1;
        for i in 0..len {
            let (p, b) = self
                .own(spaces, s, to + i as u64)
                .expect("not memory of the TA");
            self.pool[p][b] = self.pool[page][i];
        }
    }

    fn print(&mut self, spaces: &Spaces, s: usize, from: u64, len: usize) {
        assert!(0 < len && len <= 256);
        assert!(self.may(spaces, s, from, len as u64, false));
        self.printed = Some((s, from, len));
    }
}

fn bits(f: &Frame) -> Vec<u64> {
    let mut all = f.x.to_vec();
    all.extend([f.sp, f.pc, f.pstate, f.thread, f.fpcr, f.fpsr, f.unused]);
    all.extend(f.v);
    all
}

fn frame_of(all: &[u64]) -> Frame {
    Frame {
        x: all[..31].try_into().unwrap(),
        sp: all[31],
        pc: all[32],
        pstate: all[33],
        thread: all[34],
        fpcr: all[35],
        fpsr: all[36],
        unused: all[37],
        v: all[38..].try_into().unwrap(),
    }
}

fn random_frame(r: &mut Random) -> Frame {
    let all: Vec<u64> = (0..102).map(|_| r.any()).collect();
    frame_of(&all)
}

/// NZCV, TCO, DIT, SSBS, BTYPE.
fn masked(f: &Frame) -> Frame {
    let flags = 0xf << 28 | 1 << 25 | 1 << 24 | 1 << 12 | 3 << 10;
    Frame {
        pstate: f.pstate & flags,
        ..*f
    }
}

/// A program that starts finds nothing but these words.
fn new_frame(p: &Program, words: &[u64]) -> Frame {
    let pages = 1 + p.code + p.constants + p.data + p.zero + 1 + p.stack;
    let mut all = vec![0; 102];
    all[..words.len()].copy_from_slice(words);
    all[31] = USER + pages as u64 * 4096;
    all[32] = p.entry;
    frame_of(&all)
}

// ---- What has to come out

#[derive(Clone, Copy, PartialEq, Debug)]
enum Entry {
    Create,
    Open,
    Invoke,
    Close,
    Destroy,
}

#[derive(Clone)]
enum Where {
    Waits,
    Inside {
        entry: Entry,
        answer: Option<Reply>,
        /// Of the TA, while the service runs.
        calling: Option<Frame>,
        stopped: Option<Frame>,
    },
    Tells {
        left: BTreeSet<usize>,
        answer: Reply,
    },
}

#[derive(Clone)]
struct Call {
    request: Request,
    at: Where,
}

#[derive(Clone, Copy)]
struct Session {
    /// None until the open has answered. Only the core knows it before.
    handle: Option<u32>,
    maker: usize,
    word: u64,
    alive: bool,
    /// Its close is in the TA. For all others it is gone already.
    closing: bool,
}

#[derive(Default)]
struct Model {
    calls: Vec<Option<Call>>,
    /// Also those of a TA that crashed.
    sessions: Vec<Session>,
    lives: bool,
    /// Who waits and was not told.
    untold: BTreeSet<usize>,
}

/// What a step has to answer.
enum Expect {
    Run(usize, Box<Frame>),
    Interrupted,
    Wait,
    /// Wake one who is left, or finish.
    Out,
}

fn params(q: &Request) -> [Param; 4] {
    match q {
        Request::Open { params, .. } | Request::Invoke { params, .. } => *params,
        Request::Close { .. } => [Param::None; 4],
    }
}

fn plain(ret: u32) -> Reply {
    Reply {
        ret,
        origin: 3,
        session: 0,
        out: [None; 4],
    }
}

fn entry_frame(q: &Request, entry: Entry, word: u64) -> Frame {
    let mut x = vec![entry as u64, word];
    if matches!(entry, Entry::Open | Entry::Invoke) {
        x.push(match q {
            Request::Invoke { command, .. } => *command as u64,
            _ => 0,
        });
        let way = |i, o| i as u64 | (o as u64) << 1;
        let (mut types, mut words) = (0, vec![]);
        for (i, p) in params(q).iter().enumerate() {
            let (kind, pair) = match *p {
                Param::None => (0, [0, 0]),
                Param::Value {
                    a,
                    b,
                    input,
                    output,
                } => (way(input, output), [a, b]),
                Param::Null { input, output } => (4 | way(input, output), [0, 0]),
                Param::Memory {
                    offset,
                    size,
                    input,
                    output,
                    ..
                } => (
                    4 | way(input, output),
                    [0x4020_0000 + i as u64 * 0x20_0000 + offset % 4096, size],
                ),
            };
            types |= kind << (4 * i);
            words.extend(pair);
        }
        x.push(types);
        x.extend(words);
    }
    new_frame(&TA_PROGRAM, &x)
}

/// All but the handle of a new session.
fn answer_of(q: &Request, x: &[u64; 31]) -> Reply {
    if matches!(q, Request::Close { .. }) {
        return plain(0);
    }
    let mut out = [None; 4];
    for (i, p) in params(q).iter().enumerate() {
        out[i] = match p {
            Param::Value { output: true, .. } => Some((x[10 + 2 * i], x[11 + 2 * i])),
            Param::Memory { output: true, .. } | Param::Null { output: true, .. } => {
                Some((x[11 + 2 * i], 0))
            }
            _ => None,
        };
    }
    Reply {
        ret: x[0] as u32,
        origin: 4,
        session: 0,
        out,
    }
}

impl Model {
    fn find(&self, handle: u32) -> Option<usize> {
        self.sessions
            .iter()
            .position(|s| s.handle == Some(handle) && !s.closing)
    }

    fn inside(&self) -> Option<usize> {
        let mut all = (0..THREADS)
            .filter(|u| matches!(&self.calls[*u], Some(c) if matches!(c.at, Where::Inside { .. })));
        let one = all.next();
        assert!(all.next().is_none(), "two threads in one TA");
        one
    }

    fn enter(&mut self, u: usize, request: Request, entry: Entry, word: u64) -> Expect {
        self.calls[u] = Some(Call {
            request,
            at: Where::Inside {
                entry,
                answer: None,
                calling: None,
                stopped: None,
            },
        });
        Expect::Run(TA, Box::new(entry_frame(&request, entry, word)))
    }

    /// Out of the TA, or never in it.
    fn done(&mut self, u: usize, request: Request, answer: Reply, was_in: bool) -> Expect {
        let left = if was_in {
            self.untold.clone()
        } else {
            BTreeSet::new()
        };
        self.calls[u] = Some(Call {
            request,
            at: Where::Tells { left, answer },
        });
        Expect::Out
    }

    fn begin(&mut self, u: usize, q: Request, can_wait: bool) -> Expect {
        let too_large = params(&q).iter().any(
            |p| matches!(p, Param::Memory { offset, size, .. } if offset % 4096 + size > 0x20_0000),
        );
        let refuse = |code| Err(plain(code));
        let busy = self.inside().is_some();
        let go = match q {
            Request::Open { uuid, .. } => {
                if uuid != UUID {
                    refuse(0xffff_0008)
                } else if too_large || !busy && self.sessions.len() == SESSIONS {
                    refuse(0xffff_000c)
                } else if self.lives {
                    Ok((Entry::Open, 0))
                } else {
                    Ok((Entry::Create, 0))
                }
            }
            Request::Invoke { session, .. } => match self.find(session) {
                None => refuse(0xffff_0006),
                Some(n) if !self.sessions[n].alive => refuse(0xffff_3024),
                Some(_) if too_large => refuse(0xffff_000c),
                Some(n) => Ok((Entry::Invoke, self.sessions[n].word)),
            },
            Request::Close { session } => match self.find(session) {
                None => refuse(0xffff_0008),
                Some(n) if !self.sessions[n].alive => {
                    self.sessions.remove(n);
                    refuse(0)
                }
                Some(n) => Ok((Entry::Close, self.sessions[n].word)),
            },
        };
        match go {
            Err(answer) => self.done(u, q, answer, false),
            Ok(_) if !can_wait => self.done(u, q, plain(0xffff_000a), false),
            Ok(_) if busy => {
                self.untold.insert(u);
                self.calls[u] = Some(Call {
                    request: q,
                    at: Where::Waits,
                });
                Expect::Wait
            }
            Ok((entry, word)) => {
                self.lives = true;
                if let (Entry::Close, Request::Close { session }) = (entry, q) {
                    let n = self.find(session).unwrap();
                    self.sessions[n].closing = true;
                }
                self.enter(u, q, entry, word)
            }
        }
    }

    /// The entry is over, with `f` as the last registers, or by a crash.
    fn end(&mut self, u: usize, crash: bool, f: &Frame) -> Expect {
        let call = self.calls[u].clone().unwrap();
        let q = call.request;
        let Where::Inside { entry, answer, .. } = call.at else {
            panic!()
        };
        if entry == Entry::Close {
            self.sessions.retain(|s| !s.closing);
        }
        if crash {
            for s in &mut self.sessions {
                s.alive = false;
            }
            self.lives = false;
            return self.done(u, q, answer.unwrap_or(plain(0xffff_3024)), true);
        }
        let ret = f.x[0] as u32;
        let said = match entry {
            Entry::Create if ret == 0 => return self.enter(u, q, Entry::Open, 0),
            Entry::Create => {
                self.lives = false;
                Reply {
                    origin: 4,
                    ..plain(ret)
                }
            }
            Entry::Destroy => {
                self.lives = false;
                answer.unwrap()
            }
            Entry::Open if ret == 0 => {
                self.sessions.push(Session {
                    handle: None,
                    maker: u,
                    word: f.x[9],
                    alive: true,
                    closing: false,
                });
                answer_of(&q, &f.x)
            }
            _ => answer_of(&q, &f.x),
        };
        let left = self.sessions.iter().any(|s| s.alive);
        if left || matches!(entry, Entry::Create | Entry::Destroy) {
            return self.done(u, q, said, true);
        }
        self.calls[u] = Some(Call {
            request: q,
            at: Where::Inside {
                entry: Entry::Destroy,
                answer: Some(said),
                calling: None,
                stopped: None,
            },
        });
        Expect::Run(TA, Box::new(entry_frame(&q, Entry::Destroy, 0)))
    }
}

// ---- All of it together

#[derive(Clone, Copy, PartialEq, Debug)]
enum Core {
    Idle,
    /// At S-EL0, for this thread.
    User(usize),
}

struct World {
    tas: Box<Tas>,
    table: Threads,
    machine: Machine,
    model: Model,
    cores: [Core; USED_CORES],
    /// Of each thread that is away: its ticket, and whether it only waits for a wake-up.
    away: Vec<Option<(u32, bool)>>,
    /// Wake-ups that Linux got and nobody has used, as its driver keeps them.
    woken: BTreeSet<usize>,
    /// The frame on the stack of each core.
    frames: [Frame; USED_CORES],
    lists: Vec<[Option<List>; 4]>,
    /// Of the registrations.
    handles: Vec<u32>,
    /// All that Linux ever got for a session.
    old_handles: BTreeSet<u32>,
    seen: HashMap<&'static str, usize>,
}

impl World {
    fn new() -> Self {
        let kinds = core::array::from_fn(|o| {
            if o < MEMORIES {
                Kind::Memory
            } else if o < INSTANCE {
                Kind::Session
            } else {
                Kind::Instance
            }
        });
        let mut table = Threads::new(kinds);
        // Some registrations, made by a call that is over.
        assert!(matches!(
            table.step(Event::Enter { core: 0 }),
            Out::Started { thread: 0 }
        ));
        let mut handles = vec![];
        for n in 0..BUFFERS {
            let made = table.step(Event::Create {
                core: 0,
                kind: Kind::Memory,
                parent: None,
            });
            let Out::Created { obj, handle } = made else {
                panic!("{made:?}")
            };
            assert_eq!(obj, n);
            assert_eq!(table.step(Event::Publish { core: 0, obj }), Out::Published);
            table.step(Event::Unpin { core: 0, obj });
            handles.push(handle);
        }
        assert_eq!(table.step(Event::Exit { core: 0 }), Out::Exited);

        let mut tas = Box::new(Tas::empty());
        let at = tas.spaces().tables().as_ptr() as u64;
        let mut machine = Machine {
            pool: vec![[0xaa; 4096]; SECURE_PAGES],
            tlb: HashMap::new(),
            at,
            copies: 0,
            printed: None,
        };
        let built_in = BuiltIn {
            uuid: UUID,
            ta: TA_PROGRAM,
            service: SERVICE_PROGRAM,
        };
        let image = (IMAGE, IMAGE + 32 * 4096);
        assert!(tas.start(built_in, at, POOL, KERNEL, image, &mut machine));
        World {
            tas,
            table,
            machine,
            model: Model {
                calls: vec![None; THREADS],
                ..Model::default()
            },
            cores: [Core::Idle; USED_CORES],
            away: vec![None; THREADS],
            woken: BTreeSet::new(),
            frames: [frame_of(&[0; 102]); USED_CORES],
            lists: (0..THREADS).map(|_| [None, None, None, None]).collect(),
            handles,
            old_handles: BTreeSet::new(),
            seen: HashMap::new(),
        }
    }

    fn saw(&mut self, what: &'static str) {
        *self.seen.entry(what).or_default() += 1;
    }

    /// Linux makes a call on this core, if a thread is free.
    fn call(&mut self, core: usize, request: Request, can_wait: bool) -> bool {
        assert_eq!(self.cores[core], Core::Idle);
        let u = match self.table.step(Event::Enter { core }) {
            Out::Started { thread } => thread,
            Out::Refused(_) => return false,
            out => panic!("{out:?}"),
        };
        let mut lists = [None, None, None, None];
        for (i, p) in params(&request).iter().enumerate() {
            if let Param::Memory { obj, .. } = p {
                // The same buffer may come twice.
                self.table.step(Event::Pin {
                    core,
                    kind: Kind::Memory,
                    handle: self.handles[*obj],
                });
                lists[i] = Some(List(
                    (0..BUFFER_PAGES).map(|n| buffer_page(*obj, n)).collect(),
                ));
            }
        }
        self.lists[u] = lists;
        let expected = self.model.begin(u, request, can_wait);
        let todo = self.tas.begin(
            &mut self.table,
            core,
            u,
            request,
            &self.lists[u],
            Ghost::assume_new(),
            can_wait,
            &mut self.frames[core],
            &mut self.machine,
        );
        self.follow(core, u, todo, expected);
        true
    }

    /// Linux resumes a thread on this core, for a good reason or not.
    fn resume(&mut self, core: usize, u: usize) {
        assert_eq!(self.cores[core], Core::Idle);
        let (ticket, _) = self.away[u].take().unwrap();
        let answer = Answer {
            a: 1,
            b: 2,
            c: 3,
            d: 4,
        };
        let out = self.table.step(Event::Resume {
            core,
            ticket,
            answer,
        });
        assert!(matches!(out, Out::Resumed { thread, .. } if thread == u));
        self.woken.remove(&u);
        let call = self.model.calls[u].clone().unwrap();
        let expected = match call.at {
            Where::Waits => {
                self.model.untold.remove(&u);
                self.model.calls[u] = None;
                self.model.begin(u, call.request, true)
            }
            Where::Inside {
                entry,
                answer,
                calling,
                stopped,
            } => {
                let space = if calling.is_some() { SERVICE } else { TA };
                let frame = stopped.expect("not stopped");
                self.model.calls[u] = Some(Call {
                    request: call.request,
                    at: Where::Inside {
                        entry,
                        answer,
                        calling,
                        stopped: None,
                    },
                });
                Expect::Run(space, Box::new(frame))
            }
            Where::Tells { .. } => Expect::Out,
        };
        // Whatever was on this core before.
        self.frames[core] = frame_of(&[0xdead; 102]);
        let todo = self.tas.go_on(
            &mut self.table,
            core,
            u,
            &self.lists[u],
            &mut self.frames[core],
            &mut self.machine,
        );
        self.follow(core, u, todo, expected);
    }

    /// S-EL0 stops on this core, with registers `f`.
    fn trap(&mut self, core: usize, trap: Trap, f: Frame) {
        let Core::User(u) = self.cores[core] else {
            panic!("not at S-EL0")
        };
        let c = masked(&f);
        let call = self.model.calls[u].clone().unwrap();
        let Where::Inside {
            entry,
            answer,
            calling,
            ..
        } = call.at
        else {
            panic!()
        };
        let here = if calling.is_some() { SERVICE } else { TA };
        let (copies, x) = (self.machine.copies, f.x);

        // What the system call must do, found out before it is done.
        let spaces = self.tas.spaces();
        let m = &mut self.machine;
        m.printed = None;
        let with = |f: &Frame, words: &[u64]| {
            let mut g = *f;
            g.x[..words.len()].copy_from_slice(words);
            g
        };
        let mut then = Where::Inside {
            entry,
            answer,
            calling,
            stopped: None,
        };
        let mut inputs = None;
        let mut outputs = None;
        let mut line = None;
        let number = x[8];
        let is_call = matches!(trap, Trap::Synchronous { esr } if esr >> 26 & 63 == 0x15);
        let expected = if trap == Trap::Foreign {
            then = Where::Inside {
                entry,
                answer,
                calling,
                stopped: Some(c),
            };
            Some(Expect::Interrupted)
        } else if !is_call || number == 1 || number == 0 && here == TA {
            None
        } else {
            let (space, frame) = match number {
                0 => {
                    let ta = calling.unwrap();
                    let len = x[4].min(ta.x[7]);
                    let p = &SERVICE_PROGRAM;
                    let from = USER + (1 + p.code + p.constants + p.data) as u64 * 4096 + 4096;
                    if len > 0 {
                        let (page, _) = m.own(spaces, SERVICE, from).unwrap();
                        outputs = Some((ta.x[6], m.pool[page][..len as usize].to_vec()));
                    }
                    then = Where::Inside {
                        entry,
                        answer,
                        calling: None,
                        stopped: None,
                    };
                    (TA, with(&ta, &[0, x[0], x[1], x[2], x[3], x[4]]))
                }
                2 => {
                    let r = if x[1] > 256 {
                        0xffff_0006
                    } else if !m.may(spaces, here, x[0], x[1], false) {
                        0xffff_0001
                    } else {
                        if x[1] > 0 {
                            line = Some((here, x[0], x[1] as usize));
                        }
                        0
                    };
                    (here, with(&c, &[r]))
                }
                3 if here == TA => {
                    if x[5] > 4096 || x[7] > 4096 {
                        (TA, with(&c, &[0xffff_0006]))
                    } else if !m.may(spaces, TA, x[4], x[5], false)
                        || !m.may(spaces, TA, x[6], x[7], true)
                    {
                        (TA, with(&c, &[0xffff_0001]))
                    } else {
                        let p = &SERVICE_PROGRAM;
                        let input = USER + (1 + p.code + p.constants + p.data) as u64 * 4096;
                        if x[5] > 0 && m.own(spaces, TA, x[4]).is_some() {
                            let bytes: Vec<u8> = (x[4]..x[4] + x[5])
                                .map(|a| m.own(spaces, TA, a).map_or(0xcc, |(p, b)| m.pool[p][b]))
                                .collect();
                            inputs = Some((input, bytes));
                        }
                        then = Where::Inside {
                            entry,
                            answer,
                            calling: Some(c),
                            stopped: None,
                        };
                        let words = [5, x[0], x[1], x[2], x[3], input, x[5], input + 4096, x[7]];
                        (SERVICE, new_frame(&SERVICE_PROGRAM, &words))
                    }
                }
                _ => (here, with(&c, &[0xffff_000a])),
            };
            Some(Expect::Run(space, Box::new(frame)))
        };

        self.frames[core] = f;
        let todo = self.tas.trap(
            &mut self.table,
            core,
            u,
            trap,
            &self.lists[u],
            &mut self.frames[core],
            &mut self.machine,
        );
        let expected = match expected {
            Some(expected) => {
                self.model.calls[u] = Some(Call {
                    request: call.request,
                    at: then,
                });
                assert_eq!(self.machine.printed, line);
                for (space, checked) in [(SERVICE, &inputs), (TA, &outputs)] {
                    if let Some((va, bytes)) = checked {
                        let spaces = self.tas.spaces();
                        for (i, byte) in bytes.iter().enumerate() {
                            let (p, b) = self
                                .machine
                                .own(spaces, space, va + i as u64)
                                .expect("not there");
                            assert_eq!(self.machine.pool[p][b], *byte, "a copy went wrong");
                        }
                        self.saw(if space == SERVICE { "input" } else { "output" });
                    }
                }
                expected
            }
            None => {
                assert_eq!(self.machine.copies, copies, "an entry ended with a copy");
                assert_eq!(self.machine.printed, None);
                let crash = !is_call || number == 1;
                self.saw(match (crash, entry) {
                    (true, Entry::Create) => "crash in create",
                    (true, Entry::Open) => "crash in open",
                    (true, Entry::Invoke) => "crash in invoke",
                    (true, Entry::Close) => "crash in close",
                    (true, Entry::Destroy) => "crash in destroy",
                    (_, Entry::Create) => "create",
                    (_, Entry::Open) => "open",
                    (_, Entry::Invoke) => "invoke",
                    (_, Entry::Close) => "close",
                    (_, Entry::Destroy) => "destroy",
                });
                self.model.end(u, crash, &c)
            }
        };
        self.follow(core, u, todo, expected);
    }

    /// Compares, and then does what the adapter and Linux would do.
    fn follow(&mut self, core: usize, u: usize, todo: Todo, expected: Expect) {
        self.cores[core] = Core::Idle;
        match (todo, expected) {
            (Todo::Run { space }, Expect::Run(wanted, frame)) => {
                assert_eq!(space, wanted);
                assert_eq!(bits(&self.frames[core]), bits(&frame));
                self.cores[core] = Core::User(u);
                self.saw("run");
            }
            (Todo::Interrupted, Expect::Interrupted) => {
                self.suspend(core, u, Reason::Interrupt, false);
                self.saw("interrupt");
            }
            (Todo::Wait, Expect::Wait) => {
                self.suspend(core, u, Reason::Rpc(0), true);
                self.saw("wait");
            }
            (todo, Expect::Out) => {
                let Some(Call {
                    at: Where::Tells { left, answer },
                    ..
                }) = &mut self.model.calls[u]
                else {
                    panic!()
                };
                match todo {
                    Todo::Wake { thread } => {
                        assert!(left.remove(&thread), "woke {thread}, who does not wait");
                        self.model.untold.remove(&thread);
                        self.woken.insert(thread);
                        self.suspend(core, u, Reason::Rpc(1), false);
                        self.saw("wake");
                    }
                    Todo::Finish(reply) => {
                        assert!(left.is_empty(), "forgot {left:?}");
                        let new = self
                            .model
                            .sessions
                            .iter_mut()
                            .find(|s| s.maker == u && s.handle.is_none());
                        if let Some(s) = new {
                            assert_ne!(reply.session, 0);
                            assert!(self.old_handles.insert(reply.session), "a handle twice");
                            s.handle = Some(reply.session);
                            answer.session = reply.session;
                        }
                        assert_eq!(reply, *answer);
                        let request = self.model.calls[u].take().unwrap().request;
                        for p in params(&request) {
                            if let Param::Memory { obj, .. } = p {
                                self.table.step(Event::Unpin { core, obj });
                            }
                        }
                        self.lists[u] = [None, None, None, None];
                        // A thread that still held anything would not get away.
                        assert_eq!(self.table.step(Event::Exit { core }), Out::Exited);
                        self.saw("finish");
                    }
                    todo => panic!("{todo:?}"),
                }
            }
            (todo, _) => panic!("{todo:?}"),
        }
        self.look();
    }

    fn suspend(&mut self, core: usize, u: usize, reason: Reason, waits: bool) {
        let Out::Suspended { ticket } = self.table.step(Event::Suspend { core, reason }) else {
            panic!()
        };
        self.away[u] = Some((ticket, waits));
    }

    /// True after each step, whatever it was.
    fn look(&mut self) {
        let spaces = self.tas.spaces();
        let inside = self.model.inside();
        let mut owned = BTreeSet::new();
        for (s, p) in [(TA, &TA_PROGRAM), (SERVICE, &SERVICE_PROGRAM)] {
            for n in 0..(p.code + p.constants + p.data + p.zero + p.stack + 4) as u64 {
                let found = self.machine.find(spaces, s, USER + n * 4096);
                assert_eq!(
                    found,
                    self.machine.walk(spaces, s, USER + n * 4096),
                    "an old entry in a TLB"
                );
                if let Some(f) = found {
                    assert!(self.model.lives && !f.non_secure);
                    if f.write {
                        assert!(owned.insert(f.address), "a page with two owners");
                    }
                }
            }
            // Memory of Linux: exactly what the call in the TA named, and nothing for the service.
            for i in 0..PLACES {
                let mut wanted = None;
                if let (Some(u), TA) = (inside, s) {
                    let call = self.model.calls[u].as_ref().unwrap();
                    if let Where::Inside {
                        entry: Entry::Open | Entry::Invoke,
                        ..
                    } = call.at
                    {
                        if let Param::Memory {
                            obj,
                            offset,
                            size: size @ 1..,
                            output,
                            ..
                        } = params(&call.request)[i]
                        {
                            wanted = Some((
                                obj,
                                offset / 4096,
                                (offset % 4096 + size).div_ceil(4096),
                                output,
                            ));
                        }
                    }
                }
                let (count, first) = wanted.map_or((0, 0), |w| (w.2, w.1));
                for n in [
                    0,
                    1,
                    count / 2,
                    count.saturating_sub(1),
                    count,
                    count + 1,
                    511,
                ] {
                    if n > 511 {
                        continue;
                    }
                    let va = USER + (i as u64 + 1) * REGION + n * 4096;
                    let expected = wanted.filter(|_| n < count).map(|w| Found {
                        address: buffer_page(w.0, first + n),
                        non_secure: true,
                        write: w.3,
                    });
                    assert_eq!(
                        self.machine.find(spaces, s, va),
                        expected,
                        "place {i}, page {n}"
                    );
                }
            }
        }
        let wanted = TA_PROGRAM.data + TA_PROGRAM.zero + TA_PROGRAM.stack + 5;
        assert_eq!(owned.len(), if self.model.lives { wanted } else { 0 });
        for (page, bytes) in self.machine.pool.iter().enumerate() {
            if !owned.contains(&(POOL + page as u64 * 4096)) {
                assert!(*bytes == EMPTY, "page {page} is not clear");
            }
        }
        // Whoever waits is woken by somebody who does not wait.
        for u in &self.model.untold {
            let helped = inside.is_some()
                || self
                    .model
                    .calls
                    .iter()
                    .flatten()
                    .any(|c| matches!(&c.at, Where::Tells { left, .. } if left.contains(u)));
            assert!(helped, "{u} waits forever");
        }
    }

    // ---- What Linux and the TA might do

    fn random_request(&mut self, r: &mut Random) -> Request {
        let params = core::array::from_fn(|_| {
            let way = r.pick(&[(true, false), (false, true), (true, true)]);
            let (input, output) = way;
            match r.below(6) {
                0 | 1 => Param::None,
                2 => Param::Value {
                    a: r.any(),
                    b: r.any(),
                    input,
                    output,
                },
                3 => Param::Null { input, output },
                _ => {
                    let room = BUFFER_PAGES * 4096;
                    let offset = if r.chance(50) {
                        r.below(3 * 4096)
                    } else {
                        r.below(room + 1)
                    };
                    let size = match r.below(8) {
                        0 => 0,
                        1 => (4096 - offset % 4096).min(room - offset),
                        2 => 0x20_0000u64.min(room - offset),
                        3 => room - offset,
                        _ => r.below(4 * 4096).min(room - offset),
                    };
                    Param::Memory {
                        obj: r.below(BUFFERS as u64) as usize,
                        offset,
                        size,
                        input,
                        output,
                    }
                }
            }
        });
        let known: Vec<u32> = self
            .model
            .sessions
            .iter()
            .filter_map(|s| s.handle)
            .collect();
        let session = if known.is_empty() || r.chance(8) {
            // Never valid, a registration, the instance, or closed long ago.
            let old: Vec<u32> = self
                .old_handles
                .iter()
                .copied()
                .filter(|h| !known.contains(h))
                .collect();
            let coming = self.model.sessions.iter().any(|s| s.handle.is_none());
            match r.below(5) {
                0 => 0,
                1 => u32::MAX,
                2 => 1 + r.below(MEMORIES as u64) as u32,
                3 if !old.is_empty() && !coming => r.pick(&old),
                _ => r.below(1 << 22) as u32 * 1024 + INSTANCE as u32 + 1,
            }
        } else {
            r.pick(&known)
        };
        match r.below(10) {
            0..=3 => Request::Open {
                uuid: if r.chance(95) {
                    UUID
                } else {
                    [UUID[0], r.any()]
                },
                params,
            },
            4..=7 => Request::Invoke {
                session,
                command: r.any() as u32,
                params,
            },
            _ => Request::Close { session },
        }
    }

    /// An address and a length as a TA might give them.
    fn random_buffer(&self, r: &mut Random) -> (u64, u64) {
        let p = &TA_PROGRAM;
        let page = |n: usize| USER + n as u64 * 4096;
        let data = 1 + p.code + p.constants;
        let stack = data + p.data + p.zero + 1;
        let start = r.pick(&[
            0,
            USER - 1,
            page(1),
            page(data),
            page(data + 1),
            page(data + 2),
            page(stack),
            page(stack + p.stack) - 4096,
            USER + REGION,
            0xffff_ffff_ffff_ff00,
            0xffff_8000_0000_0000,
        ]);
        let len = r.pick(&[0, 1, 64, 255, 256, 257, 4095, 4096, 4097, 1 << 40, u64::MAX]);
        (start.wrapping_add(r.pick(&[0, 0, 8, 100, 4000])), len)
    }

    /// The program writes to its own memory, and then stops for some reason.
    fn random_trap(&mut self, core: usize, r: &mut Random, crashes: u64) {
        let Core::User(u) = self.cores[core] else {
            return;
        };
        let service = matches!(&self.model.calls[u], Some(c) if matches!(c.at, Where::Inside { calling: Some(_), .. }));
        let s = if service { SERVICE } else { TA };
        for _ in 0..4 {
            let va = USER + r.below(24 * 4096);
            if let Some((p, b)) = self.machine.own(self.tas.spaces(), s, va) {
                self.machine.pool[p][b] = r.any() as u8;
            }
        }
        let mut f = random_frame(r);
        let svc = Trap::Synchronous {
            esr: 0x15 << 26 | r.below(1 << 25),
        };
        if r.chance(crashes) {
            return if r.chance(50) {
                f.x[8] = 1;
                self.trap(core, svc, f)
            } else {
                let class = r.pick(&[
                    0u64, 0x07, 0x11, 0x16, 0x17, 0x18, 0x20, 0x24, 0x3c, 0x35, 0x55,
                ]);
                self.trap(
                    core,
                    Trap::Synchronous {
                        esr: class << 26 | r.below(1 << 25),
                    },
                    f,
                )
            };
        }
        match r.below(10) {
            0..=2 => return self.trap(core, Trap::Foreign, f),
            3 => {
                f.x[8] = 2;
                (f.x[0], f.x[1]) = self.random_buffer(r);
            }
            4 | 5 => {
                f.x[8] = 3;
                (f.x[4], f.x[5]) = self.random_buffer(r);
                (f.x[6], f.x[7]) = self.random_buffer(r);
                if r.chance(60) {
                    // A good one.
                    let data = USER + 6 * 4096;
                    (f.x[4], f.x[5]) = (data + r.below(4096), r.below(4097));
                    (f.x[6], f.x[7]) = (data + r.below(4096), r.below(4097));
                }
            }
            6 => f.x[8] = r.pick(&[4, 5, u64::MAX, 1 << 32]),
            _ => {
                f.x[8] = 0;
                if service {
                    let any = r.any();
                    f.x[4] = r.pick(&[0, 1, 64, 4096, any]);
                } else if r.chance(75) {
                    f.x[0] = r.pick(&[0, 1 << 32]);
                }
            }
        }
        self.trap(core, svc, f)
    }
}

/// `faithful`: Linux resumes a waiting call only after its wake-up, as its driver does.
fn play(seed: u64, steps: usize, faithful: bool, crashes: u64) -> HashMap<&'static str, usize> {
    let mut r = Random(seed);
    let mut w = World::new();
    for _ in 0..steps {
        let core = r.below(USED_CORES as u64) as usize;
        match w.cores[core] {
            Core::User(_) => w.random_trap(core, &mut r, crashes),
            Core::Idle => {
                let ready = w.ready(faithful);
                if !ready.is_empty() && r.chance(60) {
                    w.resume(core, r.pick(&ready));
                } else {
                    let request = w.random_request(&mut r);
                    let can_wait = r.chance(95);
                    w.call(core, request, can_wait);
                }
            }
        }
    }
    w.settle(&mut r, crashes);
    w.seen
}

impl World {
    fn ready(&self, faithful: bool) -> Vec<usize> {
        (0..THREADS)
            .filter(|u| matches!(self.away[*u], Some((_, waits)) if !waits || !faithful || self.woken.contains(u)))
            .collect()
    }

    /// No new call. All that are open must end, with only the wake-ups that were sent. Then Linux closes what it has,
    /// and nothing is left.
    fn settle(&mut self, r: &mut Random, crashes: u64) {
        for _ in 0..20_000 {
            let busy: Vec<usize> = (0..USED_CORES)
                .filter(|c| self.cores[*c] != Core::Idle)
                .collect();
            if let Some(core) = busy.first() {
                self.random_trap(*core, r, crashes);
                continue;
            }
            if let Some(u) = self.ready(true).first() {
                self.resume(0, *u);
                continue;
            }
            let stuck: Vec<usize> = (0..THREADS).filter(|u| self.away[*u].is_some()).collect();
            assert!(stuck.is_empty(), "nobody wakes {stuck:?}");
            match self.model.sessions.first() {
                Some(s) => {
                    let session = s.handle.unwrap();
                    self.call(0, Request::Close { session }, true);
                }
                None => {
                    assert!(!self.model.lives);
                    assert!(self.machine.pool.iter().all(|p| *p == EMPTY));
                    return;
                }
            }
        }
        panic!("it does not come to an end");
    }
}

fn many(seeds: core::ops::Range<u64>, steps: usize, faithful: bool, crashes: u64) {
    let mut seen: HashMap<&str, usize> = HashMap::new();
    for seed in seeds {
        for (what, n) in play(0x9e37_79b9_7f4a_7c15 ^ seed << 7, steps, faithful, crashes) {
            *seen.entry(what).or_default() += n;
        }
    }
    // Without this a mistake in the test could leave out half of it.
    for what in [
        "run",
        "interrupt",
        "wait",
        "wake",
        "finish",
        "create",
        "open",
        "invoke",
        "close",
        "destroy",
        "input",
        "output",
    ] {
        assert!(
            seen.get(what).is_some_and(|n| *n > 20),
            "{what} was too rare: {seen:?}"
        );
    }
    if crashes > 0 {
        for what in [
            "crash in create",
            "crash in open",
            "crash in invoke",
            "crash in close",
            "crash in destroy",
        ] {
            assert!(seen.contains_key(what), "no {what}: {seen:?}");
        }
    }
}

#[test]
fn a_faithful_linux() {
    many(0..80, 400, true, 0);
}

#[test]
fn a_faithful_linux_and_a_ta_that_crashes() {
    many(100..180, 400, true, 8);
}

/// Resumes whenever it likes.
#[test]
fn a_hostile_linux() {
    many(200..280, 400, false, 8);
}

/// A session that is closed leaves its place, also after a crash. All places are used, three times.
#[test]
fn all_sessions_are_used_again() {
    let mut r = Random(77);
    let mut w = World::new();
    let svc = Trap::Synchronous { esr: 0x15 << 26 };
    let nothing = [Param::None; 4];
    let open = Request::Open {
        uuid: UUID,
        params: nothing,
    };
    for _ in 0..3 {
        for _ in 0..SESSIONS {
            w.call(0, open, true);
            while w.cores[0] != Core::Idle {
                let mut f = random_frame(&mut r);
                (f.x[0], f.x[8]) = (0, 0);
                w.trap(0, svc, f);
            }
        }
        assert_eq!(w.model.sessions.len(), SESSIONS);
        // One more is refused, as the model says.
        w.call(0, open, true);
        assert_eq!(w.model.sessions.len(), SESSIONS);
        let handles: Vec<u32> = w.model.sessions.iter().filter_map(|s| s.handle).collect();
        for session in &handles {
            // The first one crashes the TA, the others find it dead.
            let session = *session;
            w.call(
                0,
                Request::Invoke {
                    session,
                    command: 1,
                    params: nothing,
                },
                true,
            );
            if w.cores[0] != Core::Idle {
                w.trap(0, Trap::Synchronous { esr: 0 }, random_frame(&mut r));
            }
        }
        for session in handles {
            w.call(0, Request::Close { session }, true);
        }
        assert!(w.model.sessions.is_empty() && !w.model.lives);
    }
}
