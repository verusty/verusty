//! Walks the real tables on the host, the way the hardware would: with numbers written down here once more, by address,
//! and through a TLB that forgets only what is flushed. The proofs cover more, but they are about the source and
//! about our model of the walk. These run what the compiler made of it, and compare the bits with `aarch64-paging`.
use aarch64_paging::descriptor::El1Attributes;
use std::collections::HashMap;
use verusty_space::hardware::Hardware;
use verusty_space::spaces::*;
use verusty_space::tables as bits;
use verusty_space::user::{Frame, USER_BITS};
use vstd::prelude::Ghost;

type Bytes = [u8; 4096];
/// Addresses that the tables only name. Nothing of the host lies there.
const POOL: u64 = 0x0e60_0000;
const IMAGE: u64 = 0x0e20_0000;
const IMAGE_PAGES: u64 = 256;
const KERNEL: u64 = 0x0e10_0000 | 3;
/// Linux has the same numbers for its addresses. Only the non-secure bit tells them apart.
const LINUX: u64 = 0x0e60_0000;
const LINUX_PAGES: usize = 1024;

/// What a walk finds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Found {
    Fault,
    Kernel,
    Page {
        address: u64,
        non_secure: bool,
        write: bool,
        execute: bool,
    },
}

struct Machine {
    pool: Vec<Bytes>,
    linux: Vec<Bytes>,
    /// By ASID and page. What the hardware once found, until somebody flushes.
    tlb: HashMap<(u64, u64), Found>,
    flushes: usize,
    at: u64,
    printed: Vec<u8>,
}

/// Constant pages of the image: each byte of page n is n + 1.
fn image_byte(address: u64) -> u8 {
    assert!((IMAGE..IMAGE + IMAGE_PAGES * 4096).contains(&address));
    ((address - IMAGE) / 4096 + 1) as u8
}

/// The walk for a pointer of 39 bits and pages of 4 KB, from the value of TTBR0_EL1.
fn walk(spaces: &Spaces, at: u64, ttbr: u64, va: u64) -> Found {
    let tables = spaces.tables();
    let fetch = |table: u64, index: u64| {
        assert!(table % 4096 == 0 && table >= at);
        tables[((table - at) / 4096) as usize][index as usize]
    };
    if va >> 39 != 0 {
        return Found::Fault;
    }
    let mut table = ttbr & 0xffff_ffff_ffff;
    for level in 1..3 {
        let e = fetch(table, va >> (39 - 9 * level) & 511);
        if e & 1 == 0 {
            return Found::Fault;
        }
        assert_eq!(e & 2, 2, "a block");
        // No limits for what lies below, and nothing that we do not know.
        assert_eq!(e & !0xffff_ffff_f003, 0);
        if level == 1 && va >> 30 == 0 {
            assert_eq!(e, KERNEL);
            return Found::Kernel;
        }
        table = e & 0xffff_ffff_f000;
    }
    let e = fetch(table, va >> 12 & 511);
    if e & 1 == 0 {
        assert_eq!(e, 0);
        return Found::Fault;
    }
    // Valid, a page, attribute 1, for EL0, inner shareable, accessed, not global, never executable at EL1.
    let always = 1 | 2 | 1 << 2 | 1 << 6 | 3 << 8 | 1 << 10 | 1 << 11 | 1 << 53;
    let (non_secure, read_only, no_execute) = (1u64 << 5, 1u64 << 7, 1u64 << 54);
    assert_eq!(
        e & !(0xffff_ffff_f000 | non_secure | read_only | no_execute),
        always
    );
    Found::Page {
        address: e & 0xffff_ffff_f000,
        non_secure: e & non_secure != 0,
        write: e & read_only == 0,
        execute: e & no_execute == 0,
    }
}

impl Machine {
    fn new(spaces: &Spaces) -> Self {
        Machine {
            // Whatever was there before.
            pool: vec![[0xaa; 4096]; SECURE_PAGES],
            linux: vec![[0x55; 4096]; LINUX_PAGES],
            tlb: HashMap::new(),
            flushes: 0,
            at: spaces.tables().as_ptr() as u64,
            printed: vec![],
        }
    }

    /// As the hardware does it: what the TLB knows, it does not look up again.
    fn find(&mut self, spaces: &Spaces, s: usize, va: u64) -> Found {
        let ttbr = spaces.root(s);
        let key = (ttbr >> 48, va >> 12);
        if let Some(found) = self.tlb.get(&key) {
            return *found;
        }
        let found = walk(spaces, self.at, ttbr, va);
        if found != Found::Fault {
            self.tlb.insert(key, found);
        }
        found
    }

    fn load(&mut self, spaces: &Spaces, s: usize, va: u64) -> Option<u8> {
        match self.find(spaces, s, va) {
            Found::Page {
                address,
                non_secure,
                ..
            } => {
                let byte = (va % 4096) as usize;
                Some(if non_secure {
                    self.linux[((address - LINUX) / 4096) as usize][byte]
                } else if (POOL..POOL + (SECURE_PAGES as u64) * 4096).contains(&address) {
                    self.pool[((address - POOL) / 4096) as usize][byte]
                } else {
                    image_byte(address)
                })
            }
            _ => None,
        }
    }

    fn store(&mut self, spaces: &Spaces, s: usize, va: u64, value: u8) -> bool {
        match self.find(spaces, s, va) {
            Found::Page {
                address,
                non_secure,
                write: true,
                ..
            } => {
                let byte = (va % 4096) as usize;
                if non_secure {
                    self.linux[((address - LINUX) / 4096) as usize][byte] = value;
                } else {
                    self.pool[((address - POOL) / 4096) as usize][byte] = value;
                }
                true
            }
            _ => false,
        }
    }
}

impl Hardware for Machine {
    fn clear(&mut self, spaces: &Spaces, page: usize) {
        assert_eq!(spaces.pool(), POOL);
        self.nobody_writes(page);
        self.pool[page] = [0; 4096];
    }

    fn fill(&mut self, spaces: &Spaces, page: usize, from: u64) {
        assert_eq!(spaces.pool(), POOL);
        assert_eq!(from % 4096, 0);
        self.nobody_writes(page);
        self.pool[page] = [image_byte(from); 4096];
    }

    fn flush(&mut self, _spaces: &Spaces, s: usize) {
        self.flushes += 1;
        self.tlb.retain(|key, _| key.0 != s as u64 + 1);
    }

    fn copy_in(&mut self, spaces: &Spaces, s: usize, from: u64, page: usize, len: usize) {
        for i in 0..len {
            self.pool[page][i] = self.load(spaces, s, from + i as u64).expect("a fault");
        }
    }

    fn copy_out(&mut self, spaces: &Spaces, page: usize, s: usize, to: u64, len: usize) {
        for i in 0..len {
            let byte = self.pool[page][i];
            assert!(self.store(spaces, s, to + i as u64, byte), "a fault");
        }
    }

    fn print(&mut self, spaces: &Spaces, s: usize, from: u64, len: usize) {
        for i in 0..len {
            let byte = self.load(spaces, s, from + i as u64).expect("a fault");
            self.printed.push(byte);
        }
    }
}

impl Machine {
    /// Not even through an old entry of a TLB.
    fn nobody_writes(&self, page: usize) {
        let at = POOL + page as u64 * 4096;
        for found in self.tlb.values() {
            if let Found::Page {
                address,
                non_secure: false,
                ..
            } = found
            {
                assert_ne!(*address, at, "a TLB still leads to page {page}");
            }
        }
    }
}

struct List(Vec<u64>);

impl PageList for List {
    fn page(&self, i: u64) -> u64 {
        self.0[i as usize]
    }
}

/// Repeatable, and good enough to vary a test.
struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
}

fn program(
    image: u64,
    code: usize,
    constants: usize,
    data: usize,
    zero: usize,
    stack: usize,
) -> Program {
    Program {
        image: IMAGE + image * 4096,
        code,
        constants,
        data,
        zero,
        stack,
        entry: USER + 4096,
    }
}

fn started() -> (Box<Spaces>, Machine) {
    let mut spaces = Box::new(Spaces::empty());
    let mut machine = Machine::new(&spaces);
    let image = (IMAGE, IMAGE + IMAGE_PAGES * 4096);
    let at = machine.at;
    assert!(spaces.start(at, POOL, KERNEL, image, &mut machine));
    assert!(machine.pool.iter().all(|page| *page == [0; 4096]));
    (spaces, machine)
}

/// All that has to be found in a space, page by page. Written down from TA.md, not from the code.
#[derive(Clone, Default)]
struct Expected {
    program: Option<Program>,
    /// Pages in the pool, once they are known.
    own: Vec<u64>,
    shared: [Option<(Vec<u64>, bool)>; PLACES],
}

impl Expected {
    fn page(&self, n: u64) -> Found {
        let Some(p) = &self.program else {
            return Found::Fault;
        };
        if n >= 512 {
            let (place, n) = ((n / 512 - 1) as usize, (n % 512) as usize);
            return match self.shared.get(place) {
                Some(Some((pages, write))) if n < pages.len() => Found::Page {
                    address: pages[n],
                    non_secure: true,
                    write: *write,
                    execute: false,
                },
                _ => Found::Fault,
            };
        }
        let mut layout = vec![Found::Fault];
        for i in 0..p.code + p.constants {
            layout.push(Found::Page {
                address: p.image + i as u64 * 4096,
                non_secure: false,
                write: false,
                execute: i < p.code,
            });
        }
        for (i, address) in self.own.iter().enumerate() {
            if i == p.data + p.zero {
                layout.push(Found::Fault);
            }
            layout.push(Found::Page {
                address: *address,
                non_secure: false,
                write: true,
                execute: false,
            });
        }
        *layout.get(n as usize).unwrap_or(&Found::Fault)
    }
}

/// Looks at every page of all that a space can have, and at some addresses beyond.
fn compare(spaces: &Spaces, machine: &mut Machine, s: usize, expected: &Expected) {
    for n in 0..512 * (PLACES as u64 + 2) {
        let va = USER + n * 4096;
        assert_eq!(
            machine.find(spaces, s, va),
            expected.page(n),
            "space {s}, page {n}"
        );
        assert_eq!(
            walk(spaces, machine.at, spaces.root(s), va + 4095),
            expected.page(n)
        );
    }
    for va in [0, 4096, USER - 1] {
        assert_eq!(machine.find(spaces, s, va), Found::Kernel);
    }
    for va in [
        2 * USER,
        1 << 38,
        (1 << 39) - 1,
        1 << 39,
        1 << 40 | USER,
        u64::MAX,
    ] {
        assert_eq!(machine.find(spaces, s, va), Found::Fault);
    }
}

fn own_pages(spaces: &Spaces, s: usize, p: &Program) -> Vec<u64> {
    (0..p.data + p.zero + p.stack)
        .map(|n| POOL + spaces.own_page(s, n) as u64 * 4096)
        .collect()
}

#[test]
fn bits_are_those_of_aarch64_paging() {
    type A = El1Attributes;
    for (ours, theirs) in [
        (bits::VALID, A::VALID),
        (bits::PAGE_OR_TABLE, A::TABLE_OR_PAGE),
        (bits::ATTRIBUTE, A::ATTRIBUTE_INDEX_MASK),
        (bits::CACHED, A::ATTRIBUTE_INDEX_1),
        (bits::NON_SECURE, A::NS),
        (bits::EL0, A::USER),
        (bits::READ_ONLY, A::READ_ONLY),
        (bits::INNER_SHAREABLE, A::INNER_SHAREABLE),
        (bits::ACCESSED, A::ACCESSED),
        (bits::NOT_GLOBAL, A::NON_GLOBAL),
        (bits::NO_EXECUTE_EL1, A::PXN),
        (bits::NO_EXECUTE_EL0, A::UXN),
    ] {
        assert_eq!(ours, theirs.bits() as u64, "{theirs:?}");
    }
    // What we never set, and so call `Other`.
    let never = A::GP
        | A::DBM
        | A::CONTIGUOUS_OR_PROTECTED
        | A::NT
        | A::NS_TABLE
        | A::PXN_TABLE
        | A::XN_TABLE;
    let never = never | A::AP_TABLE_NO_EL0 | A::AP_TABLE_NO_WRITE;
    let known = never | A::SWFLAG_0 | A::SWFLAG_1 | A::SWFLAG_2 | A::SWFLAG_3;
    assert_eq!(bits::LEAF_BITS & known.bits() as u64, 0);
    let bit_16 = A::NT.bits() as u64;
    assert_eq!(bits::ADDRESS & !bit_16 & known.bits() as u64, 0);
    // All other bits have a name, but 59 to 63 have one only in entries that lead to tables. Without FEAT_LPA2 bits 48
    // and 49 are 0.
    assert_eq!(
        3 << 48 | bits::ADDRESS | bits::LEAF_BITS | known.bits() as u64,
        u64::MAX
    );
}

#[test]
fn frame_lies_as_the_assembly_reads_it() {
    use std::mem::{align_of, offset_of, size_of};
    assert_eq!((size_of::<Frame>(), align_of::<Frame>()), (816, 16));
    let offsets = [
        offset_of!(Frame, x),
        offset_of!(Frame, sp),
        offset_of!(Frame, pc),
        offset_of!(Frame, pstate),
        offset_of!(Frame, thread),
        offset_of!(Frame, fpcr),
        offset_of!(Frame, fpsr),
        offset_of!(Frame, v),
    ];
    assert_eq!(offsets, [0, 248, 256, 264, 272, 280, 288, 304]);
    // N, Z, C, V, TCO, DIT, SSBS and the two bits of BTYPE.
    let bits = [31, 30, 29, 28, 25, 24, 12, 11, 10];
    assert_eq!(bits.iter().map(|bit| 1 << bit).sum::<u64>(), USER_BITS);
}

#[test]
fn start_refuses_bad_addresses() {
    let image = (IMAGE, IMAGE + IMAGE_PAGES * 4096);
    let mut spaces = Box::new(Spaces::empty());
    let mut machine = Machine::new(&spaces);
    let at = machine.at;
    let end = 1 << 48;
    for (tables, pool, kernel, image) in [
        (at + 8, POOL, KERNEL, image),
        (end - 4096, POOL, KERNEL, image),
        (at, POOL + 1, KERNEL, image),
        (at, 0, KERNEL, image),
        (at, end - 4096, KERNEL, image),
        (u64::MAX - 4095, POOL, KERNEL, image),
        (at, u64::MAX - 4095, KERNEL, image),
        // No table: invalid, a block, or with limits for all below.
        (at, POOL, 0, image),
        (at, POOL, KERNEL & !2, image),
        (at, POOL, KERNEL | 1 << 63, image),
        (at, POOL, KERNEL, (image.1, image.0)),
        (at, POOL, KERNEL, (IMAGE, end + 1)),
        // Two in the same place.
        (at, at, KERNEL, image),
        (at, at + 13 * 4096, KERNEL, image),
        (at, IMAGE, KERNEL, image),
        (at, POOL, KERNEL, (at, at + 4096)),
    ] {
        assert!(!spaces.start(tables, pool, kernel, image, &mut machine));
        assert!(spaces.tables().iter().flatten().all(|e| *e == 0));
    }
    assert_eq!(machine.pool[0][0], 0xaa);
    assert!(spaces.start(at, POOL, KERNEL, image, &mut machine));
}

#[test]
fn tables_lie_where_the_hardware_looks() {
    let (spaces, machine) = started();
    assert_eq!(machine.at % 4096, 0);
    assert_eq!(machine.at, &raw const *spaces as u64);
    assert_eq!(std::mem::size_of_val(spaces.tables()), TABLES * 4096);
    // ASID 0 is the kernel, and each space has a root of its own.
    assert_eq!(spaces.root(TA), machine.at | 1 << 48);
    assert_eq!(spaces.root(SERVICE), (machine.at + 7 * 4096) | 2 << 48);
}

#[test]
fn layout_is_that_of_the_program() {
    let (mut spaces, mut machine) = started();
    let ta = program(3, 5, 2, 3, 4, 2);
    let service = program(40, 1, 0, 0, 2, 1);
    compare(&spaces, &mut machine, TA, &Expected::default());
    assert!(spaces.build(TA, &ta, &mut machine));
    // The other one stays empty.
    compare(&spaces, &mut machine, SERVICE, &Expected::default());
    assert!(spaces.build(SERVICE, &service, &mut machine));
    let own = own_pages(&spaces, TA, &ta);
    // The first free pages, in order.
    assert_eq!(own, (0..9).map(|n| POOL + n * 4096).collect::<Vec<_>>());
    let expected = Expected {
        program: Some(ta),
        own,
        ..Default::default()
    };
    compare(&spaces, &mut machine, TA, &expected);
    let own = own_pages(&spaces, SERVICE, &service);
    assert_eq!(own, (9..12).map(|n| POOL + n * 4096).collect::<Vec<_>>());
    let expected = Expected {
        program: Some(service),
        own,
        ..Default::default()
    };
    compare(&spaces, &mut machine, SERVICE, &expected);
    // The content: a guard, code, constants, data as in the image, zeroes, a guard, the stack.
    let mut content = vec![None];
    content.extend((4..14).map(Some));
    content.extend([Some(0); 4]);
    content.push(None);
    content.extend([Some(0); 2]);
    content.push(None);
    for (n, byte) in content.into_iter().enumerate() {
        let va = USER + n as u64 * 4096 + 77;
        assert_eq!(machine.load(&spaces, TA, va), byte, "page {n}");
    }
}

#[test]
fn largest_program_fits_and_one_page_more_does_not_get_memory() {
    let (mut spaces, mut machine) = started();
    let all = program(0, 1, 0, 0, 500, 9);
    assert!(spaces.build(TA, &all, &mut machine));
    let expected = Expected {
        program: Some(all),
        own: own_pages(&spaces, TA, &all),
        ..Default::default()
    };
    compare(&spaces, &mut machine, TA, &expected);
    // 509 of 512 pages are gone.
    let before = *spaces.tables();
    assert!(!spaces.build(SERVICE, &program(0, 1, 0, 0, 2, 2), &mut machine));
    assert!(*spaces.tables() == before);
    assert!(spaces.build(SERVICE, &program(0, 1, 0, 0, 2, 1), &mut machine));
    spaces.end(TA, &mut machine);
    assert!(spaces.build(TA, &all, &mut machine));
}

#[test]
fn shares_the_pages_that_the_bytes_touch() {
    let (mut spaces, mut machine) = started();
    let ta = program(0, 1, 0, 0, 1, 1);
    assert!(spaces.build(TA, &ta, &mut machine));
    // From high to low, so that nobody confuses the number of a page with its address.
    let list = List((0..600).map(|n| LINUX + (900 - n) * 4096).collect());
    let mb_2 = 512 * 4096;
    for (offset, size, first, count) in [
        (0, 1, 0, 1),
        (0, 4096, 0, 1),
        (0, 4097, 0, 2),
        (4095, 1, 0, 1),
        (4095, 2, 0, 2),
        (4096, 4096, 1, 1),
        (3 * 4096 + 100, 8192, 3, 3),
        (0, mb_2, 0, 512),
        (88 * 4096, mb_2, 88, 512),
        (5 * 4096 + 1, mb_2 - 1, 5, 512),
        (600 * 4096 - 1, 1, 599, 1),
    ] {
        for (place, write) in [(0, true), (3, false)] {
            let va = spaces.share(TA, place, &list, Ghost::assume_new(), offset, size, write);
            assert_eq!(va, USER + (place as u64 + 1) * REGION + offset % 4096);
            let mut expected = Expected {
                program: Some(ta),
                own: own_pages(&spaces, TA, &ta),
                ..Default::default()
            };
            expected.shared[place] = Some((list.0[first..first + count].to_vec(), write));
            compare(&spaces, &mut machine, TA, &expected);
            assert!(
                !spaces.check(TA, va, 1, false),
                "memory of Linux in a system call"
            );
            assert_eq!(machine.load(&spaces, TA, va), Some(0x55));
            assert_eq!(machine.store(&spaces, TA, va, 0x55), write);
            spaces.unshare(TA, &mut machine);
            expected.shared[place] = None;
            compare(&spaces, &mut machine, TA, &expected);
        }
    }
}

#[test]
fn check_agrees_with_the_walk_for_each_byte() {
    let (mut spaces, mut machine) = started();
    let ta = program(0, 2, 1, 1, 2, 2);
    assert!(spaces.build(TA, &ta, &mut machine));
    let list = List(vec![LINUX]);
    spaces.share(TA, 0, &list, Ghost::assume_new(), 0, 4096, true);
    let mut random = Random(0x1234_5678_9abc_def1);
    let mut seen = [0; 2];
    for round in 0..6000 {
        let page = random.below(14);
        let page = if page > 11 { 500 + page } else { page };
        let va = USER + page * 4096 + [0, 1, 2000, 4095][random.below(4) as usize];
        let len = [0, 1, 2, 2096, 4095, 4096][random.below(6) as usize];
        let write = round % 2 == 0;
        let good = (va..va + len).all(|a| match walk(&spaces, machine.at, spaces.root(TA), a) {
            Found::Page {
                non_secure,
                write: w,
                ..
            } => !non_secure && (w || !write),
            _ => false,
        });
        assert_eq!(
            spaces.check(TA, va, len as usize, write),
            good,
            "{va:#x} {len}"
        );
        seen[good as usize] += 1;
    }
    assert!(seen[0] > 1000 && seen[1] > 1000);
    for (va, len) in [
        (0, 1),
        (USER - 1, 1),
        (USER - 1, 2),
        (u64::MAX, 1),
        (u64::MAX - 4095, 4096),
        (1 << 63 | (USER + 4096), 1),
    ] {
        assert!(!spaces.check(TA, va, len, false), "{va:#x} {len}");
    }
    assert!(!spaces.check(SERVICE, USER + 4096, 1, false));
    // And a copy between the spaces goes through.
    let from = USER + 4096 + 100;
    machine.copy_in(&spaces, TA, from, 400, 4096);
    assert_eq!((machine.pool[400][0], machine.pool[400][4095]), (1, 2));
}

/// Many steps in any order, next to a simple record of what should be there. Programs write all that they reach, so a
/// page that is not cleared, or an entry that is not flushed, shows up.
#[test]
fn any_order_of_steps() {
    let (mut spaces, mut machine) = started();
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut expected = [Expected::default(), Expected::default()];
    let mut done = [0; 5];
    for _ in 0..800 {
        let s = random.below(2) as usize;
        let live = expected[s].program.is_some();
        match random.below(5) {
            0 | 1 if !live => {
                let p = Program {
                    entry: USER + 4096,
                    image: IMAGE + random.below(100) * 4096,
                    code: 1 + random.below(20) as usize,
                    constants: random.below(9) as usize,
                    data: random.below(5) as usize,
                    zero: random.below(200) as usize,
                    stack: 1 + random.below(250) as usize,
                };
                let need = p.data + p.zero + p.stack;
                let used = expected[1 - s].own.len();
                assert_eq!(
                    spaces.build(s, &p, &mut machine),
                    used + need <= SECURE_PAGES
                );
                if used + need > SECURE_PAGES {
                    done[4] += 1;
                    continue;
                }
                done[0] += 1;
                expected[s].program = Some(p);
                expected[s].own = own_pages(&spaces, s, &p);
                for (n, address) in expected[s].own.iter().enumerate() {
                    assert!(
                        !expected[1 - s].own.contains(address),
                        "a page with two owners"
                    );
                    let first = if n < p.data {
                        image_byte(p.image + ((p.code + p.constants + n) * 4096) as u64)
                    } else {
                        0
                    };
                    let page = &machine.pool[((address - POOL) / 4096) as usize];
                    assert!(page.iter().all(|b| *b == first), "a page with old content");
                }
            }
            1 | 2 if live => {
                let place = random.below(PLACES as u64) as usize;
                if expected[s].shared[place].is_some() {
                    continue;
                }
                let pages: Vec<u64> = (0..1 + random.below(20))
                    .map(|_| LINUX + random.below(LINUX_PAGES as u64) * 4096)
                    .collect();
                let bytes = pages.len() as u64 * 4096;
                let offset = random.below(bytes);
                let size = 1 + random.below(bytes - offset);
                let write = random.below(2) == 0;
                let list = List(pages);
                spaces.share(s, place, &list, Ghost::assume_new(), offset, size, write);
                let part = (offset / 4096) as usize..=((offset + size - 1) / 4096) as usize;
                expected[s].shared[place] = Some((list.0[part].to_vec(), write));
                done[1] += 1;
            }
            3 => {
                spaces.unshare(s, &mut machine);
                expected[s].shared = Default::default();
                done[2] += 1;
            }
            4 if random.below(3) == 0 => {
                spaces.end(s, &mut machine);
                expected[s] = Expected::default();
                done[3] += 1;
            }
            _ => continue,
        }
        for (s, expected) in expected.iter().enumerate() {
            compare(&spaces, &mut machine, s, expected);
            for n in 0..512 * (PLACES as u64 + 1) {
                let writes = matches!(expected.page(n), Found::Page { write: true, .. });
                assert_eq!(
                    machine.store(&spaces, s, USER + n * 4096 + n % 4096, 0xee),
                    writes
                );
            }
        }
        let used = expected[0].own.len() + expected[1].own.len();
        let clear = machine.pool.iter().filter(|p| **p == [0; 4096]).count();
        assert!(clear >= SECURE_PAGES - used, "a free page is not clear");
    }
    // Built, shared, unshared, ended, out of memory.
    assert!(done.iter().all(|n| *n >= 3), "{done:?}");
}
