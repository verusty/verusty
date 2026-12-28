//! Sharing on the host: lists that Linux wrote, broken ones, and random ones, each compared with a second manager. That one is
//! written from docs/FFA.md with ordinary collections, reads the description field by field, and shares no code with the real one.
use std::collections::{BTreeMap, BTreeSet};
use verusty_adapter::config::{MEMORIES, PAGE_WORDS};
use verusty_adapter::promise::Manager;
use verusty_adapter::ram::{RamMap, Range};
use verusty_manager::shares::{Shared, Shares};

type Page = [u64; PAGE_WORDS];
type List = Vec<(u64, u32)>;

const RAM: u64 = 0x4000_0000;
const RAM_END: u64 = 0xc000_0000;
/// A second one, high up and small.
const HIGH: u64 = 0x9_0000_0000;
const HIGH_END: u64 = 0x9_0001_0000;
/// In the middle of normal memory, to have more edges.
const SECURE: Range = Range {
    start: 0x5000_0000,
    end: 0x5100_0000,
};

const INVALID: i32 = -2;
const NO_MEMORY: i32 = -3;
const DENIED: i32 = -6;

fn is_normal(page: u64) -> bool {
    let inside = |start, end| (start..end).contains(&page);
    page.is_multiple_of(4096)
        && (inside(RAM, RAM_END) || inside(HIGH, HIGH_END))
        && !inside(SECURE.start, SECURE.end)
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Said {
    Done(u64),
    More(u64, u32),
    Refused(i32),
}

struct Part {
    id: u64,
    pages: Vec<u64>,
    /// All pages and all bytes that were announced.
    total: usize,
    bytes: u32,
    sent: u32,
}

/// The second manager.
struct Model {
    table: BTreeMap<u64, Vec<u64>>,
    part: Option<Part>,
    /// How many pages were named of what the endpoint has.
    held: BTreeMap<u64, usize>,
    /// Which share uses a page of the table's memory.
    pool: Vec<u64>,
    /// How many shares without a record there were.
    small: u64,
    /// All handles of the table that were ever given.
    given: BTreeSet<u64>,
}

fn field(bytes: &[u8], at: usize, size: usize) -> u64 {
    bytes[at..at + size]
        .iter()
        .rev()
        .fold(0, |n, b| n << 8 | u64::from(*b))
}

/// The pages, if all ranges are good.
fn ranges(bytes: &[u8]) -> Option<Vec<u64>> {
    assert!(bytes.len().is_multiple_of(16));
    let mut pages = Vec::new();
    for range in bytes.chunks(16) {
        let (start, count) = (field(range, 0, 8), field(range, 8, 4));
        if count == 0 || count > 16384 || field(range, 12, 4) != 0 {
            return None;
        }
        for i in 0..count {
            let page = start.checked_add(i * 4096)?;
            if !is_normal(page) {
                return None;
            }
            pages.push(page);
        }
        if pages.len() > 16384 {
            return None;
        }
    }
    Some(pages)
}

impl Model {
    fn new() -> Self {
        Model {
            table: BTreeMap::new(),
            part: None,
            held: BTreeMap::new(),
            pool: vec![0; 16384],
            small: 0,
            given: BTreeSet::new(),
        }
    }

    fn drop_unfinished(&mut self) {
        if let Some(p) = self.part.take() {
            self.free(p.id);
        }
    }

    fn free(&mut self, id: u64) {
        self.pool
            .iter_mut()
            .filter(|p| **p == id)
            .for_each(|p| *p = 0);
    }

    /// The first free piece of the pool.
    fn place(&self, pages: usize) -> Option<usize> {
        let mut free = 0;
        for (i, owner) in self.pool.iter().enumerate() {
            free = if *owner == 0 { free + 1 } else { 0 };
            if free == pages {
                return Some(i + 1 - pages);
            }
        }
        None
    }

    /// `got` is what the real one said. Only the handle is taken from it, and checked.
    fn begin(&mut self, bytes: &[u8], total: u32, got: Said) -> Said {
        self.drop_unfinished();
        let here = bytes.len() as u32;
        let Some(count) = Self::announced(bytes, total) else {
            return Said::Refused(INVALID);
        };
        let Some(pages) = ranges(&bytes[80..]) else {
            return Said::Refused(INVALID);
        };
        if pages.len() > count || here == total && pages.len() != count {
            return Said::Refused(INVALID);
        }
        if total == 96 && count <= 1024 {
            let id = 1 << 62
                | (self.small % 0x10000) << 46
                | (count as u64 - 1) << 36
                | (pages[0] / 4096);
            self.small += 1;
            return Said::Done(id);
        }
        let place = self.place(count);
        let (Some(place), true) = (place, self.table.len() < 216) else {
            return Said::Refused(NO_MEMORY);
        };
        let (Said::Done(id) | Said::More(id, _)) = got else {
            panic!("refused, and there is room");
        };
        assert!(id != 0 && id >> 62 == 0 && self.given.insert(id), "{id:#x}");
        self.pool[place..place + count].fill(id);
        if here == total {
            self.table.insert(id, pages);
            return Said::Done(id);
        }
        self.part = Some(Part {
            id,
            pages,
            total: count,
            bytes: total,
            sent: here,
        });
        Said::More(id, here)
    }

    /// How many pages the head announces, if it is right.
    fn announced(bytes: &[u8], total: u32) -> Option<usize> {
        if bytes.len() < 96 || bytes.len() != total.min(4096) as usize {
            return None;
        }
        // Offset, size and value of each field.
        let head = [
            (0, 2, 0),       // sender: Linux
            (2, 2, 0x2f),    // normal memory, write-back, inner shareable
            (4, 4, 0),       // flags
            (8, 8, 0),       // handle
            (16, 8, 0),      // tag
            (24, 4, 16),     // size of a receiver's part
            (28, 4, 1),      // one receiver
            (32, 4, 48),     // where it is
            (36, 4, 0),      // reserved
            (40, 8, 0),      // reserved
            (48, 2, 0x8001), // receiver: the endpoint
            (50, 1, 2),      // may read and write
            (51, 1, 0),      // flags
            (52, 4, 64),     // where the ranges are described
            (56, 8, 0),      // reserved
            (72, 8, 0),      // reserved
        ];
        for (at, size, value) in head {
            if field(bytes, at, size) != value {
                return None;
            }
        }
        let (pages, ranges) = (field(bytes, 64, 4), field(bytes, 68, 4));
        let good = (1..=16384).contains(&pages)
            && (1..=pages).contains(&ranges)
            && u64::from(total) == 80 + 16 * ranges;
        good.then_some(pages as usize)
    }

    fn go_on(&mut self, id: u64, bytes: &[u8]) -> Said {
        let Some(p) = &mut self.part else {
            return Said::Refused(INVALID);
        };
        if p.id != id {
            return Said::Refused(INVALID);
        }
        let left = p.bytes - p.sent;
        if bytes.len() == left.min(4096) as usize {
            if let Some(pages) = ranges(bytes) {
                p.pages.extend(pages);
                p.sent += bytes.len() as u32;
                if p.sent < p.bytes && p.pages.len() <= p.total {
                    return Said::More(id, p.sent);
                }
                if p.sent == p.bytes && p.pages.len() == p.total {
                    self.table.insert(id, self.part.take().unwrap().pages);
                    return Said::Done(id);
                }
            }
        }
        self.drop_unfinished();
        Said::Refused(INVALID)
    }

    fn pages(&self, id: u64) -> Option<Vec<u64>> {
        if id >> 62 == 1 {
            let (first, count) = (id % (1 << 36), (id >> 36) % 1024 + 1);
            return Some((0..count).map(|i| (first + i) * 4096).collect());
        }
        self.table.get(&id).cloned()
    }

    fn reclaim(&mut self, id: u64) -> Result<(), i32> {
        if self.pages(id).is_none() {
            return Err(INVALID);
        }
        if self.held.contains_key(&id) {
            return Err(DENIED);
        }
        if self.table.remove(&id).is_some() {
            self.free(id);
        }
        Ok(())
    }
}

/// Both of them. Each function does the same with both and compares.
struct Both {
    real: Box<Shares>,
    model: Model,
    map: RamMap,
    random: u64,
}

fn answer(r: Shared) -> Said {
    match r {
        Shared::Done { id } => Said::Done(id),
        Shared::More { id, sent } => Said::More(id, sent),
        Shared::Refused { code } => Said::Refused(code),
    }
}

fn bytes_of(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

impl Both {
    fn new() -> Self {
        let mut map = RamMap::new(SECURE);
        // `add` refuses a range that touches secure memory.
        assert!(map.add(RAM, SECURE.start - RAM));
        assert!(map.add(SECURE.end, RAM_END - SECURE.end));
        assert!(map.add(HIGH, HIGH_END - HIGH));
        Both {
            real: Box::new(Shares::empty()),
            model: Model::new(),
            map,
            random: 0x9e37_79b9_7f4a_7c15,
        }
    }

    fn below(&mut self, n: u64) -> u64 {
        self.random ^= self.random << 13;
        self.random ^= self.random >> 7;
        self.random ^= self.random << 17;
        (self.random >> 8) % n
    }

    /// The kernel's copy: what came, and behind it whatever was there before.
    fn copy(&mut self, words: &[u64]) -> Page {
        let old = [0, 1, u64::MAX, RAM, RAM + 4096][self.below(5) as usize];
        let mut page = [old; PAGE_WORDS];
        page[..words.len()].copy_from_slice(words);
        page
    }

    fn begin(&mut self, words: &[u64], total: u32) -> Said {
        let page = self.copy(words);
        let here = 8 * words.len() as u32;
        let got = answer(self.real.begin(&page, total, here, &self.map));
        assert_eq!(got, self.model.begin(&bytes_of(words), total, got));
        got
    }

    fn go_on(&mut self, id: u64, words: &[u64]) -> Said {
        let page = self.copy(words);
        let got = answer(
            self.real
                .go_on(id, &page, 8 * words.len() as u32, &self.map),
        );
        assert_eq!(got, self.model.go_on(id, &bytes_of(words)));
        got
    }

    fn drop_unfinished(&mut self) {
        self.real.drop_unfinished();
        self.model.drop_unfinished();
    }

    fn reclaim(&mut self, id: u64) -> Result<(), i32> {
        let got = self.real.reclaim(id);
        assert_eq!(got, self.model.reclaim(id), "{id:#x}");
        got
    }

    fn retrieve(&mut self, id: u64) -> bool {
        let got = self.real.retrieve(id);
        let pages = self
            .model
            .pages(id)
            .filter(|_| self.model.held.len() < MEMORIES);
        let Some(pages) = pages else {
            assert!(got.is_none());
            return false;
        };
        let offer = got.expect("a share that is there");
        assert_eq!(offer.pages, pages.len() as u64);
        assert!(offer.write && !offer.secure);
        self.model.held.insert(id, 0);
        true
    }

    /// False when the list has ended.
    fn more(&mut self, id: u64) -> bool {
        let pages = self.model.pages(id).unwrap();
        let known = self.model.held.get_mut(&id).unwrap();
        let mut page = [u64::MAX; PAGE_WORDS];
        let n = self.real.more(id, &mut page).expect("never gives up");
        assert!(0 < n && n <= PAGE_WORDS / 2);
        for range in page[..2 * n].chunks(2) {
            assert!(range[1] > 0);
            for i in 0..range[1] {
                assert_eq!(range[0] + i * 4096, pages[*known]);
                *known += 1;
            }
        }
        *known < pages.len()
    }

    fn relinquish(&mut self, id: u64) {
        self.real.relinquish(id);
        self.model.held.remove(&id);
    }

    /// The whole of a share, from `retrieve` to its last page.
    fn take(&mut self, id: u64) {
        assert!(self.retrieve(id));
        while self.more(id) {}
    }

    fn look_at(&mut self, id: u64) {
        self.take(id);
        self.relinquish(id);
    }

    /// Everything that is finished is still there, page by page.
    fn look_at_all(&mut self) {
        let ids: Vec<u64> = self.model.table.keys().copied().collect();
        for id in ids {
            if !self.model.held.contains_key(&id) && self.model.held.len() < MEMORIES {
                self.look_at(id);
            }
        }
    }

    /// Sends a list as Linux does.
    fn share(&mut self, list: &List) -> Said {
        let (total, parts) = fragments(list);
        let mut said = self.begin(&parts[0], total);
        for part in &parts[1..] {
            let Said::More(id, _) = said else { break };
            said = self.go_on(id, part);
        }
        said
    }
}

fn describe(list: &List) -> Vec<u64> {
    let pages: u64 = list.iter().map(|r| u64::from(r.1)).sum();
    let mut words = vec![0x2f_0000, 0, 0, 0x1_0000_0010, 0x30, 0, 0x40_0002_8001, 0];
    words.extend([pages | (list.len() as u64) << 32, 0]);
    words.extend(list.iter().flat_map(|r| [r.0, u64::from(r.1)]));
    words
}

/// The number of bytes, and the fragments: each is full but the last one.
fn fragments(list: &List) -> (u32, Vec<Vec<u64>>) {
    let words = describe(list);
    let parts = words.chunks(PAGE_WORDS).map(<[u64]>::to_vec).collect();
    (8 * words.len() as u32, parts)
}

/// `n` single pages, none next to the one before.
fn scattered(n: usize, first: u64) -> List {
    (0..n as u64).map(|i| (first + i * 0x2000, 1)).collect()
}

fn recorded(kind: &str) -> Vec<Vec<u64>> {
    let mut lists = Vec::new();
    for line in include_str!("recorded.txt").lines() {
        if let Some(words) = line.strip_prefix(kind) {
            let words = words.split_whitespace();
            lists.push(words.map(|w| u64::from_str_radix(w, 16).unwrap()).collect());
        }
    }
    lists
}

#[test]
fn what_linux_wrote_at_1_1() {
    let all = recorded("1.1 ");
    assert_eq!(all.len(), 4);
    let mut both = Both::new();
    let mut names = BTreeSet::new();
    for words in &all {
        let Said::Done(id) = both.begin(words, 8 * words.len() as u32) else {
            panic!("refused")
        };
        assert!(names.insert(id));
        both.look_at(id);
    }
    // The last one is a buffer of 28 scattered pages, the others are messages.
    assert_eq!(both.model.table.len(), 1);
    both.look_at_all();
    for id in names {
        assert_eq!(both.reclaim(id), Ok(()));
    }
}

#[test]
fn ranges_that_linux_wrote_at_1_2() {
    let all = recorded("ranges ");
    assert!(all.iter().any(|w| w.len() == 2 * 509));
    let mut both = Both::new();
    for words in &all {
        let list: List = words.chunks(2).map(|r| (r[0], r[1] as u32)).collect();
        let Said::Done(id) = both.share(&list) else {
            panic!("refused")
        };
        both.look_at_all();
        let pages = list.iter().map(|r| r.1 as usize).sum();
        assert_eq!(both.model.pages(id).unwrap().len(), pages);
    }
    // The part for the receiver is longer there, so all that follows lies elsewhere.
    let new = [
        0x2f_0000,
        0,
        0,
        0x1_0000_0020,
        0x30,
        0,
        0x50_0002_8001,
        0,
        0,
        0,
        0x1_0000_0001,
        0,
        0x47a0_6000,
        1,
    ];
    assert_eq!(both.begin(&new, 0x70), Said::Refused(INVALID));
}

#[test]
fn every_bit_counts() {
    let mut both = Both::new();
    let one = describe(&vec![(RAM + 0x3000, 1)]);
    let three = describe(&vec![(RAM, 5), (RAM + 0x8000, 1), (HIGH, 16)]);
    for words in [one, three] {
        let total = 8 * words.len() as u32;
        assert!(matches!(both.begin(&words, total), Said::Done(_)));
        for bit in 0..64 * words.len() {
            let mut w = words.clone();
            w[bit / 64] ^= 1 << (bit % 64);
            let said = both.begin(&w, total);
            // Only another place for a range can be as good.
            let in_address = bit / 64 >= 10 && (bit / 64).is_multiple_of(2);
            assert!(in_address || said == Said::Refused(INVALID), "bit {bit}");
        }
        for bit in 0..32 {
            let said = both.begin(&words, total ^ 1 << bit);
            assert_eq!(said, Said::Refused(INVALID));
        }
    }
    both.look_at_all();
}

#[test]
fn every_length() {
    let mut both = Both::new();
    let words = describe(&scattered(600, RAM));
    for here in 0..=PAGE_WORDS {
        for total in [96, 4080, 4096, 4112, 8 * words.len() as u32] {
            let said = both.begin(&words[..here], total);
            let good = here == PAGE_WORDS && total == 8 * words.len() as u32;
            assert_eq!(matches!(said, Said::More(..)), good, "{here} {total}");
        }
    }
    for here in 0..=PAGE_WORDS / 2 {
        let Said::More(id, sent) = both.begin(&words[..PAGE_WORDS], 8 * words.len() as u32) else {
            panic!("refused")
        };
        assert_eq!(sent, 4096);
        let said = both.go_on(id, &words[PAGE_WORDS..][..2 * here]);
        let good = here == PAGE_WORDS / 2;
        assert_eq!(matches!(said, Said::More(..)), good, "{here}");
    }
}

#[test]
fn edges_of_memory() {
    let mut both = Both::new();
    for (start, count, good) in [
        (RAM, 1, true),
        (RAM - 4096, 1, false),
        (RAM - 4096, 2, false),
        (RAM + 8, 1, false),
        (RAM_END - 4096, 1, true),
        (RAM_END - 4096, 2, false),
        (SECURE.start - 4096, 1, true),
        (SECURE.start - 4096, 2, false),
        (SECURE.start, 1, false),
        (SECURE.end - 4096, 2, false),
        (SECURE.end, 1, true),
        (HIGH, 16, true),
        (HIGH, 17, false),
        (RAM, 1024, true),
        (RAM, 1025, true),
        (RAM, 16384, true),
        (RAM, 16385, false),
        (RAM, u32::MAX, false),
        (u64::MAX - 4095, 1, false),
        (u64::MAX - 4095, 2, false),
        (0, 1, false),
        (RAM | 1 << 48, 1, false),
        (RAM | 1 << 63, 1, false),
    ] {
        let said = both.begin(&describe(&vec![(start, count)]), 96);
        assert_eq!(matches!(said, Said::Done(_)), good, "{start:#x} {count}");
        if let Said::Done(id) = said {
            // One of 1024 pages needs no record, one of 1025 does.
            assert_eq!(both.model.table.contains_key(&id), count > 1024);
            both.look_at(id);
            assert_eq!(both.reclaim(id), Ok(()));
        }
    }
}

/// Ranges are missing, though all pages that were announced are here already. This share is not finished, and never will be.
#[test]
fn all_pages_are_here_but_not_all_ranges() {
    let mut both = Both::new();
    // After one fragment, with 251 ranges, and after two, with 507.
    for (ranges, first) in [(300, 251), (600, 507)] {
        let mut list = scattered(ranges, RAM);
        list[7] = (RAM + 0x100_0000, (ranges - first + 1) as u32);
        let (total, mut parts) = fragments(&list);
        let last = parts.pop().unwrap();
        for (announced, good) in [(ranges as u64 - 1, false), (ranges as u64, true)] {
            parts[0][8] = announced | (ranges as u64) << 32;
            let mut said = both.begin(&parts[0], total);
            for part in &parts[1..] {
                let Said::More(id, _) = said else { break };
                said = both.go_on(id, part);
            }
            assert_eq!(matches!(said, Said::More(..)), good);
        }
        let id = both.model.part.as_ref().unwrap().id;
        assert!(!both.retrieve(id));
        assert_eq!(both.reclaim(id), Err(INVALID));
        assert_eq!(both.go_on(id, &last), Said::Refused(INVALID));
        assert!(!both.retrieve(id));
    }
}

#[test]
fn unfinished_shares() {
    let mut both = Both::new();
    let list = scattered(16384, RAM + 0x100_0000 * 17);
    let (total, parts) = fragments(&list);
    assert_eq!((total, parts.len()), (262224, 65));
    // Dropped at each place, and each time all of the memory is there again.
    for stop in 1..parts.len() {
        let mut said = both.begin(&parts[0], total);
        for part in &parts[1..stop] {
            let Said::More(id, _) = said else {
                panic!("{said:?}")
            };
            assert!(!both.retrieve(id));
            assert_eq!(both.reclaim(id), Err(INVALID));
            assert_eq!(both.go_on(id ^ 1, part), Said::Refused(INVALID));
            assert_eq!(both.go_on(id ^ 1 << 40, part), Said::Refused(INVALID));
            said = both.go_on(id, part);
        }
        let Said::More(id, _) = said else {
            panic!("{said:?}")
        };
        match stop % 3 {
            0 => both.drop_unfinished(),
            1 => assert_eq!(both.go_on(id, &parts[stop][..2]), Said::Refused(INVALID)),
            _ => assert!(matches!(
                both.begin(&describe(&vec![(RAM, 1)]), 96),
                Said::Done(_)
            )),
        }
        assert_eq!(both.go_on(id, &parts[stop]), Said::Refused(INVALID));
    }
    let Said::Done(id) = both.share(&list) else {
        panic!("refused")
    };
    both.look_at(id);
    assert_eq!(both.share(&scattered(2, RAM)), Said::Refused(NO_MEMORY));
    assert_eq!(both.reclaim(id), Ok(()));
    assert!(matches!(both.share(&list), Said::Done(_)));
}

#[test]
fn a_full_table_does_not_stop_messages() {
    let mut both = Both::new();
    let mut ids = Vec::new();
    for i in 0..216 {
        let Said::Done(id) = both.share(&scattered(2, RAM + i * 0x10000)) else {
            panic!("refused at {i}")
        };
        ids.push(id);
    }
    for _ in 0..3 {
        assert_eq!(both.share(&scattered(2, RAM)), Said::Refused(NO_MEMORY));
        assert!(matches!(both.share(&vec![(RAM, 1)]), Said::Done(_)));
        assert!(matches!(both.share(&vec![(RAM, 1024)]), Said::Done(_)));
        assert_eq!(both.share(&vec![(RAM, 1025)]), Said::Refused(NO_MEMORY));
    }
    // While the endpoint has one it stays, and its place too.
    both.take(ids[100]);
    assert_eq!(both.reclaim(ids[100]), Err(DENIED));
    assert_eq!(both.share(&scattered(2, RAM)), Said::Refused(NO_MEMORY));
    both.relinquish(ids[100]);
    assert_eq!(both.reclaim(ids[100]), Ok(()));
    assert_eq!(both.reclaim(ids[100]), Err(INVALID));
    let Said::Done(id) = both.share(&scattered(2, RAM)) else {
        panic!("refused")
    };
    // The old handle is not the new one, though the place is the same.
    assert_eq!(id % 1024, ids[100] % 1024);
    assert!(id != ids[100] && !both.retrieve(ids[100]));
    both.look_at_all();
}

#[test]
fn all_places_of_the_endpoint() {
    let mut both = Both::new();
    let id = |i: u64| 1 << 62 | (i % 1024) << 36 | i;
    for i in 0..256 {
        both.take(id(i));
        assert_eq!(both.reclaim(id(i)), Err(DENIED));
    }
    assert!(!both.retrieve(id(256)));
    both.relinquish(id(77));
    both.take(id(256));
    assert!(!both.retrieve(id(77)));
    assert_eq!(both.reclaim(id(77)), Ok(()));
    // Each place can be used again.
    for i in (0..=256).filter(|i| *i != 77) {
        both.relinquish(id(i));
        assert_eq!(both.reclaim(id(i)), Ok(()));
    }
    for i in 0..256 {
        both.take(id(i));
    }
}

#[test]
fn handles_come_again_only_after_65536() {
    let mut both = Both::new();
    let words = describe(&vec![(RAM, 1)]);
    let first = both.begin(&words, 96);
    for _ in 1..0x10000 {
        assert_ne!(both.begin(&words, 96), first);
    }
    assert_eq!(both.begin(&words, 96), first);
}

/// A list that Linux could send.
fn random_list(both: &mut Both) -> List {
    let n = match both.below(10) {
        0..=2 => 1,
        3..=6 => 2 + both.below(20),
        7 => 240 + both.below(30),
        8 => 500 + both.below(30),
        _ => 1 + both.below(1200),
    };
    let most = [1, 1, 3, 60, 1500][both.below(5) as usize].min(17000 / n);
    let page = |both: &mut Both, count| loop {
        let start = RAM + both.below((RAM_END - RAM) / 4096) * 4096;
        let end = start + u64::from(count) * 4096;
        if end <= RAM_END && (end <= SECURE.start || start >= SECURE.end) {
            break start;
        }
    };
    (0..n)
        .map(|_| {
            let count = 1 + both.below(most.max(1)) as u32;
            (page(both, count), count)
        })
        .collect()
}

/// One thing in it is wrong, or perhaps still right.
fn spoil(both: &mut Both, total: &mut u32, parts: &mut Vec<Vec<u64>>) {
    let i = both.below(parts.len() as u64) as usize;
    let at = both.below(parts[i].len() as u64) as usize;
    match both.below(8) {
        0 => parts[i][at] ^= 1 << both.below(64),
        1 => parts[i][at] = [0, 1, u64::MAX, 1 << 32, 16385][both.below(5) as usize],
        2 => {
            let shorter =
                parts[i].len() - 1 - both.below(4).min(parts[i].len() as u64 - 1) as usize;
            parts[i].truncate(shorter);
        }
        3 => *total = (*total).wrapping_add([16, u32::MAX - 15, 8, 4096][both.below(4) as usize]),
        4 => parts[0][8] = parts[0][8].wrapping_add([1, u64::MAX][both.below(2) as usize]),
        5 => {
            parts.remove(i);
        }
        6 => {
            let again = parts[i].clone();
            parts.insert(i, again);
        }
        _ => {
            let j = both.below(parts.len() as u64) as usize;
            parts.swap(i, j);
        }
    }
}

/// Linux and the endpoint do whatever they may, in any order.
fn random_run(seed: u64, steps: u32) -> [u32; 5] {
    let mut both = Both::new();
    both.random ^= seed.wrapping_mul(0x2545_f491_4f6c_dd1d);
    let mut names: Vec<u64> = vec![0, u64::MAX, 1 << 62, 1];
    // What is still to be sent of a list.
    let mut rest: Vec<Vec<u64>> = Vec::new();
    let mut reading = None;
    let mut seen = [0; 5];
    for step in 0..steps {
        let name = names[both.below(names.len() as u64) as usize];
        let said = match both.below(20) {
            0..=3 => {
                let list = random_list(&mut both);
                let (mut total, mut parts) = fragments(&list);
                if both.below(3) == 0 {
                    spoil(&mut both, &mut total, &mut parts);
                }
                if parts.is_empty() {
                    continue;
                }
                rest = parts.split_off(1);
                Some(both.begin(&parts[0], total))
            }
            4..=11 if !rest.is_empty() => {
                let id = both.model.part.as_ref().map_or(name, |p| p.id);
                let id = if both.below(100) == 0 { name } else { id };
                let part = rest[0].clone();
                let said = both.go_on(id, &part);
                if said != Said::Refused(INVALID) || both.model.part.is_none() {
                    rest.remove(0);
                }
                Some(said)
            }
            12 if both.below(20) == 0 => {
                both.drop_unfinished();
                None
            }
            13..=14 => {
                seen[3] += both.reclaim(name).is_ok() as u32;
                None
            }
            15..=17 => {
                let id = if both.below(9) == 0 {
                    name ^ 1 << both.below(64)
                } else {
                    name
                };
                if reading.is_none() && !both.model.held.contains_key(&id) && both.retrieve(id) {
                    reading = Some(id);
                }
                None
            }
            _ => {
                if both.model.held.contains_key(&name)
                    && reading != Some(name)
                    && both.below(2) == 0
                {
                    both.relinquish(name);
                    seen[4] += 1;
                }
                None
            }
        };
        if let Some(id) = reading {
            if !both.more(id) {
                reading = None;
            }
        }
        match said {
            Some(Said::Done(id)) => {
                names.push(id);
                seen[0] += 1;
            }
            Some(Said::More(id, _)) => {
                names.push(id);
                seen[1] += 1;
            }
            Some(Said::Refused(_)) => seen[2] += 1,
            None => {}
        }
        if names.len() > 300 {
            let i = both.below(names.len() as u64) as usize;
            names.swap_remove(i);
        }
        if step % 500 == 499 && reading.is_none() {
            both.look_at_all();
        }
    }
    seen
}

#[test]
fn random_steps() {
    let mut sum = [0; 5];
    for seed in 0..12 {
        for (sum, n) in sum.iter_mut().zip(random_run(seed, 4000)) {
            *sum += n;
        }
    }
    println!("done, more, refused, taken back, given back: {sum:?}");
    assert!(sum.iter().all(|n| *n > 500), "{sum:?}");
}
