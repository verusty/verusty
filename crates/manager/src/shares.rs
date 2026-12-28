//! The memory that Linux shares.
//!
//! A share of one range of at most 1024 pages needs no record, see `handle`. All others are entries of a table, for which
//! the registry of the endpoint serves once more. The share of which fragments are missing is an entry as well.
use crate::abi::*;
use crate::descriptor::*;
use crate::handle::*;
use verusty_adapter::config::*;
use verusty_adapter::promise::*;
use verusty_adapter::ram::RamMap;
#[cfg(verus_only)]
use verusty_adapter::ram::{Ram, ADDRESSES};
use verusty_adapter::registry::*;
use vstd::prelude::*;

verus! {

/// A share of which fragments are missing.
pub ghost struct Part {
    pub id: u64,
    /// Those that are here.
    pub pages: Seq<u64>,
    /// How many there have to be in the end.
    pub total: nat,
    /// Ranges and bytes to come, and bytes that are here.
    pub ranges: nat,
    pub left: nat,
    pub sent: nat,
}

pub ghost struct Book {
    /// Finished shares that need a record.
    pub table: Map<u64, Seq<u64>>,
    pub part: Option<Part>,
    /// What the endpoint has.
    pub held: Map<u64, Held>,
}

pub enum Shared {
    Done { id: u64 },
    More { id: u64, sent: u32 },
    Refused { code: i32 },
}

/// What a share has to become, if its pages are complete.
pub open spec fn finished(a: Book, pages: Seq<u64>, ranges: int, id: u64, z: Book) -> bool {
    &&& z.held == a.held && z.part is None
    &&& if ranges == 1 && pages.len() <= 1024 {
        z.table == a.table && (run_of(id) matches Some(r) && pages == run((r.page * PAGE) as u64, r.pages as nat))
    } else {
        z.table == a.table.insert(id, pages) && !a.table.contains_key(id) && place_of(id) is Some
    }
}

/// The first fragment. An unfinished share is forgotten in any case.
pub open spec fn begun(a: Book, w: Seq<u64>, total: u32, here: u32, ram: Ram, z: Book, r: Shared) -> bool {
    let h = head_of(w, total, here);
    let n = (here - 80) / 16;
    let list = w.skip(FIRST_RANGE as int);
    let good = h is Some && are_good_ranges(list, n, ram) && ranged(list, n).len() <= h->0.pages && (here == total ==> ranged(list, n).len()
        == h->0.pages);
    match r {
        Shared::Done { id } => good && here == total && finished(a, ranged(list, n), n, id, z),
        Shared::More { id, sent } => {
            &&& good && here < total && sent == here
            &&& z.held == a.held && z.table == a.table && !a.table.contains_key(id) && place_of(id) is Some
            &&& z.part == Some(Part {
                id,
                pages: ranged(list, n),
                total: h->0.pages as nat,
                ranges: (h->0.ranges - n) as nat,
                left: (total - here) as nat,
                sent: here as nat,
            })
        },
        Shared::Refused { code } => z == (Book { part: None, ..a }) && code == if good { NO_MEMORY } else { INVALID_PARAMETERS },
    }
}

/// One more. A wrong handle changes nothing. Any other mistake ends the share.
pub open spec fn went_on(a: Book, id: u64, w: Seq<u64>, here: u32, ram: Ram, z: Book, r: Shared) -> bool {
    if a.part is None || a.part->0.id != id {
        z == a && r == (Shared::Refused { code: INVALID_PARAMETERS })
    } else {
        let p = a.part->0;
        let n = here as int / 16;
        let pages = p.pages + ranged(w, n);
        let good = here == first_part(p.left as u32) && are_good_ranges(w, n, ram) && pages.len() <= p.total && (here == p.left ==> pages.len()
            == p.total);
        match r {
            Shared::Done { id: i } => i == id && good && here == p.left && finished(a, pages, 2, id, z),
            Shared::More { id: i, sent } => {
                &&& i == id && good && here < p.left && sent == p.sent + here
                &&& !a.table.contains_key(id) && place_of(id) is Some
                &&& z == (Book { part: Some(Part { pages, ranges: (p.ranges - n) as nat, left: (p.left - here) as nat, sent: sent as nat, ..p }), ..a })
            },
            Shared::Refused { code } => !good && code == INVALID_PARAMETERS && z == (Book { part: None, ..a }),
        }
    }
}

/// The pages of a handle that needs no record.
pub open spec fn pages_of_run(id: u64) -> Seq<u64> {
    run((run_of(id)->0.page * PAGE) as u64, run_of(id)->0.pages as nat)
}

/// The pages of a handle, if there is such a share. That an unfinished one is none follows, as it is in no table.
pub open spec fn pages_of(b: Book, id: u64) -> Option<Seq<u64>> {
    if run_of(id) is Some {
        Some(pages_of_run(id))
    } else if b.table.contains_key(id) {
        Some(b.table[id])
    } else {
        None
    }
}

pub open spec fn reclaimed(a: Book, id: u64, z: Book, r: Result<(), i32>) -> bool {
    if pages_of(a, id) is None {
        z == a && r == Err::<(), i32>(INVALID_PARAMETERS)
    } else if a.held.contains_key(id) {
        z == a && r == Err::<(), i32>(DENIED)
    } else {
        z == (Book { table: a.table.remove(id), ..a }) && r == Ok::<(), i32>(())
    }
}

/// How many handles were given so far. The first counter starts again after 65535.
pub ghost struct Given {
    pub small: u16,
    pub listed: u64,
}

/// Each new share takes the next number of its kind, so Linux does not get a handle twice in a row.
pub open spec fn numbered(a: Given, z: Given, r: Shared) -> bool {
    match r {
        Shared::Done { id } | Shared::More { id, .. } => match run_of(id) {
            Some(r) => id == handle_of(r, a.small) && z == (Given { small: ((a.small + 1) % 0x1_0000) as u16, ..a }),
            None => id / 1024 == a.listed && z == (Given { listed: (a.listed + 1) as u64, ..a }),
        },
        Shared::Refused { .. } => z == a,
    }
}

/// The share of which fragments are missing.
#[derive(Clone, Copy)]
struct Working {
    id: u64,
    /// Its entry in the table.
    place: usize,
    /// Pages, those that are here and all.
    have: u32,
    total: u32,
    /// Bytes to come, and those that are here.
    left: u32,
    sent: u32,
}

/// What the endpoint has. `given` of its pages were named.
#[derive(Clone, Copy)]
struct Lent {
    id: u64,
    pages: u64,
    given: u64,
}

/// More bytes than the longest description has.
spec const MOST_BYTES: int = 80 + 16 * MOST_PAGES;

pub struct Shares {
    /// The names are our handles. `part` says which entry is the unfinished one. The number of its pages would not: ranges may
    /// still come when all pages are here.
    table: Registry,
    part: Option<Working>,
    lent: [Option<Lent>; MEMORIES],
    small: u16,
    listed: u64,
}

impl View for Shares {
    type V = Book;

    closed spec fn view(&self) -> Book {
        Book {
            table: Map::new(self.finished_places().map(|o: int| self.table@[o]->0.cookie), |id: u64| self.table@[place_of(id)->0]->0.pages),
            part: match self.part {
                None => None,
                Some(p) => Some(
                    Part {
                        id: p.id,
                        pages: self.table@[p.place as int]->0.pages,
                        total: p.total as nat,
                        ranges: (p.left / 16) as nat,
                        left: p.left as nat,
                        sent: p.sent as nat,
                    },
                ),
            },
            held: Map::new(self.used().map(|i: int| self.lent@[i]->0.id), |id: u64| self.held_as(id)),
        }
    }
}

impl Shares {
    spec fn is_part(&self, o: int) -> bool {
        self.part matches Some(p) && p.place == o
    }

    spec fn finished_places(&self) -> Set<int> {
        vstd::set_lib::set_int_range(0, MEMORIES as int).filter(|o: int| self.table@[o] is Some && !self.is_part(o))
    }

    /// The places of what the endpoint has.
    spec fn used(&self) -> Set<int> {
        vstd::set_lib::set_int_range(0, MEMORIES as int).filter(|i: int| self.lent@[i] is Some)
    }

    /// The entry of a finished share.
    spec fn entry(&self, id: u64) -> Option<Registered> {
        if place_of(id) matches Some(o) && !self.is_part(o) && has_cookie(self.table@, o, id) {
            self.table@[place_of(id)->0]
        } else {
            None
        }
    }

    /// The same as `pages_of`, without the maps.
    spec fn known(&self, id: u64) -> Option<Seq<u64>> {
        if run_of(id) is Some {
            Some(pages_of_run(id))
        } else {
            match self.entry(id) {
                Some(m) => Some(m.pages),
                None => None,
            }
        }
    }

    spec fn lent_at(&self, i: int, id: u64) -> bool {
        0 <= i < MEMORIES && (self.lent@[i] matches Some(l) && l.id == id)
    }

    spec fn held_as(&self, id: u64) -> Held {
        let l = self.lent@[choose|i: int| #[trigger] self.lent_at(i, id)]->0;
        Held { pages: self.known(id)->0, write: true, secure: false, given: l.given as nat }
    }

    spec fn entry_fits(&self, o: int, m: Registered) -> bool {
        &&& place_of(m.cookie) == Some(o) && m.cookie / 1024 < self.listed
        &&& m.offset == 0 && m.size % PAGE == 0 && page_count(0, m.size) > 1
        &&& self.is_part(o) || m.complete()
    }

    spec fn part_fits(&self, p: Working) -> bool {
        &&& p.place < MEMORIES && (self.table@[p.place as int] matches Some(m) && m.cookie == p.id && p.have == m.pages.len() && p.total
            == page_count(0, m.size))
        &&& p.have <= p.total <= MOST_PAGES
        &&& p.left > 0 && p.left % 16 == 0 && p.sent + p.left <= MOST_BYTES
    }

    spec fn lent_fits(&self, l: Lent) -> bool {
        self.known(l.id) matches Some(p) && p.len() == l.pages && l.given <= l.pages && 0 < l.pages <= MOST_PAGES
    }

    spec fn table_fits(&self) -> bool {
        &&& self.table.wf() && self.table@.len() == MEMORIES
        &&& self.listed <= LISTED
        &&& forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] self.table@[o] matches Some(m) ==> self.entry_fits(o, m))
        &&& self.part matches Some(p) ==> self.part_fits(p)
    }

    spec fn lent_is_sound(&self) -> bool {
        &&& forall|i: int| 0 <= i < MEMORIES ==> (#[trigger] self.lent@[i] matches Some(l) ==> self.lent_fits(l))
        &&& forall|i: int, j: int|
            0 <= i < MEMORIES && 0 <= j < MEMORIES && i != j ==> (#[trigger] self.lent@[i] matches Some(l) ==> (#[trigger] self.lent@[j] matches Some(m)
                ==> l.id != m.id))
    }

    pub closed spec fn given(&self) -> Given {
        Given { small: self.small, listed: self.listed }
    }

    /// The parts of the pool that finished shares use.
    spec fn pieces(&self) -> Pieces {
        match self.part {
            Some(p) => self.table.pieces().update(p.place as int, None),
            None => self.table.pieces(),
        }
    }

    /// Whether a share of so many pages finds a place in the table. An unfinished one is not in the way, as a new one ends it.
    pub closed spec fn has_room(&self, pages: int) -> bool {
        self.listed < LISTED && room_for(self.pieces(), pages)
    }

    /// What the fields say, in terms of the book.
    proof fn book(&self)
        requires
            self.table_fits(),
        ensures
            forall|id: u64| #[trigger] self@.table.contains_key(id) <==> self.entry(id) is Some,
            forall|id: u64| #[trigger] self@.table.contains_key(id) ==> self@.table[id] == self.entry(id)->0.pages,
            forall|id: u64| #[trigger] pages_of(self@, id) == self.known(id),
            forall|id: u64| #[trigger] self@.held.contains_key(id) <==> exists|i: int| #[trigger] self.lent_at(i, id),
            forall|id: u64| #[trigger] self@.held.contains_key(id) ==> self@.held[id] == self.held_as(id),
    {
        vstd::set_lib::lemma_int_range(0, MEMORIES as int);
        let places = self.finished_places();
        let name = |o: int| self.table@[o]->0.cookie;
        assert forall|id: u64| #[trigger] self@.table.contains_key(id) <==> self.entry(id) is Some by {
            places.lemma_map_contains(name, id);
            if places.map(name).contains(id) {
                let o = choose|o: int| places.contains(o) && id == name(o);
                assert(self.table@[o] is Some);
                assert(self.entry_fits(o, self.table@[o]->0));
            }
            if self.entry(id) is Some {
                let o = place_of(id)->0;
                assert(places.contains(o) && name(o) == id);
            }
        }
        assert forall|id: u64| #[trigger] pages_of(self@, id) == self.known(id) by {
            assert(self@.table.contains_key(id) <==> self.entry(id) is Some);
        }
        let used = self.used();
        let id_at = |i: int| self.lent@[i]->0.id;
        assert forall|id: u64| #[trigger] self@.held.contains_key(id) <==> exists|i: int| #[trigger] self.lent_at(i, id) by {
            used.lemma_map_contains(id_at, id);
            if used.map(id_at).contains(id) {
                let i = choose|i: int| used.contains(i) && id == id_at(i);
                assert(self.lent_at(i, id));
            }
            if exists|i: int| #[trigger] self.lent_at(i, id) {
                let i = choose|i: int| #[trigger] self.lent_at(i, id);
                assert(used.contains(i) && id == id_at(i));
            }
        }
    }

    /// Its one place.
    proof fn held_at(&self, i: int, id: u64)
        requires
            self.table_fits(),
            self.lent_is_sound(),
            self.lent_at(i, id),
        ensures
            self@.held.contains_key(id),
            self@.held[id] == (Held { pages: self.known(id)->0, write: true, secure: false, given: self.lent@[i]->0.given as nat }),
    {
        vstd::set_lib::lemma_int_range(0, MEMORIES as int);
        self.book();
        let j = choose|j: int| #[trigger] self.lent_at(j, id);
        assert(self.lent_at(j, id));
        assert(self.lent@[i] is Some && self.lent@[j] is Some);
    }

    /// The endpoint has the same as before, if its places are the same and the pages of these shares.
    proof fn holds_the_same(&self, before: Shares)
        requires
            before.table_fits() && before.lent_is_sound(),
            self.table_fits(),
            self.lent == before.lent,
            forall|i: int| 0 <= i < MEMORIES && #[trigger] self.lent@[i] is Some ==> self.known(self.lent@[i]->0.id) == before.known(self.lent@[i]->0.id),
        ensures
            self.lent_is_sound(),
            self@.held == before@.held,
    {
        assert forall|i: int| 0 <= i < MEMORIES implies (#[trigger] self.lent@[i] matches Some(l) ==> self.lent_fits(l)) by {
            assert(before.lent@[i] matches Some(l) ==> before.lent_fits(l));
        }
        self.book();
        before.book();
        assert forall|id: u64| #[trigger] self@.held.contains_key(id) == before@.held.contains_key(id) by {
            if before@.held.contains_key(id) {
                let i = choose|i: int| #[trigger] before.lent_at(i, id);
                assert(self.lent_at(i, id));
            }
            if self@.held.contains_key(id) {
                let i = choose|i: int| #[trigger] self.lent_at(i, id);
                assert(before.lent_at(i, id));
            }
        }
        assert forall|id: u64| #[trigger] self@.held.contains_key(id) implies self@.held[id] == before@.held[id] by {
            let i = choose|i: int| #[trigger] self.lent_at(i, id);
            assert(before.lent_at(i, id));
            self.held_at(i, id);
            before.held_at(i, id);
            assert(self.lent@[i] is Some);
        }
        assert(self@.held =~= before@.held);
    }

    /// Entry `o` was neither a finished share before nor is it one now.
    proof fn table_is_the_same(&self, before: Shares, o: int)
        requires
            before.table_fits() && before.lent_is_sound(),
            self.table_fits(),
            self.lent == before.lent,
            0 <= o < MEMORIES,
            before.table@[o] is None || before.is_part(o),
            self.table@[o] is None || self.is_part(o),
            forall|p: int| 0 <= p < MEMORIES && p != o ==> #[trigger] self.table@[p] == before.table@[p] && !before.is_part(p) && !self.is_part(p),
        ensures
            self.lent_is_sound(),
            self@.held == before@.held,
            self@.table == before@.table,
    {
        assert forall|id: u64| #[trigger] self.entry(id) == before.entry(id) by {
            if let Some(p) = place_of(id) {
                if p != o {
                    assert(self.table@[p] == before.table@[p]);
                }
            }
        }
        assert forall|id: u64| #[trigger] self.known(id) == before.known(id) by {
            assert(self.entry(id) == before.entry(id));
        }
        self.holds_the_same(before);
        self.book();
        before.book();
        assert(self@.table =~= before@.table) by {
            assert forall|id: u64| #![trigger self@.table.contains_key(id)] self@.table.contains_key(id) == before@.table.contains_key(id) && (self@.table.contains_key(id) ==> self@.table[id]
                == before@.table[id]) by {
                assert(self.entry(id) == before.entry(id));
            }
        }
    }

    /// Entry `o` was no finished share before, and now it is one.
    proof fn share_is_finished(&self, before: Shares, o: int)
        requires
            before.table_fits() && before.lent_is_sound(),
            self.table_fits(),
            self.lent == before.lent,
            0 <= o < MEMORIES,
            before.table@[o] is None || before.is_part(o),
            self.table@[o] is Some && self.part is None,
            forall|p: int| 0 <= p < MEMORIES && p != o ==> #[trigger] self.table@[p] == before.table@[p] && !before.is_part(p),
        ensures
            self.lent_is_sound(),
            self@.held == before@.held,
            ({
                let m = self.table@[o]->0;
                self@.table == before@.table.insert(m.cookie, m.pages) && !before@.table.contains_key(m.cookie) && place_of(m.cookie) == Some(o)
            }),
    {
        let m = self.table@[o]->0;
        assert(self.entry_fits(o, m));
        assert forall|id: u64| #[trigger] self.entry(id) == if id == m.cookie { Some(m) } else { before.entry(id) } by {
            if let Some(p) = place_of(id) {
                if p != o {
                    assert(self.table@[p] == before.table@[p]);
                }
            }
        }
        place_or_run(m.cookie);
        assert forall|i: int| 0 <= i < MEMORIES && #[trigger] self.lent@[i] is Some implies self.known(self.lent@[i]->0.id) == before.known(
            self.lent@[i]->0.id,
        ) by {
            let l = before.lent@[i]->0;
            assert(before.lent_fits(l));
            assert(self.entry(l.id) == if l.id == m.cookie { Some(m) } else { before.entry(l.id) });
            assert(before.entry(m.cookie) is None);
        }
        self.holds_the_same(before);
        self.book();
        before.book();
        assert(self@.table =~= before@.table.insert(m.cookie, m.pages)) by {
            assert forall|id: u64| #[trigger] self@.table.contains_key(id) == before@.table.insert(m.cookie, m.pages).contains_key(id) && (
            self@.table.contains_key(id) ==> self@.table[id] == before@.table.insert(m.cookie, m.pages)[id]) by {
                assert(self.entry(id) == if id == m.cookie { Some(m) } else { before.entry(id) });
            }
        }
    }

    pub const fn empty() -> (r: Self)
        ensures
            r.wf(),
            r@ == (Book { table: Map::empty(), part: None, held: Map::empty() }),
    {
        let r = Shares { table: Registry::empty(), part: None, lent: [None; MEMORIES], small: 0, listed: 0 };
        proof {
            r.book();
            assert forall|id: u64| !#[trigger] r.lent_at(0, id) && r.entry(id) is None by {}
            assert(r@.table =~= Map::empty());
            assert(r@.held =~= Map::empty());
        }
        r
    }

    /// Where the endpoint has this share.
    fn find_lent(&self, id: u64) -> (r: Option<usize>)
        requires
            self.table_fits(),
            self.lent_is_sound(),
        ensures
            match r {
                Some(i) => self.lent_at(i as int, id) && self@.held.contains_key(id),
                None => !self@.held.contains_key(id),
            },
    {
        let mut i: usize = 0;
        while i < MEMORIES
            invariant
                i <= MEMORIES,
                self.table_fits(),
                self.lent_is_sound(),
                forall|k: int| 0 <= k < i ==> !#[trigger] self.lent_at(k, id),
            decreases MEMORIES - i,
        {
            if let Some(l) = self.lent[i] {
                if l.id == id {
                    proof {
                        self.held_at(i as int, id);
                    }
                    return Some(i);
                }
            }
            assert(!self.lent_at(i as int, id));
            i += 1;
        }
        proof {
            self.book();
        }
        None
    }

    /// The entry of a finished share.
    fn find_entry(&self, id: u64) -> (r: Option<usize>)
        requires
            self.table_fits(),
        ensures
            match r {
                Some(o) => place_of(id) == Some(o as int) && o < MEMORIES && self.entry(id) is Some,
                None => self.entry(id) is None,
            },
    {
        let o = match read_place(id) {
            Some(o) => o,
            None => return None,
        };
        if let Some(p) = self.part {
            if p.place == o {
                return None;
            }
        }
        match self.table.names(o) {
            Some((cookie, _)) if cookie == id => Some(o),
            _ => None,
        }
    }

    pub fn drop_unfinished(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            keeps_promise(old(self), final(self)),
            final(self)@ == (Book { part: None, ..old(self)@ }),
            final(self).given() == old(self).given(),
            forall|pages: int| #[trigger] final(self).has_room(pages) == old(self).has_room(pages),
    {
        let ghost before = *self;
        if let Some(p) = self.part {
            assert(self.part_fits(p));
            self.table.forget(p.place);
            self.part = None;
            proof {
                assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] self.table@[o] matches Some(m) ==> self.entry_fits(o, m)) by {
                    assert(before.table@[o] matches Some(m) ==> before.entry_fits(o, m));
                }
                self.table_is_the_same(before, p.place as int);
            }
        }
    }

    /// One place for what the endpoint has is another one now, or is free, and all others are as before.
    proof fn one_place_changed(&self, before: Shares, i: int, id: u64)
        requires
            before.table_fits() && before.lent_is_sound(),
            self.lent_is_sound(),
            self.table == before.table && self.part == before.part && self.listed == before.listed,
            0 <= i < MEMORIES,
            forall|k: int| 0 <= k < MEMORIES && k != i ==> #[trigger] self.lent@[k] == before.lent@[k],
            self.lent@[i] matches Some(l) ==> l.id == id,
            match before.lent@[i] {
                Some(l) => l.id == id,
                None => !before@.held.contains_key(id),
            },
        ensures
            self.table_fits(),
            self@ == (Book {
                held: match self.lent@[i] {
                    Some(l) => before@.held.insert(
                        id,
                        Held { pages: before.known(id)->0, write: true, secure: false, given: l.given as nat },
                    ),
                    None => before@.held.remove(id),
                },
                ..before@
            }),
    {
        assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] self.table@[o] matches Some(m) ==> self.entry_fits(o, m)) by {
            assert(before.table@[o] matches Some(m) ==> before.entry_fits(o, m));
        }
        vstd::set_lib::lemma_int_range(0, MEMORIES as int);
        self.book();
        before.book();
        assert(self.finished_places() =~= before.finished_places());
        assert(self@.table =~= before@.table) by {
            assert forall|o: u64| #![trigger self@.table.contains_key(o)] self@.table.contains_key(o) == before@.table.contains_key(o) && (self@.table.contains_key(o) ==> self@.table[o]
                == before@.table[o]) by {
                assert(self.entry(o) == before.entry(o));
            }
        }
        assert forall|o: u64| #[trigger] self.known(o) == before.known(o) by {}
        let held = self@.held;
        assert(!before.lent_at(i, id) ==> forall|k: int| !#[trigger] before.lent_at(k, id));
        assert forall|o: u64| #![trigger held.contains_key(o)] #![trigger held[o]] o != id implies held.contains_key(o) == before@.held.contains_key(o) && (held.contains_key(o) ==> held[o]
            == before@.held[o]) by {
            if held.contains_key(o) {
                let k = choose|k: int| #[trigger] self.lent_at(k, o);
                assert(k != i && before.lent_at(k, o));
                self.held_at(k, o);
                before.held_at(k, o);
            }
            if before@.held.contains_key(o) {
                let k = choose|k: int| #[trigger] before.lent_at(k, o);
                assert(k != i && self.lent_at(k, o));
            }
        }
        if self.lent@[i] is Some {
            self.held_at(i, id);
            assert(held =~= before@.held.insert(id, held[id]));
        } else {
            assert forall|k: int| !#[trigger] self.lent_at(k, id) by {
                if self.lent_at(k, id) {
                    assert(before.lent_at(k, id));
                    assert(before.lent@[k] is Some && before.lent@[i] is Some);
                }
            }
            assert(held =~= before@.held.remove(id));
        }
    }

    /// `room` counts places.
    proof fn room_is_places(&self)
        requires
            self.table_fits(),
            self.lent_is_sound(),
        ensures
            self@.held.len() == self.used().len() <= MEMORIES,
            self@.held.len() < MEMORIES <==> exists|i: int| 0 <= i < MEMORIES && #[trigger] self.lent@[i] is None,
    {
        let used = self.used();
        let all = vstd::set_lib::set_int_range(0, MEMORIES as int);
        let id_at = |i: int| self.lent@[i]->0.id;
        let ids = used.map(id_at);
        vstd::set_lib::lemma_int_range(0, MEMORIES as int);
        assert forall|id: u64| #[trigger] ids.contains(id) <==> exists|i: int| used.contains(i) && id == id_at(i) by {
            used.lemma_map_contains(id_at, id);
        }
        assert forall|i: int| used.contains(i) implies ids.contains(#[trigger] id_at(i)) by {}
        assert(self@.held.dom() =~= ids);
        vstd::set_lib::lemma_map_size(used, ids, id_at);
        assert(used.subset_of(all));
        vstd::set_lib::lemma_len_subset(used, all);
        if used.len() == MEMORIES {
            vstd::set_lib::lemma_subset_equality(used, all);
            assert forall|i: int| 0 <= i < MEMORIES implies #[trigger] self.lent@[i] is Some by {
                assert(all.contains(i));
            }
        } else if forall|i: int| 0 <= i < MEMORIES ==> #[trigger] self.lent@[i] is Some {
            assert(used =~= all);
        }
    }

    /// The endpoint never has more than there are places.
    pub proof fn room_is_what_is_left(&self)
        requires
            self.wf(),
        ensures
            self@.held.len() <= MEMORIES,
            self@.held.len() + self.room() == MEMORIES,
    {
        self.room_is_places();
    }

    /// With no finished share there is room for each one that `head_of` allows, whatever was there before.
    pub proof fn empty_table_has_room(&self, pages: int)
        requires
            self.wf(),
            self@.table =~= Map::empty(),
            self.given().listed < LISTED,
            0 <= pages <= MOST_PAGES,
        ensures
            self.has_room(pages),
    {
        self.book();
        self.table.pieces_are_sound();
        assert forall|o: int| 0 <= o < self.pieces().len() implies #[trigger] self.pieces()[o] is None by {
            if !self.is_part(o) && self.table@[o] is Some {
                let id = self.table@[o]->0.cookie;
                assert(self.entry_fits(o, self.table@[o]->0));
                assert(self.entry(id) is Some);
                assert(self@.table.contains_key(id));
            }
            assert(self.table@[o] is None ==> self.table.pieces()[o] is None);
        }
        empty_registry_has_room(self.pieces(), pages);
    }

    /// Nothing but finished shares and small ranges. The one in the making is none, and what the endpoint has is one.
    pub proof fn what_can_be_retrieved(&self, id: u64)
        requires
            self.wf(),
        ensures
            match self.lends(id) {
                Some(pages) => {
                    ||| self@.table.contains_key(id) && pages == self@.table[id]
                    ||| exists|start: u64, n: nat|
                        start % PAGE == 0 && start < ADDRESSES && 1 <= n <= 1024 && pages == #[trigger] run(start, n)
                },
                None => !self@.held.contains_key(id),
            },
            self@.part matches Some(p) ==> self.lends(p.id) is None,
            self@.held.contains_key(id) ==> self@.held[id] == (Held { pages: self.lends(id)->0, write: true, secure: false, given: self@.held[id].given }),
    {
        self.book();
        if self@.held.contains_key(id) {
            let i = choose|i: int| #[trigger] self.lent_at(i, id);
            assert(self.lent_fits(self.lent@[i]->0));
            self.held_at(i, id);
        }
        if let Some(r) = run_of(id) {
            any_run_is_small(id);
            assert((r.page * PAGE) as u64 % PAGE == 0);
            assert(self.lends(id) == Some(run((r.page * PAGE) as u64, r.pages as nat)));
        }
        if let Some(p) = self.part {
            assert(self.part_fits(p));
            assert(self.entry_fits(p.place as int, self.table@[p.place as int]->0));
            place_or_run(p.id);
            assert(self.entry(p.id) is None);
        }
    }

    /// No name that has pages is 0 or NULL.
    pub proof fn names_are_no_zero(&self, id: u64)
        requires
            self.wf(),
            pages_of(self@, id) is Some,
        ensures
            id != 0 && id != u64::MAX,
    {
        self.book();
        place_or_run(id);
        assert(0u64 >> 62 == 0 && 0xffff_ffff_ffff_ffffu64 >> 62 == 3) by (bit_vector);
    }

    /// A free place for the endpoint.
    fn find_place(&self) -> (r: Option<usize>)
        requires
            self.table_fits(),
            self.lent_is_sound(),
        ensures
            match r {
                Some(i) => i < MEMORIES && self.lent@[i as int] is None && self@.held.len() < MEMORIES,
                None => self@.held.len() == MEMORIES,
            },
    {
        proof {
            self.room_is_places();
        }
        let mut i: usize = 0;
        while i < MEMORIES
            invariant
                i <= MEMORIES,
                self@.held.len() < MEMORIES <==> exists|i: int| 0 <= i < MEMORIES && #[trigger] self.lent@[i] is None,
                forall|k: int| 0 <= k < i ==> #[trigger] self.lent@[k] is Some,
            decreases MEMORIES - i,
        {
            if self.lent[i].is_none() {
                assert(self.lent@[i as int] is None);
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// A free entry of the table.
    fn find_free(&self) -> (r: Option<usize>)
        requires
            self.table_fits(),
            self.part is None,
        ensures
            match r {
                Some(o) => o < MEMORIES && self.table@[o as int] is None,
                None => forall|pages: int| pages > 1 ==> !#[trigger] self.has_room(pages),
            },
    {
        let mut o: usize = 0;
        while o < MEMORIES
            invariant
                o <= MEMORIES,
                self.table.wf(),
                forall|k: int| 0 <= k < o ==> #[trigger] self.table@[k] is Some,
            decreases MEMORIES - o,
        {
            if self.table.names(o).is_none() {
                return Some(o);
            }
            o += 1;
        }
        proof {
            self.table.pieces_are_sound();
            assert forall|k: int| 0 <= k < MEMORIES implies is_long(#[trigger] self.table.pieces()[k]) by {
                let m = self.table@[k]->0;
                assert(self.table@[k] is Some);
                assert(self.entry_fits(k, m));
            }
            all_long(self.table.pieces());
        }
        None
    }

    /// A new entry with the first `n` ranges of a list, which are good. Its number of pages is not 1, as such a share needs no record.
    fn enter(&mut self, words: &[u64; PAGE_WORDS], n: usize, have: u32, total: u32, sent: u32, left: u32, map: &RamMap) -> (r: Option<u64>)
        requires
            old(self).wf(),
            old(self)@.part is None,
            map.wf(),
            FIRST_RANGE + 2 * n <= PAGE_WORDS,
            are_good_ranges(words@.skip(FIRST_RANGE as int), n as int, map@),
            ranged(words@.skip(FIRST_RANGE as int), n as int).len() == have,
            have <= total && 1 < total <= MOST_PAGES,
            left % 16 == 0 && sent + left <= MOST_BYTES,
            left == 0 ==> have == total,
        ensures
            final(self).wf(),
            match r {
                None => final(self)@ == old(self)@ && final(self).given() == old(self).given() && !old(self).has_room(total as int),
                Some(id) => {
                    let pages = ranged(words@.skip(FIRST_RANGE as int), n as int);
                    &&& place_of(id) is Some && !old(self)@.table.contains_key(id)
                    &&& id / 1024 == old(self).given().listed
                    &&& final(self).given() == Given { listed: (old(self).given().listed + 1) as u64, ..old(self).given() }
                    &&& final(self)@ == if left == 0 {
                        Book { table: old(self)@.table.insert(id, pages), ..old(self)@ }
                    } else {
                        Book {
                            part: Some(
                                Part { id, pages, total: total as nat, ranges: (left / 16) as nat, left: left as nat, sent: sent as nat },
                            ),
                            ..old(self)@
                        }
                    }
                },
            },
    {
        let ghost before = *self;
        let ghost list = words@.skip(FIRST_RANGE as int);
        let ghost pages = ranged(list, n as int);
        if self.listed >= LISTED {
            return None;
        }
        let o = match self.find_free() {
            Some(o) => o,
            None => return None,
        };
        let id = self.listed * 1024 + o as u64 + 1;
        let size = total as u64 * PAGE;
        assert(page_count(0, size) == total);
        proof {
            listed_handle_says_where(self.listed, o as int);
            assert(id == listed_handle(self.listed, o as int));
            assert forall|k: int| 0 <= k < MEMORIES implies (#[trigger] self.table@[k] matches Some(m) ==> m.cookie != id) by {
                assert(self.table@[k] matches Some(m) ==> self.entry_fits(k, m));
            }
        }
        if !self.table.reserve(o, 0, id, 0, size) {
            assert(self@ == before@) by {
                self.table_is_the_same(before, o as int);
            }
            return None;
        }
        let ghost empty = Registered { cookie: id, handle: 0, offset: 0, size, pages: Seq::empty() };
        assert(self.table@[o as int] == Some(empty));
        let _good = self.table.take_ranges(o, words, FIRST_RANGE, n, map);
        proof {
            good_ranges_are_normal(list, n as int, map@);
            assert(_good);
            assert(self.table@[o as int]->0.pages =~= pages);
        }
        self.listed += 1;
        if left > 0 {
            self.part = Some(Working { id, place: o, have, total, left, sent });
        }
        proof {
            let m = self.table@[o as int]->0;
            assert(self.table@ =~= before.table@.update(o as int, Some(m)));
            assert forall|k: int| 0 <= k < MEMORIES implies (#[trigger] self.table@[k] matches Some(m) ==> self.entry_fits(k, m)) by {
                if k != o {
                    assert(self.table@[k] == before.table@[k]);
                    assert(before.table@[k] matches Some(m) ==> before.entry_fits(k, m));
                }
            }
            if left > 0 {
                self.table_is_the_same(before, o as int);
                before.book();
                assert(before.entry(id) is None);
            } else {
                self.share_is_finished(before, o as int);
            }
        }
        Some(id)
    }

    /// `words` is the kernel's copy of the first `here` bytes in the buffer of Linux. The rest of it is old and does not count.
    pub fn begin(&mut self, words: &[u64; PAGE_WORDS], total: u32, here: u32, map: &RamMap) -> (r: Shared)
        requires
            old(self).wf(),
            map.wf(),
        ensures
            final(self).wf(),
            keeps_promise(old(self), final(self)),
            begun(old(self)@, words@, total, here, map@, final(self)@, r),
            numbered(old(self).given(), final(self).given(), r),
            refused_only_if_full(old(self), words@, total, here, r),
    {
        self.drop_unfinished();
        let ghost before = *self;
        let ghost list = words@.skip(FIRST_RANGE as int);
        let refused = Shared::Refused { code: INVALID_PARAMETERS };
        let head = match read_head(words, total, here) {
            Some(head) => head,
            None => return refused,
        };
        let n = ((here - 80) / 16) as usize;
        let pages = match count_pages(words, FIRST_RANGE, n, head.pages as u64, map) {
            Some(pages) => pages as u32,
            None => return refused,
        };
        if here == total && pages != head.pages {
            return refused;
        }
        if head.ranges == 1 && pages <= 1024 {
            let start = words[FIRST_RANGE];
            assert(start == list[0] && pages == list[1]) by {
                reveal_with_fuel(ranged, 2);
                assert(is_good_range(list, 0, map@));
            }
            assert(map@.normal(run(list[0], list[1] as nat)[0])) by {
                assert(is_good_range(list, 0, map@));
            }
            let r = Run { page: start / PAGE, pages: pages as u64 };
            let id = make_handle(r, self.small);
            self.small = if self.small == u16::MAX { 0 } else { self.small + 1 };
            proof {
                handle_says_it_all(r, before.small);
                reveal_with_fuel(ranged, 2);
                assert(ranged(list, 1) =~= run((r.page * PAGE) as u64, r.pages as nat));
                self.only_counters_changed(before);
            }
            return Shared::Done { id };
        }
        match self.enter(words, n, pages, head.pages, here, total - here, map) {
            None => Shared::Refused { code: NO_MEMORY },
            Some(id) => {
                proof {
                    place_or_run(id);
                }
                if here == total {
                    Shared::Done { id }
                } else {
                    Shared::More { id, sent: here }
                }
            },
        }
    }

    /// Nothing but a counter has changed.
    proof fn only_counters_changed(&self, before: Shares)
        requires
            before.table_fits() && before.lent_is_sound(),
            self.table == before.table && self.part == before.part && self.lent == before.lent && self.listed == before.listed,
        ensures
            self.table_fits() && self.lent_is_sound(),
            self@ == before@,
    {
        assert forall|o: int| 0 <= o < MEMORIES implies (#[trigger] self.table@[o] matches Some(m) ==> self.entry_fits(o, m)) by {
            assert(before.table@[o] matches Some(m) ==> before.entry_fits(o, m));
        }
        assert forall|id: u64| #[trigger] self.known(id) == before.known(id) by {}
        self.holds_the_same(before);
        self.book();
        before.book();
        assert(self@.table =~= before@.table) by {
            assert forall|id: u64| #![trigger self@.table.contains_key(id)] self@.table.contains_key(id) == before@.table.contains_key(id) && (self@.table.contains_key(id) ==> self@.table[id]
                == before@.table[id]) by {
                assert(self.entry(id) == before.entry(id));
            }
        }
    }

    /// The next fragment.
    pub fn go_on(&mut self, id: u64, words: &[u64; PAGE_WORDS], here: u32, map: &RamMap) -> (r: Shared)
        requires
            old(self).wf(),
            map.wf(),
        ensures
            final(self).wf(),
            keeps_promise(old(self), final(self)),
            went_on(old(self)@, id, words@, here, map@, final(self)@, r),
            final(self).given() == old(self).given(),
    {
        let ghost before = *self;
        let p = match self.part {
            Some(p) if p.id == id => p,
            _ => return Shared::Refused { code: INVALID_PARAMETERS },
        };
        let ghost m = self.table@[p.place as int]->0;
        proof {
            assert(self.part_fits(p));
            assert(self.entry_fits(p.place as int, m));
            assert(words@.skip(0) =~= words@);
            place_or_run(id);
            self.book();
            assert(self.entry(id) is None);
        }
        let first = if p.left < PAGE as u32 { p.left } else { PAGE as u32 };
        if here == first {
            let n = (here / 16) as usize;
            if let Some(pages) = count_pages(words, 0, n, (p.total - p.have) as u64, map) {
                let have = p.have + pages as u32;
                let left = p.left - here;
                let sent = p.sent + here;
                if left > 0 || have == p.total {
                    let _good = self.table.take_ranges(p.place, words, 0, n, map);
                    proof {
                        good_ranges_are_normal(words@, n as int, map@);
                        assert(_good);
                    }
                    self.part = if left > 0 { Some(Working { have, left, sent, ..p }) } else { None };
                    proof {
                        let z = self.table@[p.place as int]->0;
                        assert(z == Registered { pages: m.pages + ranged(words@, n as int), ..m });
                        assert forall|k: int| 0 <= k < MEMORIES implies (#[trigger] self.table@[k] matches Some(m) ==> self.entry_fits(k, m)) by {
                            assert(before.table@[k] matches Some(m) ==> before.entry_fits(k, m));
                            if k != p.place {
                                assert(self.table@[k] == before.table@[k]);
                            }
                        }
                        if left > 0 {
                            self.table_is_the_same(before, p.place as int);
                        } else {
                            self.share_is_finished(before, p.place as int);
                        }
                    }
                    return if left > 0 { Shared::More { id, sent } } else { Shared::Done { id } };
                }
            }
        }
        self.drop_unfinished();
        Shared::Refused { code: INVALID_PARAMETERS }
    }

    /// Linux wants the memory back.
    pub fn reclaim(&mut self, id: u64) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            keeps_promise(old(self), final(self)),
            reclaimed(old(self)@, id, final(self)@, r),
            final(self).given() == old(self).given(),
            // What was given back can be shared again.
            r is Ok && old(self)@.table.contains_key(id) && old(self).given().listed < LISTED ==> final(self).has_room(
                old(self)@.table[id].len() as int,
            ),
    {
        let ghost before = *self;
        proof {
            self.book();
            place_or_run(id);
        }
        let small = read_handle(id).is_some();
        let entry = self.find_entry(id);
        if !small && entry.is_none() {
            return Err(INVALID_PARAMETERS);
        }
        if self.find_lent(id).is_some() {
            return Err(DENIED);
        }
        if let Some(o) = entry {
            let ghost m = self.table@[o as int]->0;
            assert(self.entry_fits(o as int, m));
            self.table.forget(o);
            proof {
                assert forall|k: int| 0 <= k < MEMORIES implies (#[trigger] self.table@[k] matches Some(m) ==> self.entry_fits(k, m)) by {
                    assert(before.table@[k] matches Some(m) ==> before.entry_fits(k, m));
                }
                assert(self.part matches Some(p) ==> before.part_fits(p));
                assert forall|i: u64| i != id implies #[trigger] self.entry(i) == before.entry(i) by {}
                assert forall|i: int| 0 <= i < MEMORIES && #[trigger] self.lent@[i] is Some implies self.known(self.lent@[i]->0.id) == before.known(
                    self.lent@[i]->0.id,
                ) by {
                    let l = self.lent@[i]->0;
                    assert(before.lent_at(i, l.id));
                    assert(before@.held.contains_key(l.id));
                }
                self.holds_the_same(before);
                self.book();
                assert(self@.table =~= before@.table.remove(id)) by {
                    assert forall|i: u64| #![trigger self@.table.contains_key(i)] self@.table.contains_key(i) == before@.table.remove(id).contains_key(i) && (self@.table.contains_key(i)
                        ==> self@.table[i] == before@.table.remove(id)[i]) by {
                        assert(i != id ==> self.entry(i) == before.entry(i));
                    }
                }
                before.table.pieces_are_sound();
                assert(before.table@[o as int] is Some);
                forgotten_piece_is_free(before.table.pieces(), o as int, m.pages.len() as int);
                if let Some(p) = self.part {
                    room_grows(self.table.pieces(), p.place as int, m.pages.len() as int);
                }
            }
        } else {
            assert(self@.table.remove(id) =~= self@.table);
        }
        Ok(())
    }
}

/// So a place among them all is enough.
proof fn all_long(pieces: Pieces)
    requires
        forall|o: int| 0 <= o < pieces.len() ==> is_long(#[trigger] pieces[o]),
    ensures
        longs(pieces) == pieces.len(),
    decreases pieces.len(),
{
    if pieces.len() > 0 {
        assert(is_long(pieces[pieces.len() - 1]));
        assert forall|o: int| 0 <= o < pieces.drop_last().len() implies is_long(#[trigger] pieces.drop_last()[o]) by {
            assert(is_long(pieces[o]));
        }
        all_long(pieces.drop_last());
    }
}

proof fn good_ranges_are_normal(w: Seq<u64>, n: int, ram: Ram)
    requires
        are_good_ranges(w, n, ram),
    ensures
        forall|i: int| 0 <= i < ranged(w, n).len() ==> ram.normal(#[trigger] ranged(w, n)[i]),
    decreases n,
{
    if n > 0 {
        good_ranges_are_normal(w, n - 1, ram);
        assert(is_good_range(w, n - 1, ram));
        let before = ranged(w, n - 1);
        let last = run(w[2 * n - 2], w[2 * n - 1] as nat);
        assert(w[2 * (n - 1)] == w[2 * n - 2] && w[2 * (n - 1) + 1] == w[2 * n - 1]);
        assert forall|i: int| 0 <= i < ranged(w, n).len() implies ram.normal(#[trigger] ranged(w, n)[i]) by {
            if i < before.len() {
                assert(ranged(w, n)[i] == before[i]);
            } else {
                assert(ranged(w, n)[i] == last[i - before.len()]);
            }
        }
    }
}

/// The ranges depend on their own words only.
proof fn same_ranges(w: Seq<u64>, v: Seq<u64>, n: int)
    requires
        forall|i: int| 0 <= i < 2 * n ==> w[i] == v[i],
    ensures
        ranged(w, n) == ranged(v, n),
    decreases n,
{
    if n > 0 {
        same_ranges(w, v, n - 1);
    }
}

/// There is "no memory" only for a share that needs a record and has no place in the table.
pub open spec fn refused_only_if_full(a: &Shares, w: Seq<u64>, total: u32, here: u32, r: Shared) -> bool {
    r == (Shared::Refused { code: NO_MEMORY }) ==> (head_of(w, total, here) matches Some(h) && !a.has_room(h.pages as int) && (h.ranges > 1 || h.pages > 1024))
}

impl Manager for Shares {
    type Rest = (Book, Given);

    closed spec fn wf(&self) -> bool {
        self.table_fits() && self.lent_is_sound()
    }

    open spec fn held(&self, id: u64) -> Option<Held> {
        if self@.held.contains_key(id) {
            Some(self@.held[id])
        } else {
            None
        }
    }

    /// All but what the endpoint has, and the counters.
    open spec fn rest(&self) -> (Book, Given) {
        (Book { held: Map::empty(), ..self@ }, self.given())
    }

    open spec fn is_sure(&self) -> bool {
        true
    }

    open spec fn lends(&self, id: u64) -> Option<Seq<u64>> {
        pages_of(self@, id)
    }

    open spec fn room(&self) -> nat {
        (MEMORIES - self@.held.len()) as nat
    }

    fn retrieve(&mut self, id: u64) -> (r: Option<Offer>)
        ensures
            r is Some <==> old(self).lends(id) is Some && old(self).room() > 0,
            final(self)@ == if r is Some {
                Book {
                    held: old(self)@.held.insert(id, Held { pages: old(self).lends(id)->0, write: true, secure: false, given: 0 }),
                    ..old(self)@
                }
            } else {
                old(self)@
            },
            final(self).given() == old(self).given(),
    {
        let ghost before = *self;
        proof {
            self.book();
        }
        let pages = match read_handle(id) {
            Some(r) => r.pages,
            None => match self.find_entry(id) {
                Some(o) => {
                    assert(self.entry_fits(o as int, self.table@[o as int]->0));
                    let (_, _, size) = self.table.about(o);
                    proof {
                        self.table.registry_is_sound();
                    }
                    size / PAGE
                },
                None => return None,
            },
        };
        let i = match self.find_place() {
            Some(i) => i,
            None => return None,
        };
        self.lent[i] = Some(Lent { id, pages, given: 0 });
        proof {
            self.lent_still_sound(before, i as int, id);
            self.one_place_changed(before, i as int, id);
        }
        Some(Offer { pages, write: true, secure: false })
    }

    fn more(&mut self, id: u64, into: &mut [u64; PAGE_WORDS]) -> (r: Option<usize>)
        ensures
            r is Some && final(self)@ == (Book { held: final(self)@.held, ..old(self)@ }),
            final(self).given() == old(self).given(),
    {
        let ghost before = *self;
        proof {
            self.book();
        }
        let i = match self.find_lent(id) {
            Some(i) => i,
            None => return None,
        };
        let l = match self.lent[i] {
            Some(l) => l,
            None => return None,
        };
        proof {
            self.held_at(i as int, id);
            assert(self.lent_fits(l));
        }
        let ghost pages = self.known(id)->0;
        let left = l.pages - l.given;
        let (n, given) = match read_handle(id) {
            Some(r) => {
                into[0] = (r.page + l.given) * PAGE;
                into[1] = left;
                proof {
                    reveal_with_fuel(ranged, 2);
                    assert(ranged(into@, 1) =~= pages.subrange(l.given as int, l.pages as int));
                }
                (1, l.pages)
            },
            None => {
                let o = match self.find_entry(id) {
                    Some(o) => o,
                    None => return None,
                };
                let n = if left < PAGE_WORDS as u64 / 2 { left as usize } else { PAGE_WORDS / 2 };
                let mut k: usize = 0;
                while k < n
                    invariant
                        k <= n <= PAGE_WORDS / 2,
                        n <= left && l.given + left == l.pages,
                        *self == before,
                        self.table.wf(),
                        o < MEMORIES && self.table@[o as int] is Some && self.table@[o as int]->0.pages == pages,
                        pages.len() == l.pages,
                        ranged(into@, k as int) == pages.subrange(l.given as int, l.given + k),
                    decreases n - k,
                {
                    let ghost old_words = into@;
                    into[2 * k] = self.table.page(o, l.given + k as u64);
                    into[2 * k + 1] = 1;
                    proof {
                        same_ranges(into@, old_words, k as int);
                        assert(ranged(into@, k + 1) =~= pages.subrange(l.given as int, l.given + k + 1));
                    }
                    k += 1;
                }
                (n, l.given + n as u64)
            },
        };
        self.lent[i] = Some(Lent { given, ..l });
        proof {
            self.lent_still_sound(before, i as int, id);
            self.one_place_changed(before, i as int, id);
        }
        Some(n)
    }

    fn relinquish(&mut self, id: u64)
        ensures
            final(self)@ == (Book { held: old(self)@.held.remove(id), ..old(self)@ }),
            final(self).given() == old(self).given(),
    {
        let ghost before = *self;
        if let Some(i) = self.find_lent(id) {
            self.lent[i] = None;
            proof {
                self.lent_still_sound(before, i as int, id);
                self.one_place_changed(before, i as int, id);
                vstd::set_lib::lemma_len_subset(self@.held.dom(), before@.held.dom());
                before.room_is_places();
            }
        }
    }
}

impl Shares {
    /// Whatever fits may take a place that was free, or that of the same share.
    proof fn lent_still_sound(&self, before: Shares, i: int, id: u64)
        requires
            before.table_fits() && before.lent_is_sound(),
            self.table == before.table && self.part == before.part,
            0 <= i < MEMORIES,
            forall|k: int| 0 <= k < MEMORIES && k != i ==> #[trigger] self.lent@[k] == before.lent@[k],
            self.lent@[i] matches Some(l) ==> l.id == id && before.lent_fits(l),
            match before.lent@[i] {
                Some(l) => l.id == id,
                None => !before@.held.contains_key(id),
            },
        ensures
            self.lent_is_sound(),
    {
        before.book();
        assert forall|k: int| 0 <= k < MEMORIES implies (#[trigger] self.lent@[k] matches Some(l) ==> self.lent_fits(l)) by {
            if k != i {
                assert(self.lent@[k] == before.lent@[k]);
                assert(before.lent@[k] matches Some(l) ==> before.lent_fits(l));
            }
            assert(self.lent@[k] matches Some(l) ==> self.known(l.id) == before.known(l.id));
        }
        assert forall|k: int| 0 <= k < MEMORIES && k != i implies (#[trigger] self.lent@[k] matches Some(l) ==> l.id != id) by {
            assert(self.lent@[k] == before.lent@[k]);
            if before.lent_at(k, id) {
                assert(before.lent@[k] is Some);
                assert(before.lent@[i] is Some);
            }
        }
    }
}

/// One fragment: our copy, the book before and after it, and the answer.
pub ghost struct Sent {
    pub words: Seq<u64>,
    pub here: u32,
    pub before: Book,
    pub after: Book,
    pub answer: Shared,
}

/// The fragments of one share. Whatever else happened between two of them did not touch it.
pub open spec fn are_sent(s: Seq<Sent>, total: u32, ram: Ram) -> bool {
    &&& s.len() > 0
    &&& begun(s[0].before, s[0].words, total, s[0].here, ram, s[0].after, s[0].answer)
    &&& forall|i: int| 0 < i < s.len() ==> #[trigger] continues(s, i, ram)
}

pub open spec fn continues(s: Seq<Sent>, i: int, ram: Ram) -> bool {
    &&& s[i].before.part == s[i - 1].after.part
    &&& s[i - 1].answer matches Shared::More { id, .. } && went_on(s[i].before, id, s[i].words, s[i].here, ram, s[i].after, s[i].answer)
}

pub open spec fn bytes_sent(s: Seq<Sent>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { bytes_sent(s, n - 1) + s[n - 1].here }
}

/// The pages of the ranges in the first `n` copies, in order.
pub open spec fn pages_sent(s: Seq<Sent>, n: int) -> Seq<u64>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        pages_sent(s, n - 1) + ranges_of(s, n - 1)
    }
}

pub open spec fn ranges_of(s: Seq<Sent>, i: int) -> Seq<u64> {
    if i == 0 { ranged(s[0].words.skip(FIRST_RANGE as int), (s[0].here - 80) / 16) } else { ranged(s[i].words, s[i].here as int / 16) }
}

pub open spec fn good_ranges_of(s: Seq<Sent>, i: int, ram: Ram) -> bool {
    if i == 0 {
        are_good_ranges(s[0].words.skip(FIRST_RANGE as int), (s[0].here - 80) / 16, ram)
    } else {
        are_good_ranges(s[i].words, s[i].here as int / 16, ram)
    }
}

/// What the share is after `n` fragments.
proof fn after_fragments(s: Seq<Sent>, total: u32, ram: Ram, n: int)
    requires
        are_sent(s, total, ram),
        1 <= n <= s.len(),
    ensures
        forall|i: int| 0 <= i < pages_sent(s, n).len() && !(s[n - 1].answer is Refused) ==> ram.normal(#[trigger] pages_sent(s, n)[i]),
        match s[n - 1].answer {
            Shared::Done { id } => {
                &&& bytes_sent(s, n) == total && pages_of(s[n - 1].after, id) == Some(pages_sent(s, n))
                &&& head_of(s[0].words, total, s[0].here) matches Some(h) && pages_sent(s, n).len() == h.pages
            },
            Shared::More { id, sent } => {
                &&& pages_of(s[n - 1].after, id) is None && 0 < bytes_sent(s, n) == sent < total
                &&& s[n - 1].after.part matches Some(p) && p.id == id && p.pages == pages_sent(s, n) && p.left == total - bytes_sent(s, n) && p.sent == sent
                &&& head_of(s[0].words, total, s[0].here) matches Some(h) && s[n - 1].after.part->0.total == h.pages
            },
            Shared::Refused { .. } => true,
        },
    decreases n,
{
    assert(pages_sent(s, 0) + ranges_of(s, 0) =~= ranges_of(s, 0));
    reveal_with_fuel(pages_sent, 2);
    reveal_with_fuel(bytes_sent, 2);
    if n > 1 {
        after_fragments(s, total, ram, n - 1);
        assert(continues(s, n - 1, ram));
    }
    match s[n - 1].answer {
        Shared::Done { id } | Shared::More { id, .. } => {
            place_or_run(id);
            if n == 1 {
                good_ranges_are_normal(s[0].words.skip(FIRST_RANGE as int), (s[0].here - 80) / 16, ram);
            } else {
                good_ranges_are_normal(s[n - 1].words, s[n - 1].here as int / 16, ram);
            }
            let before = pages_sent(s, n - 1);
            assert forall|i: int| 0 <= i < pages_sent(s, n).len() implies ram.normal(#[trigger] pages_sent(s, n)[i]) by {
                if i < before.len() {
                    assert(pages_sent(s, n)[i] == before[i]);
                } else {
                    assert(pages_sent(s, n)[i] == ranges_of(s, n - 1)[i - before.len()]);
                }
            }
        },
        Shared::Refused { .. } => {},
    }
}

/// A share has the pages of the ranges in our copies, in order, all of them normal memory, and as many as Linux said. Before
/// the last fragment there is no such share.
pub proof fn listed_share_is_what_was_sent(s: Seq<Sent>, total: u32, ram: Ram)
    requires
        are_sent(s, total, ram),
    ensures
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i].answer matches Shared::More { id, .. } ==> pages_of(s[i].after, id) is None),
        forall|i: int| 0 <= i < s.len() - 1 ==> #[trigger] s[i].answer is More,
        s.last().answer matches Shared::Done { id } ==> {
            let pages = pages_sent(s, s.len() as int);
            &&& pages_of(s.last().after, id) == Some(pages) && bytes_sent(s, s.len() as int) == total
            &&& head_of(s[0].words, total, s[0].here) matches Some(h) && pages.len() == h.pages
            &&& forall|i: int| 0 <= i < pages.len() ==> ram.normal(#[trigger] pages[i])
        },
{
    assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i].answer matches Shared::More { id, .. } ==> pages_of(s[i].after, id) is None) by {
        after_fragments(s, total, ram, i + 1);
    }
    assert forall|i: int| 0 <= i < s.len() - 1 implies #[trigger] s[i].answer is More by {
        assert(continues(s, i + 1, ram));
    }
    after_fragments(s, total, ram, s.len() as int);
}

/// The head says one range of at most 1024 pages, and the range is good and has as many. `w` can be only what was copied.
pub open spec fn is_one_good_range(w: Seq<u64>, total: u32, ram: Ram) -> bool {
    &&& head_of(w, total, total) matches Some(h) && h.ranges == 1 && h.pages <= 1024 && w[FIRST_RANGE + 1] == h.pages
    &&& is_good_range(w.skip(FIRST_RANGE as int), 0, ram)
}

/// `theorems::one_range_always_succeeds` says this of a call.
pub proof fn one_range_needs_no_room(a: &Shares, w: Seq<u64>, total: u32, ram: Ram, z: Book, r: Shared)
    requires
        begun(a@, w, total, total, ram, z, r),
        refused_only_if_full(a, w, total, total, r),
        is_one_good_range(w, total, ram),
        w.len() == total / 8,
    ensures
        r matches Shared::Done { id } && pages_of(z, id) == Some(run(w[FIRST_RANGE as int], w[FIRST_RANGE + 1] as nat)),
        z.table == a@.table,
{
    let list = w.skip(FIRST_RANGE as int);
    reveal_with_fuel(ranged, 2);
    assert(ranged(list, 1) =~= run(w[FIRST_RANGE as int], w[FIRST_RANGE + 1] as nat));
}

/// `begun` and `went_on` look at nothing behind the `here` bytes that were copied.
pub proof fn only_copied_words_begin(a: Book, w: Seq<u64>, total: u32, here: u32, ram: Ram, z: Book, r: Shared)
    requires
        w.len() == PAGE_WORDS && here <= PAGE,
    ensures
        begun(a, w.take(here as int / 8), total, here, ram, z, r) == begun(a, w, total, here, ram, z, r),
        head_of(w.take(here as int / 8), total, here) == head_of(w, total, here),
{
    let v = w.take(here as int / 8);
    if here >= 80 {
        assert(v.take(8) =~= w.take(8));
        assert(v[8] == w[8] && v[9] == w[9]);
        same_good_ranges(v.skip(FIRST_RANGE as int), w.skip(FIRST_RANGE as int), (here - 80) / 16, ram);
    }
}

pub proof fn only_copied_words_go_on(a: Book, id: u64, w: Seq<u64>, here: u32, ram: Ram, z: Book, r: Shared)
    requires
        w.len() == PAGE_WORDS && here <= PAGE,
    ensures
        went_on(a, id, w.take(here as int / 8), here, ram, z, r) == went_on(a, id, w, here, ram, z, r),
{
    same_good_ranges(w.take(here as int / 8), w, here as int / 16, ram);
}

proof fn same_good_ranges(v: Seq<u64>, w: Seq<u64>, n: int, ram: Ram)
    requires
        forall|i: int| 0 <= i < 2 * n ==> v[i] == w[i],
    ensures
        ranged(v, n) == ranged(w, n),
        are_good_ranges(v, n, ram) == are_good_ranges(w, n, ram),
{
    same_ranges(v, w, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] is_good_range(v, i, ram) == is_good_range(w, i, ram) by {
        assert(v[2 * i] == w[2 * i] && v[2 * i + 1] == w[2 * i + 1]);
    }
    if are_good_ranges(v, n, ram) {
        assert forall|i: int| 0 <= i < n implies #[trigger] is_good_range(w, i, ram) by {
            assert(is_good_range(v, i, ram));
        }
    }
}

/// If Linux sends good fragments, none is refused, and the last one finishes the share. What `begin` ensures counts for the
/// first one: `room` or no need of it. `theorems::good_share_succeeds` says this of calls.
pub proof fn fragments_succeed(a: &Shares, s: Seq<Sent>, total: u32, ram: Ram)
    requires
        are_sent(s, total, ram),
        s[0].before == a@ && refused_only_if_full(a, s[0].words, total, s[0].here, s[0].answer),
        head_of(s[0].words, total, s[0].here) matches Some(h) && (a.has_room(h.pages as int) || h.ranges == 1 && h.pages <= 1024) && ({
            let pages = pages_sent(s, s.len() as int).len();
            pages <= h.pages && (bytes_sent(s, s.len() as int) == total ==> pages == h.pages)
        }),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] good_ranges_of(s, i, ram),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i].here == first_part((total - bytes_sent(s, i)) as u32),
    ensures
        s.last().answer is Done <==> bytes_sent(s, s.len() as int) == total,
        s.last().answer is More <==> bytes_sent(s, s.len() as int) < total,
{
    let n = s.len() as int;
    assert(good_ranges_of(s, n - 1, ram));
    assert(s[n - 1].here == first_part((total - bytes_sent(s, n - 1)) as u32));
    after_fragments(s, total, ram, n);
    assert(bytes_sent(s, n) == bytes_sent(s, n - 1) + s[n - 1].here);
    assert(pages_sent(s, n) == pages_sent(s, n - 1) + ranges_of(s, n - 1));
    if n > 1 {
        after_fragments(s, total, ram, n - 1);
        assert(continues(s, n - 1, ram));
    } else {
        reveal_with_fuel(pages_sent, 2);
        reveal_with_fuel(bytes_sent, 2);
        assert(pages_sent(s, 1) =~= ranges_of(s, 0));
    }
}

} // verus!
