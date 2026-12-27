//! Memory that Linux registered: from its cookie to our handle and to the pages.
//!
//! An entry has the index of its object in the core's table, so there is no second index to keep in step.
use crate::config::*;
#[cfg(verus_only)]
use crate::ram::Ram;
use crate::ram::RamMap;
use vstd::prelude::*;

verus! {

pub ghost struct Registered {
    /// Chosen by Linux, never 0.
    pub cookie: u64,
    /// The core's name for the object.
    pub handle: u32,
    /// The first byte, counted from the start of the first page.
    pub offset: u64,
    /// In bytes, as Linux said.
    pub size: u64,
    /// Those that we have so far.
    pub pages: Seq<u64>,
}

pub open spec fn page_count(offset: u64, size: u64) -> int {
    (offset + size + PAGE - 1) / (PAGE as int)
}

pub open spec fn good_range(offset: u64, size: u64) -> bool {
    offset < PAGE && size > 0 && page_count(offset, size) <= POOL_PAGES
}

/// Where a message lies.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub struct Place {
    pub page: u64,
    /// In bytes, a multiple of 8.
    pub offset: usize,
    /// Bytes from there to the end of the page or of the memory.
    pub room: usize,
}

impl Registered {
    pub open spec fn complete(self) -> bool {
        self.pages.len() == page_count(self.offset, self.size)
    }

    /// A message at byte `at` of this memory. None if not even its header fits, or if it is not aligned.
    /// A message that crosses into another page has less room than it needs, and is refused for that.
    pub open spec fn place(self, at: u32) -> Option<Place> {
        let from = self.offset + at;
        let to_page_end = PAGE - from % (PAGE as int);
        let room = if self.size - at < to_page_end { self.size - at } else { to_page_end };
        if from % 8 == 0 && room >= 32 {
            Some(
                Place {
                    page: self.pages[from / (PAGE as int)],
                    offset: (from % (PAGE as int)) as usize,
                    room: room as usize,
                },
            )
        } else {
            None
        }
    }
}

/// What a page of a page list led to.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum ListStep {
    /// The next page of the list. It may be any number.
    More { next: u64 },
    Done,
    /// One of the pages that it names is not normal memory.
    Bad,
}

/// How many entries of this page of the list count. The last one is the address of the next page, and
/// has no meaning if no more pages are needed.
pub open spec fn entries(m: Registered) -> int {
    let missing = page_count(m.offset, m.size) - m.pages.len();
    if missing < PAGE_WORDS - 1 { missing } else { PAGE_WORDS - 1 }
}

/// The part of the pool that belongs to an entry, in pages.
pub ghost struct Piece {
    pub first: int,
    pub len: int,
}

pub type Pieces = Seq<Option<Piece>>;

/// `len` pages from `first` on belong to no entry.
pub open spec fn free_at(pieces: Pieces, first: int, len: int) -> bool {
    &&& 0 <= first
    &&& first + len <= POOL_PAGES
    &&& forall|o: int| 0 <= o < pieces.len() ==> (#[trigger] pieces[o] matches Some(p) ==> first + len <= p.first || p.first + p.len
        <= first)
}

/// Whether `len` more pages find a place. The pool can be in pieces, so this is more than a sum.
pub open spec fn room_for(pieces: Pieces, len: int) -> bool {
    exists|first: int| free_at(pieces, first, len)
}

#[derive(Clone, Copy)]
struct Entry {
    cookie: u64,
    handle: u32,
    offset: u64,
    size: u64,
    /// The piece of the pool.
    first: usize,
    total: usize,
    /// So many pages of it are filled.
    have: usize,
}

pub struct Registry {
    entries: [Option<Entry>; MEMORIES],
    /// The addresses of the pages. Each entry has a piece of it.
    pool: [u64; POOL_PAGES],
}

impl View for Registry {
    type V = Seq<Option<Registered>>;

    closed spec fn view(&self) -> Seq<Option<Registered>> {
        Seq::new(MEMORIES as nat, |o: int| self.at(o))
    }
}

/// What is true of all entries.
pub open spec fn entries_are_sound(all: Seq<Option<Registered>>) -> bool {
    &&& all.len() == MEMORIES
    &&& forall|o: int| 0 <= o < all.len() ==> (#[trigger] all[o] matches Some(m) ==> {
        &&& m.cookie != 0
        &&& good_range(m.offset, m.size)
        &&& m.pages.len() <= page_count(m.offset, m.size)
    })
    &&& forall|o: int, p: int|
        0 <= o < p < all.len() && #[trigger] all[o] is Some && #[trigger] all[p] is Some ==> all[o]->Some_0.cookie
            != all[p]->Some_0.cookie
}

/// Whatever Linux names in a page list, only normal memory gets into a registration. `machine` keeps this
/// true, and has it from what `take_list` ensures.
pub open spec fn pages_are_normal(all: Seq<Option<Registered>>, ram: Ram) -> bool {
    forall|o: int, i: int|
        0 <= o < all.len() && all[o] is Some && 0 <= i < all[o]->Some_0.pages.len() ==> ram.normal(
            #[trigger] all[o]->Some_0.pages[i],
        )
}

/// The entry with this cookie.
pub open spec fn has_cookie(all: Seq<Option<Registered>>, o: int, cookie: u64) -> bool {
    0 <= o < all.len() && (all[o] matches Some(m) && m.cookie == cookie)
}

pub open spec fn named(all: Seq<Option<Registered>>, cookie: u64) -> Option<int> {
    if exists|o: int| has_cookie(all, o, cookie) {
        Some(choose|o: int| has_cookie(all, o, cookie))
    } else {
        None
    }
}

/// There is no second one.
pub proof fn cookie_names_one(all: Seq<Option<Registered>>, o: int, cookie: u64)
    requires
        entries_are_sound(all),
        has_cookie(all, o, cookie),
    ensures
        named(all, cookie) == Some(o),
{
    let p = choose|p: int| has_cookie(all, p, cookie);
    assert(has_cookie(all, p, cookie));
    if p < o {
        assert(all[p] is Some && all[o] is Some);
    } else if o < p {
        assert(all[o] is Some && all[p] is Some);
    }
}

/// An empty registry takes everything that `good_range` allows.
pub proof fn empty_registry_has_room(pieces: Pieces, len: int)
    requires
        forall|o: int| 0 <= o < pieces.len() ==> #[trigger] pieces[o] is None,
        0 <= len <= POOL_PAGES,
    ensures
        room_for(pieces, len),
{
    assert(free_at(pieces, 0, len));
}

/// No two entries share a place in the pool.
pub open spec fn pieces_are_apart(pieces: Pieces) -> bool {
    forall|a: int, b: int|
        0 <= a < pieces.len() && 0 <= b < pieces.len() && a != b ==> (#[trigger] pieces[a] matches Some(p) ==> (
        #[trigger] pieces[b] matches Some(q) ==> p.first + p.len <= q.first || q.first + q.len <= p.first))
}

/// What was there once is there again after the entry is gone, whatever else is registered.
pub proof fn forgotten_piece_is_free(pieces: Pieces, o: int, len: int)
    requires
        0 <= o < pieces.len(),
        pieces[o] matches Some(p) && 0 <= len <= p.len && 0 <= p.first && p.first + p.len <= POOL_PAGES,
        pieces_are_apart(pieces),
    ensures
        room_for(pieces.update(o, None), len),
{
    let p = pieces[o]->Some_0;
    let after = pieces.update(o, None);
    assert forall|b: int| 0 <= b < after.len() implies (#[trigger] after[b] matches Some(q) ==> p.first + len <= q.first
        || q.first + q.len <= p.first) by {
        if b != o {
            assert(after[b] == pieces[b]);
            assert(pieces[o] is Some);
        }
    }
    assert(free_at(after, p.first, len));
}

impl Entry {
    spec fn piece(self) -> Piece {
        Piece { first: self.first as int, len: self.total as int }
    }

    spec fn fits(self) -> bool {
        &&& self.cookie != 0
        &&& good_range(self.offset, self.size)
        &&& self.total == page_count(self.offset, self.size)
        &&& self.have <= self.total
        &&& self.first + self.total <= POOL_PAGES
    }

    spec fn with(self, pool: Seq<u64>) -> Registered {
        Registered {
            cookie: self.cookie,
            handle: self.handle,
            offset: self.offset,
            size: self.size,
            pages: pool.subrange(self.first as int, self.first + self.have),
        }
    }
}

impl Registry {
    spec fn at(&self, o: int) -> Option<Registered> {
        match self.entries@[o] {
            Some(e) => Some(e.with(self.pool@)),
            None => None,
        }
    }

    /// Which part of the pool belongs to whom.
    pub closed spec fn pieces(&self) -> Pieces {
        Seq::new(
            MEMORIES as nat,
            |o: int|
                match self.entries@[o] {
                    Some(e) => Some(e.piece()),
                    None => None,
                },
        )
    }

    pub closed spec fn wf(&self) -> bool {
        &&& forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] self.entries@[o] matches Some(e) ==> e.fits())
        &&& forall|o: int, p: int|
            0 <= o < MEMORIES && 0 <= p < MEMORIES && o != p ==> (#[trigger] self.entries@[o] matches Some(e) ==> (
            #[trigger] self.entries@[p] matches Some(f) ==> {
                &&& e.cookie != f.cookie
                &&& e.first + e.total <= f.first || f.first + f.total <= e.first
            }))
    }

    /// Above all, a cookie names one registration.
    pub proof fn registry_is_sound(&self)
        requires
            self.wf(),
        ensures
            entries_are_sound(self@),
    {
        assert forall|o: int| 0 <= o < MEMORIES implies #[trigger] self@[o] == self.at(o) by {}
        assert forall|o: int| 0 <= o < MEMORIES && #[trigger] self@[o] is Some implies self.entries@[o] is Some by {}
        assert forall|o: int, p: int|
            0 <= o < p < self@.len() && #[trigger] self@[o] is Some && #[trigger] self@[p] is Some implies self@[o]->Some_0.cookie
            != self@[p]->Some_0.cookie by {
            assert(self.entries@[o] is Some && self.entries@[p] is Some);
        }
    }

    /// The pieces lie in the pool, and none overlaps another.
    pub proof fn pieces_are_sound(&self)
        requires
            self.wf(),
        ensures
            self.pieces().len() == MEMORIES,
            forall|o: int| 0 <= o < MEMORIES ==> match #[trigger] self@[o] {
                Some(m) => self.pieces()[o] matches Some(p) && p.len == page_count(m.offset, m.size) && 0 <= p.first && p.first
                    + p.len <= POOL_PAGES,
                None => self.pieces()[o] is None,
            },
            pieces_are_apart(self.pieces()),
    {
        assert forall|a: int, b: int| 0 <= a < MEMORIES && 0 <= b < MEMORIES && a != b implies (#[trigger] self.pieces()[a] matches Some(p) ==> (
            #[trigger] self.pieces()[b] matches Some(q) ==> p.first + p.len <= q.first || q.first + q.len <= p.first)) by {
            assert(self.entries@[a] is Some && self.entries@[b] is Some ==> self.entries@[a]->Some_0.fits());
        }
    }

    pub open spec fn has_room(&self, pages: int) -> bool {
        room_for(self.pieces(), pages)
    }

    pub const fn empty() -> (r: Self)
        ensures
            r.wf(),
            r@ == Seq::new(MEMORIES as nat, |o: int| None::<Registered>),
            r.pieces() == Seq::new(MEMORIES as nat, |o: int| None::<Piece>),
    {
        let r = Registry { entries: [None; MEMORIES], pool: [0; POOL_PAGES] };
        assert(r@ =~= Seq::new(MEMORIES as nat, |o: int| None::<Registered>));
        assert(r.pieces() =~= Seq::new(MEMORIES as nat, |o: int| None::<Piece>));
        r
    }

    /// The object and handle of the memory with this cookie.
    pub fn find(&self, cookie: u64) -> (r: Option<(usize, u32)>)
        requires
            self.wf(),
        ensures
            match r {
                Some((o, handle)) => {
                    &&& o < MEMORIES
                    &&& self@[o as int] matches Some(m)
                    &&& m.cookie == cookie
                    &&& m.handle == handle
                },
                None => forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] self@[o] matches Some(m) ==> m.cookie != cookie),
            },
    {
        let mut o: usize = 0;
        while o < MEMORIES
            invariant
                0 <= o <= MEMORIES,
                forall|k: int| 0 <= k < o ==> (#[trigger] self@[k] matches Some(m) ==> m.cookie != cookie),
            decreases MEMORIES - o,
        {
            assert(self@[o as int] == self.at(o as int));
            if let Some(e) = self.entries[o] {
                if e.cookie == cookie {
                    return Some((o, e.handle));
                }
            }
            o += 1;
        }
        None
    }

    /// The end of a piece that overlaps this one.
    fn overlap(&self, first: usize, total: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            first + total <= POOL_PAGES,
        ensures
            match r {
                Some(end) => exists|o: int|
                    0 <= o < MEMORIES && (#[trigger] self.pieces()[o] matches Some(p) && p.first < first + total && first < p.first
                        + p.len && end == p.first + p.len && end <= POOL_PAGES),
                None => free_at(self.pieces(), first as int, total as int),
            },
    {
        let mut o: usize = 0;
        while o < MEMORIES
            invariant
                0 <= o <= MEMORIES,
                self.wf(),
                first + total <= POOL_PAGES,
                forall|k: int| 0 <= k < o ==> (#[trigger] self.pieces()[k] matches Some(p) ==> first + total <= p.first || p.first
                    + p.len <= first),
            decreases MEMORIES - o,
        {
            if let Some(e) = self.entries[o] {
                assert(self.entries@[o as int] == Some(e));
                assert(self.pieces()[o as int] == Some(e.piece()));
                if e.first < first + total && first < e.first + e.total {
                    return Some(e.first + e.total);
                }
            }
            o += 1;
        }
        None
    }

    /// The first place in the pool with so many free pages in a row.
    fn search(&self, total: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            0 < total <= POOL_PAGES,
        ensures
            match r {
                Some(first) => free_at(self.pieces(), first as int, total as int),
                None => !self.has_room(total as int),
            },
    {
        let mut first: usize = 0;
        while first <= POOL_PAGES - total
            invariant
                self.wf(),
                0 < total <= POOL_PAGES,
                0 <= first <= POOL_PAGES,
                // Whatever is free lies further on.
                forall|p: int| #[trigger] free_at(self.pieces(), p, total as int) ==> p >= first,
            decreases POOL_PAGES - first,
        {
            match self.overlap(first, total) {
                None => return Some(first),
                Some(end) => {
                    assert forall|p: int| #[trigger] free_at(self.pieces(), p, total as int) implies p >= end by {
                        let o = choose|o: int|
                            0 <= o < MEMORIES && (#[trigger] self.pieces()[o] matches Some(q) && q.first < first + total && first
                                < q.first + q.len && end == q.first + q.len);
                        assert(self.pieces()[o] is Some);
                    }
                    first = end;
                },
            }
        }
        None
    }

    /// Takes room for all pages, but none of them yet. False if there is no room.
    pub fn reserve(&mut self, obj: usize, handle: u32, cookie: u64, offset: u64, size: u64) -> (r: bool)
        requires
            old(self).wf(),
            obj < MEMORIES,
            old(self)@[obj as int] is None,
            cookie != 0,
            forall|o: int| 0 <= o < MEMORIES ==> (#[trigger] old(self)@[o] matches Some(m) ==> m.cookie != cookie),
            good_range(offset, size),
        ensures
            final(self).wf(),
            r == old(self).has_room(page_count(offset, size)),
            final(self)@ == if r {
                old(self)@.update(obj as int, Some(Registered { cookie, handle, offset, size, pages: Seq::empty() }))
            } else {
                old(self)@
            },
            !r ==> final(self).pieces() == old(self).pieces(),
            final(self).pieces().update(obj as int, None) == old(self).pieces(),
    {
        let ghost before = *self;
        let total = ((offset + size + PAGE - 1) / PAGE) as usize;
        let first = match self.search(total) {
            None => {
                assert(self.pieces().update(obj as int, None) =~= before.pieces());
                return false;
            },
            Some(first) => first,
        };
        let entry = Entry { cookie, handle, offset, size, first, total, have: 0 };
        self.entries[obj] = Some(entry);
        proof {
            assert(self.pieces().update(obj as int, None) =~= before.pieces());
            assert forall|o: int| 0 <= o < MEMORIES && o != obj implies (#[trigger] self.entries@[o] matches Some(e) ==> {
                &&& e.cookie != cookie
                &&& e.first + e.total <= first || first + total <= e.first
            }) by {
                assert(self.entries@[o] == before.entries@[o]);
                assert(before@[o] == before.at(o));
                assert(before.pieces()[o] is Some <==> before.entries@[o] is Some);
            }
            let m = Registered { cookie, handle, offset, size, pages: Seq::empty() };
            assert(entry.with(self.pool@).pages =~= m.pages);
            assert(self@ =~= before@.update(obj as int, Some(m)));
        }
        true
    }

    /// Checks and keeps the pages that one page of the list names. `list` is our copy of it.
    pub fn take_list(&mut self, obj: usize, list: &[u64; PAGE_WORDS], map: &RamMap) -> (r: ListStep)
        requires
            map.wf(),
            old(self).wf(),
            obj < MEMORIES,
            old(self)@[obj as int] is Some,
            !old(self)@[obj as int]->Some_0.complete(),
        ensures
            final(self).wf(),
            final(self).pieces() == old(self).pieces(),
            ({
                let m = old(self)@[obj as int]->Some_0;
                let n = entries(m);
                let taken = Registered { pages: m.pages + list@.subrange(0, n), ..m };
                if forall|i: int| 0 <= i < n ==> map@.normal(#[trigger] list@[i]) {
                    &&& final(self)@ == old(self)@.update(obj as int, Some(taken))
                    &&& r == if taken.complete() { ListStep::Done } else { ListStep::More { next: list@[PAGE_WORDS - 1] } }
                } else {
                    r is Bad && final(self)@ == old(self)@
                }
            }),
    {
        let ghost before = *self;
        let ghost m = self@[obj as int]->Some_0;
        assert(self@[obj as int] == self.at(obj as int));
        let e = match self.entries[obj] {
            Some(e) => e,
            None => return ListStep::Bad,
        };
        assert(self.entries@[obj as int] == Some(e));
        assert(e.fits());
        let missing = e.total - e.have;
        let n = if missing < PAGE_WORDS - 1 { missing } else { PAGE_WORDS - 1 };
        assert(n == entries(m));
        // All before any, so that a bad page leaves no trace.
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n < PAGE_WORDS,
                map.wf(),
                *self == before,
                before == *old(self),
                before.wf(),
                before@[obj as int] == Some(m),
                n == entries(m),
                forall|k: int| 0 <= k < i ==> map@.normal(#[trigger] list@[k]),
            decreases n - i,
        {
            if !map.is_normal(list[i]) {
                assert(!map@.normal(list@[i as int]));
                return ListStep::Bad;
            }
            i += 1;
        }
        let start = e.first + e.have;
        i = 0;
        while i < n
            invariant
                0 <= i <= n < PAGE_WORDS,
                start + n <= POOL_PAGES,
                self.entries == before.entries,
                forall|k: int| 0 <= k < POOL_PAGES ==> #[trigger] self.pool@[k] == if start <= k < start + i {
                    list@[k - start]
                } else {
                    before.pool@[k]
                },
            decreases n - i,
        {
            self.pool[start + i] = list[i];
            i += 1;
        }
        let entry = Entry { have: e.have + n, ..e };
        self.entries[obj] = Some(entry);
        proof {
            let taken = Registered { pages: m.pages + list@.subrange(0, n as int), ..m };
            assert(entry.with(self.pool@).pages =~= taken.pages);
            assert forall|o: int| 0 <= o < MEMORIES && o != obj implies #[trigger] self@[o] == before@[o] by {
                assert(self.entries@[o] == before.entries@[o]);
                if let Some(f) = before.entries@[o] {
                    assert(before.entries@[obj as int] is Some);
                    assert(f.with(self.pool@).pages =~= f.with(before.pool@).pages);
                }
            }
            assert(self@ =~= before@.update(obj as int, Some(taken)));
            assert(self.pieces() =~= before.pieces());
        }
        if entry.have == entry.total {
            ListStep::Done
        } else {
            ListStep::More { next: list[PAGE_WORDS - 1] }
        }
    }

    /// Where a message at byte `at` of this memory lies.
    pub fn locate(&self, obj: usize, at: u32) -> (r: Option<Place>)
        requires
            self.wf(),
            obj < MEMORIES,
            self@[obj as int] is Some,
            self@[obj as int]->Some_0.complete(),
        ensures
            r == self@[obj as int]->Some_0.place(at),
    {
        assert(self@[obj as int] == self.at(obj as int));
        let e = match self.entries[obj] {
            Some(e) => e,
            None => return None,
        };
        assert(self.entries@[obj as int] == Some(e));
        let at = at as u64;
        if at >= e.size {
            return None;
        }
        let from = e.offset + at;
        let to_page_end = PAGE - from % PAGE;
        let left = e.size - at;
        let room = if left < to_page_end { left } else { to_page_end };
        if from % 8 != 0 || room < 32 {
            return None;
        }
        let i = (from / PAGE) as usize;
        assert(i < e.total);
        Some(Place { page: self.pool[e.first + i], offset: (from % PAGE) as usize, room: room as usize })
    }

    /// Only after the core has released the object, or if it never was complete.
    pub fn forget(&mut self, obj: usize)
        requires
            old(self).wf(),
            obj < MEMORIES,
            old(self)@[obj as int] is Some,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(obj as int, None),
            final(self).pieces() == old(self).pieces().update(obj as int, None),
    {
        let ghost before = *self;
        self.entries[obj] = None;
        assert(self@ =~= before@.update(obj as int, None));
        assert(self.pieces() =~= before.pieces().update(obj as int, None));
    }
}

} // verus!
