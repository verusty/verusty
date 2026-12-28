//! Memory that Linux registered: from its cookie to our handle and to the pages.
//!
//! An entry has the index of its object in the core's table, so there is no second index to keep in step.
use crate::config::*;
#[cfg(verus_only)]
use crate::promise::*;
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
    offset < PAGE && size > 0 && page_count(offset, size) <= MOST_PAGES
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

/// The end of the pool for `len` pages in a row. What lies behind `MOST_PAGES` is only for single pages.
pub open spec fn end_for(len: int) -> int {
    if len > 1 { MOST_PAGES as int } else { POOL_PAGES as int }
}

/// How many entries have more than one page.
pub open spec fn longs(pieces: Pieces) -> nat
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        0
    } else {
        longs(pieces.drop_last()) + if is_long(pieces.last()) { 1nat } else { 0 }
    }
}

pub open spec fn is_long(piece: Option<Piece>) -> bool {
    piece matches Some(p) && p.len > 1
}

pub proof fn longs_after_update(pieces: Pieces, o: int, piece: Option<Piece>)
    requires
        0 <= o < pieces.len(),
    ensures
        longs(pieces.update(o, piece)) + (if is_long(pieces[o]) { 1int } else { 0 }) == longs(pieces) + if is_long(piece) { 1int } else { 0 },
    decreases pieces.len(),
{
    let after = pieces.update(o, piece);
    if o < pieces.len() - 1 {
        longs_after_update(pieces.drop_last(), o, piece);
        assert(after.drop_last() =~= pieces.drop_last().update(o, piece));
    } else {
        assert(after.drop_last() =~= pieces.drop_last());
    }
}

proof fn no_entry_is_long(pieces: Pieces)
    requires
        forall|o: int| 0 <= o < pieces.len() ==> #[trigger] pieces[o] is None,
    ensures
        longs(pieces) == 0,
    decreases pieces.len(),
{
    if pieces.len() > 0 {
        assert(pieces.last() is None);
        assert forall|o: int| 0 <= o < pieces.drop_last().len() implies #[trigger] pieces.drop_last()[o] is None by {
            assert(pieces[o] is None);
        }
        no_entry_is_long(pieces.drop_last());
    }
}

/// How many entries have one page.
pub open spec fn singles(pieces: Pieces) -> nat
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        0
    } else {
        singles(pieces.drop_last()) + if pieces.last() matches Some(p) && p.len == 1 { 1nat } else { 0 }
    }
}

pub proof fn all_are_long_or_single(pieces: Pieces)
    requires
        forall|o: int| 0 <= o < pieces.len() ==> (#[trigger] pieces[o] matches Some(p) ==> p.len > 0),
    ensures
        longs(pieces) + singles(pieces) <= pieces.len(),
        (forall|o: int| 0 <= o < pieces.len() ==> #[trigger] pieces[o] is Some) ==> longs(pieces) + singles(pieces) == pieces.len(),
    decreases pieces.len(),
{
    if pieces.len() > 0 {
        let before = pieces.drop_last();
        assert(pieces.last() == pieces[pieces.len() - 1]);
        assert forall|o: int| 0 <= o < before.len() implies (#[trigger] before[o] matches Some(p) ==> p.len > 0) by {
            assert(before[o] == pieces[o]);
        }
        if forall|o: int| 0 <= o < pieces.len() ==> #[trigger] pieces[o] is Some {
            assert forall|o: int| 0 <= o < before.len() implies #[trigger] before[o] is Some by {
                assert(before[o] == pieces[o]);
            }
        }
        all_are_long_or_single(before);
    }
}

/// Of more places than there are entries of one page, one is taken by none of these.
proof fn some_place_is_left(pieces: Pieces, places: Set<int>) -> (r: int)
    requires
        singles(pieces) < places.len(),
    ensures
        places.contains(r),
        forall|o: int| 0 <= o < pieces.len() ==> (#[trigger] pieces[o] matches Some(p) ==> p.len == 1 ==> p.first != r),
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        places.choose()
    } else {
        let before = pieces.drop_last();
        let rest = match pieces.last() {
            Some(p) if p.len == 1 => places.remove(p.first),
            _ => places,
        };
        let r = some_place_is_left(before, rest);
        assert forall|o: int| 0 <= o < pieces.len() implies (#[trigger] pieces[o] matches Some(p) ==> p.len == 1 ==> p.first != r) by {
            if o < before.len() {
                assert(before[o] == pieces[o]);
            } else {
                assert(pieces[o] == pieces.last());
            }
        }
        r
    }
}

/// Among the last `KEPT` pages of the pool, where no longer piece can lie.
pub proof fn kept_place_is_free(pieces: Pieces) -> (r: int)
    requires
        forall|o: int| 0 <= o < pieces.len() ==> (#[trigger] pieces[o] matches Some(p) ==> p.len > 0 && p.first + p.len <= end_for(p.len)),
        singles(pieces) < KEPT,
    ensures
        free_at(pieces, r, 1),
{
    let places = vstd::set_lib::set_int_range(MOST_PAGES as int, POOL_PAGES as int);
    vstd::set_lib::lemma_int_range(MOST_PAGES as int, POOL_PAGES as int);
    some_place_is_left(pieces, places)
}

/// `len` pages from `first` on belong to no entry.
pub open spec fn free_at(pieces: Pieces, first: int, len: int) -> bool {
    &&& 0 <= first
    &&& first + len <= end_for(len)
    &&& forall|o: int| 0 <= o < pieces.len() ==> (#[trigger] pieces[o] matches Some(p) ==> first + len <= p.first || p.first + p.len
        <= first)
}

/// Whether `len` more pages find a place. The pool can be in pieces, so this is more than a sum. And `KEPT` entries are
/// never used for more than one page.
pub open spec fn room_for(pieces: Pieces, len: int) -> bool {
    &&& exists|first: int| free_at(pieces, first, len)
    &&& len > 1 ==> longs(pieces) < MEMORIES - KEPT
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
        0 <= len <= MOST_PAGES,
    ensures
        room_for(pieces, len),
{
    no_entry_is_long(pieces);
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
        pieces[o] matches Some(p) && 0 <= len <= p.len && 0 <= p.first && p.first + p.len <= end_for(p.len),
        pieces_are_apart(pieces),
        longs(pieces) <= MEMORIES - KEPT,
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
    longs_after_update(pieces, o, None);
}

/// With one entry less there is no less room.
pub proof fn room_grows(pieces: Pieces, o: int, len: int)
    requires
        0 <= o < pieces.len(),
        room_for(pieces, len),
    ensures
        room_for(pieces.update(o, None), len),
{
    let first = choose|first: int| free_at(pieces, first, len);
    let after = pieces.update(o, None);
    assert forall|k: int| 0 <= k < after.len() implies (#[trigger] after[k] matches Some(p) ==> first + len <= p.first || p.first + p.len
        <= first) by {
        if k != o {
            assert(after[k] == pieces[k]);
        }
    }
    assert(free_at(after, first, len));
    longs_after_update(pieces, o, None);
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
        &&& self.first + self.total <= end_for(self.total as int)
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
        &&& longs(self.pieces()) <= MEMORIES - KEPT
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
                    + p.len <= end_for(p.len),
                None => self.pieces()[o] is None,
            },
            pieces_are_apart(self.pieces()),
            longs(self.pieces()) <= MEMORIES - KEPT,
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
        proof {
            no_entry_is_long(r.pieces());
        }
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
                None => first + total <= end_for(total as int) ==> free_at(self.pieces(), first as int, total as int),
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

    /// How many entries have more than one page.
    fn count_longs(&self) -> (n: usize)
        ensures
            n == longs(self.pieces()),
    {
        let mut n: usize = 0;
        let mut o: usize = 0;
        while o < MEMORIES
            invariant
                0 <= n <= o <= MEMORIES,
                n == longs(self.pieces().take(o as int)),
            decreases MEMORIES - o,
        {
            assert(self.pieces().take(o + 1).drop_last() =~= self.pieces().take(o as int));
            assert(self.pieces().take(o + 1).last() == self.pieces()[o as int]);
            if let Some(e) = self.entries[o] {
                assert(self.pieces()[o as int] == Some(e.piece()));
                if e.total > 1 {
                    n += 1;
                }
            }
            o += 1;
        }
        assert(self.pieces().take(MEMORIES as int) =~= self.pieces());
        n
    }

    /// The first place in the pool with so many free pages in a row.
    fn search(&self, total: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            0 < total <= MOST_PAGES,
        ensures
            match r {
                Some(first) => free_at(self.pieces(), first as int, total as int) && self.has_room(total as int),
                None => !self.has_room(total as int),
            },
    {
        if total > 1 && self.count_longs() >= MEMORIES - KEPT {
            return None;
        }
        let end = if total > 1 { MOST_PAGES } else { POOL_PAGES };
        let mut first: usize = 0;
        while first <= end - total
            invariant
                self.wf(),
                0 < total <= MOST_PAGES,
                end == end_for(total as int),
                total > 1 ==> longs(self.pieces()) < MEMORIES - KEPT,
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
            longs_after_update(before.pieces(), obj as int, Some(entry.piece()));
            assert(self.pieces() =~= before.pieces().update(obj as int, Some(entry.piece())));
            assert(before.pieces()[obj as int] is None) by {
                assert(before@[obj as int] == before.at(obj as int));
            }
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

    /// The next page of this memory. The caller has checked it.
    pub fn take_page(&mut self, obj: usize, page: u64)
        requires
            old(self).wf(),
            obj < MEMORIES,
            old(self)@[obj as int] is Some,
            !old(self)@[obj as int]->Some_0.complete(),
        ensures
            final(self).wf(),
            final(self).pieces() == old(self).pieces(),
            ({
                let m = old(self)@[obj as int]->Some_0;
                final(self)@ == old(self)@.update(obj as int, Some(Registered { pages: m.pages.push(page), ..m }))
            }),
    {
        let ghost before = *self;
        let ghost m = self@[obj as int]->Some_0;
        assert(self@[obj as int] == self.at(obj as int));
        let e = match self.entries[obj] {
            Some(e) => e,
            None => return,
        };
        assert(self.entries@[obj as int] == Some(e));
        assert(e.fits());
        self.pool[e.first + e.have] = page;
        let entry = Entry { have: e.have + 1, ..e };
        self.entries[obj] = Some(entry);
        proof {
            let taken = Registered { pages: m.pages.push(page), ..m };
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
    }

    /// The pages of `n` ranges, which begin at word `from`, are the next ones of this memory. False at the first page that is
    /// not normal memory. Then the entry is of no use, and the caller forgets it.
    pub fn take_ranges(&mut self, obj: usize, words: &[u64; PAGE_WORDS], from: usize, n: usize, map: &RamMap) -> (ok: bool)
        requires
            map.wf(),
            old(self).wf(),
            obj < MEMORIES,
            from + 2 * n <= PAGE_WORDS,
            old(self)@[obj as int] matches Some(m) && m.pages.len() + ranged(words@.skip(from as int), n as int).len() <= page_count(m.offset, m.size),
        ensures
            final(self).wf(),
            final(self).pieces() == old(self).pieces(),
            old(self)@[obj as int] matches Some(m) && final(self)@[obj as int] matches Some(z) && {
                &&& final(self)@ == old(self)@.update(obj as int, Some(z))
                &&& z == Registered { pages: z.pages, ..m }
                &&& m.pages.len() <= z.pages.len() <= page_count(m.offset, m.size)
                &&& forall|i: int| 0 <= i < m.pages.len() ==> z.pages[i] == m.pages[i]
                &&& forall|i: int| m.pages.len() <= i < z.pages.len() ==> map@.normal(#[trigger] z.pages[i])
                &&& ok ==> z.pages == m.pages + ranged(words@.skip(from as int), n as int)
                &&& !ok ==> exists|i: int| 0 <= i < ranged(words@.skip(from as int), n as int).len() && !map@.normal(#[trigger] ranged(words@.skip(from as int), n as int)[i])
            },
    {
        let ghost w = words@.skip(from as int);
        let ghost before = *self;
        let ghost m = self@[obj as int]->0;
        let ghost all = ranged(w, n as int);
        assert(self@ =~= before@.update(obj as int, Some(m)));
        assert(m.pages + ranged(w, 0) =~= m.pages);
        let mut k: usize = 0;
        while k < n
            invariant
                k <= n,
                from + 2 * n <= PAGE_WORDS,
                w == words@.skip(from as int),
                before == *old(self),
                obj < MEMORIES,
                map.wf(),
                all == ranged(w, n as int),
                self.wf(),
                self.pieces() == before.pieces(),
                before@.len() == MEMORIES,
                before@[obj as int] == Some(m),
                m.pages.len() + all.len() <= page_count(m.offset, m.size),
                self@ == before@.update(obj as int, Some(Registered { pages: m.pages + ranged(w, k as int), ..m })),
                forall|i: int| 0 <= i < ranged(w, k as int).len() ==> map@.normal(#[trigger] ranged(w, k as int)[i]),
            decreases n - k,
        {
            let start = words[from + 2 * k];
            let count = words[from + 2 * k + 1] % 0x1_0000_0000;
            assert(start == w[2 * k as int] && count == w[2 * k + 1] % 0x1_0000_0000);
            let ghost head = ranged(w, k as int);
            let ghost new = run(start, count as nat);
            let mut i: u64 = 0;
            let mut page = start;
            proof {
                assert(ranged(w, k + 1) == head + new);
                ranged_grows(w, k + 1, n as int);
                assert(head + new.take(0) =~= head);
                assert(m.pages + (head + new.take(0)) =~= m.pages + head);
            }
            while i < count
                invariant
                    i <= count,
                    before == *old(self),
                    k < n,
                    w == words@.skip(from as int),
                    obj < MEMORIES,
                    map.wf(),
                    all == ranged(w, n as int),
                    head == ranged(w, k as int),
                    new == run(start, count as nat),
                    ranged(w, k + 1) == head + new,
                    (head + new).len() <= all.len(),
                    head + new == all.take((head + new).len() as int),
                    self.wf(),
                    self.pieces() == before.pieces(),
                    before@.len() == MEMORIES,
                    before@[obj as int] == Some(m),
                    m.pages.len() + all.len() <= page_count(m.offset, m.size),
                    self@ == before@.update(obj as int, Some(Registered { pages: m.pages + (head + new.take(i as int)), ..m })),
                    forall|j: int| 0 <= j < head.len() ==> map@.normal(#[trigger] head[j]),
                    forall|j: int| 0 <= j < i ==> map@.normal(#[trigger] new[j]),
                    i < count ==> page == start + i * PAGE,
                    page == start + i * PAGE || i == count,
                decreases count - i,
            {
                if !map.is_normal(page) {
                    proof {
                        let j = head.len() + i;
                        assert((head + new)[j as int] == new[i as int]);
                        assert(all[j as int] == page);
                        assert(!map@.normal(ranged(words@.skip(from as int), n as int)[j as int]));
                        let z = self@[obj as int]->0;
                        assert(self@ =~= before@.update(obj as int, Some(z)));
                    }
                    return false;
                }
                self.take_page(obj, page);
                proof {
                    assert(new[i as int] == page);
                    assert((m.pages + (head + new.take(i as int))).push(page) =~= m.pages + (head + new.take(i + 1)));
                    assert(self@ =~= before@.update(obj as int, Some(Registered { pages: m.pages + (head + new.take(i + 1)), ..m })));
                }
                page += PAGE;
                i += 1;
            }
            proof {
                assert(new.take(count as int) =~= new);
            }
            k += 1;
        }
        true
    }

    /// The name and the handle of this memory.
    pub fn names(&self, obj: usize) -> (r: Option<(u64, u32)>)
        requires
            self.wf(),
            obj < MEMORIES,
        ensures
            match r {
                Some((cookie, handle)) => self@[obj as int] matches Some(m) && m.cookie == cookie && m.handle == handle,
                None => self@[obj as int] is None,
            },
    {
        assert(self@[obj as int] == self.at(obj as int));
        let e = match self.entries[obj] {
            Some(e) => e,
            None => return None,
        };
        Some((e.cookie, e.handle))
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

    /// The core's name for this memory, its first byte, and its size.
    pub fn about(&self, obj: usize) -> (r: (u32, u64, u64))
        requires
            self.wf(),
            obj < MEMORIES,
            self@[obj as int] is Some,
        ensures
            self@[obj as int] matches Some(m) && r == (m.handle, m.offset, m.size),
    {
        assert(self@[obj as int] == self.at(obj as int));
        match self.entries[obj] {
            Some(e) => (e.handle, e.offset, e.size),
            None => (0, 0, 0),
        }
    }

    /// Page `i` of this memory.
    pub fn page(&self, obj: usize, i: u64) -> (r: u64)
        requires
            self.wf(),
            obj < MEMORIES,
            self@[obj as int] matches Some(m) && i < m.pages.len(),
        ensures
            r == self@[obj as int]->0.pages[i as int],
    {
        assert(self@[obj as int] == self.at(obj as int));
        match self.entries[obj] {
            Some(e) => {
                assert(self.entries@[obj as int] == Some(e));
                self.pool[e.first + i as usize]
            },
            None => 0,
        }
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
        proof {
            longs_after_update(before.pieces(), obj as int, None);
        }
    }
}

} // verus!
