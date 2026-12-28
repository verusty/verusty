//! Handles. For one range of at most 1024 pages the handle says it all. Any other one says where in the table its share is.
use verusty_adapter::config::*;
use vstd::prelude::*;

verus! {

/// So many handles for the table there are. If they are used up, only shares that need no record succeed.
pub const LISTED: u64 = 0x10_0000_0000_0000;

/// `page` is the number of the first page.
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub struct Run {
    pub page: u64,
    pub pages: u64,
}

impl Run {
    pub open spec fn small(self) -> bool {
        self.page < 0x10_0000_0000 && 1 <= self.pages <= 1024
    }
}

pub open spec fn handle_of(r: Run, serial: u16) -> u64 {
    0x4000_0000_0000_0000 | (serial as u64) << 46 | ((r.pages - 1) as u64) << 36 | r.page
}

pub open spec fn run_of(h: u64) -> Option<Run> {
    if h >> 62 == 1 {
        Some(Run { page: h & 0xf_ffff_ffff, pages: ((h >> 36 & 0x3ff) + 1) as u64 })
    } else {
        None
    }
}

pub proof fn handle_says_it_all(r: Run, serial: u16)
    requires
        r.small(),
    ensures
        run_of(handle_of(r, serial)) == Some(r),
        handle_of(r, serial) >> 46 & 0xffff == serial,
        handle_of(r, serial) != 0,
        handle_of(r, serial) != u64::MAX,
        handle_of(r, serial) >> 63 == 0,
{
    let (p, c, s) = (r.page, (r.pages - 1) as u64, serial as u64);
    let h = handle_of(r, serial);
    assert(h >> 62 == 1 && h & 0xf_ffff_ffff == p && h >> 36 & 0x3ff == c && h >> 46 & 0xffff == s && h != 0 && h != 0xffff_ffff_ffff_ffff
        && h >> 63 == 0) by (bit_vector)
        requires
            p < 0x10_0000_0000,
            c < 1024,
            s < 0x10000,
            h == 0x4000_0000_0000_0000 | s << 46 | c << 36 | p,
    ;
}

pub proof fn any_run_is_small(h: u64)
    ensures
        run_of(h) matches Some(r) ==> r.small(),
{
    assert(h & 0xf_ffff_ffff < 0x10_0000_0000 && h >> 36 & 0x3ff < 1024) by (bit_vector);
}

pub proof fn shares_differ(r: Run, s: Run, i: u16, j: u16)
    requires
        r.small(),
        s.small(),
        r != s || i != j,
    ensures
        handle_of(r, i) != handle_of(s, j),
{
    handle_says_it_all(r, i);
    handle_says_it_all(s, j);
}

pub fn make_handle(r: Run, serial: u16) -> (h: u64)
    requires
        r.small(),
    ensures
        h == handle_of(r, serial),
{
    0x4000_0000_0000_0000 | (serial as u64) << 46 | (r.pages - 1) << 36 | r.page
}

pub fn read_handle(h: u64) -> (r: Option<Run>)
    ensures
        r == run_of(h),
        r matches Some(r) ==> r.small(),
{
    proof {
        any_run_is_small(h);
    }
    assert(h >> 36 & 0x3ff < 1024) by (bit_vector);
    if h >> 62 == 1 {
        Some(Run { page: h & 0xf_ffff_ffff, pages: (h >> 36 & 0x3ff) + 1 })
    } else {
        None
    }
}

/// For entry `place` of the table: bits 63 and 62 clear, 52 bits of a counter, then the place plus one in 10 bits.
pub open spec fn listed_handle(serial: u64, place: int) -> u64 {
    (serial * 1024 + place + 1) as u64
}

/// Where in the table this share would be.
pub open spec fn place_of(h: u64) -> Option<int> {
    if h < 0x4000_0000_0000_0000 && 1 <= h % 1024 <= MEMORIES {
        Some(h % 1024 - 1)
    } else {
        None
    }
}

/// No handle can be taken for one of the other kind.
pub proof fn listed_handle_says_where(serial: u64, place: int)
    requires
        serial < LISTED,
        0 <= place < MEMORIES,
    ensures
        place_of(listed_handle(serial, place)) == Some(place),
        listed_handle(serial, place) / 1024 == serial,
        listed_handle(serial, place) != 0,
{
}

pub proof fn place_or_run(h: u64)
    ensures
        place_of(h) is Some ==> run_of(h) is None && h != 0 && h != u64::MAX && h >> 63 == 0,
{
    assert(h < 0x4000_0000_0000_0000 ==> h >> 62 == 0 && h >> 63 == 0) by (bit_vector);
}

pub fn read_place(h: u64) -> (r: Option<usize>)
    ensures
        match r {
            Some(o) => place_of(h) == Some(o as int) && o < MEMORIES,
            None => place_of(h) is None,
        },
{
    let place = (h % 1024) as usize;
    if h < 0x4000_0000_0000_0000 && 1 <= place && place <= MEMORIES {
        Some(place - 1)
    } else {
        None
    }
}

} // verus!
