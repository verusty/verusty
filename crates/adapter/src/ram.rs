//! Which addresses are normal memory. Said once, at boot, by the device tree.
use crate::config::*;
use vstd::prelude::*;

verus! {

/// Physical addresses that a page table entry can hold.
pub const ADDRESSES: u64 = 0x1_0000_0000_0000;

/// `end` is the first address after it.
#[derive(Clone, Copy)]
pub struct Range {
    pub start: u64,
    pub end: u64,
}

impl Range {
    pub open spec fn has_page(self, page: u64) -> bool {
        self.start <= page && page + PAGE <= self.end
    }

    pub open spec fn touches_page(self, page: u64) -> bool {
        self.start < page + PAGE && page < self.end
    }
}

/// The pages that lie in a range as a whole.
pub open spec fn whole_pages(start: u64, size: u64) -> Range {
    Range { start: ((start + PAGE - 1) / (PAGE as int) * PAGE) as u64, end: ((start + size) / (PAGE as int) * PAGE) as u64 }
}

pub ghost struct Ram {
    pub secure: Range,
    pub ranges: Seq<Range>,
}

impl Ram {
    /// The page lies in one range of normal memory as a whole, and nowhere in secure memory.
    pub open spec fn normal(self, page: u64) -> bool {
        &&& page % PAGE == 0
        &&& page < ADDRESSES
        &&& !self.secure.touches_page(page)
        &&& exists|i: int| 0 <= i < self.ranges.len() && (#[trigger] self.ranges[i]).has_page(page)
    }

    /// Whether `RamMap::add` takes a range from the device tree. A range that touches secure memory is
    /// refused as a whole, since then either the device tree or `secure` is wrong.
    pub open spec fn accepts(self, start: u64, size: u64) -> bool {
        &&& start + size <= ADDRESSES
        &&& whole_pages(start, size).start < whole_pages(start, size).end
        &&& !(self.secure.start < start + size && start < self.secure.end)
        &&& self.ranges.len() < RAMS
    }

    /// No byte is in both.
    pub proof fn normal_is_never_secure(self, page: u64, address: u64)
        requires
            self.normal(page),
            page <= address < page + PAGE,
        ensures
            !(self.secure.start <= address < self.secure.end),
    {
    }
}

pub struct RamMap {
    secure: Range,
    ranges: [Range; RAMS],
    /// How many of them count.
    count: usize,
}

impl View for RamMap {
    type V = Ram;

    closed spec fn view(&self) -> Ram {
        Ram { secure: self.secure, ranges: self.ranges@.take(self.count as int) }
    }
}

impl RamMap {
    pub closed spec fn wf(&self) -> bool {
        self.count <= RAMS
    }

    /// No normal memory yet. `secure` is all memory that belongs to the secure world.
    pub const fn new(secure: Range) -> (r: Self)
        ensures
            r.wf(),
            r@.secure == secure,
            r@.ranges.len() == 0,
    {
        RamMap { secure, ranges: [Range { start: 0, end: 0 }; RAMS], count: 0 }
    }

    /// A range from the device tree. Pages that are not complete are left out. False, and no change, if it
    /// touches secure memory, ends after `ADDRESSES`, holds no page, or is one too many.
    pub fn add(&mut self, start: u64, size: u64) -> (r: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.secure == old(self)@.secure,
            !r ==> final(self)@ == old(self)@,
            r ==> final(self)@.ranges == old(self)@.ranges.push(whole_pages(start, size)),
            r == old(self)@.accepts(start, size),
    {
        if size > ADDRESSES || start > ADDRESSES - size {
            return false;
        }
        let end = start + size;
        let range = Range { start: (start + PAGE - 1) / PAGE * PAGE, end: end / PAGE * PAGE };
        assert(range == whole_pages(start, size));
        if range.start >= range.end || self.secure.start < end && start < self.secure.end || self.count == RAMS {
            return false;
        }
        let ghost before = self@;
        self.ranges[self.count] = range;
        self.count += 1;
        assert(self@.ranges =~= before.ranges.push(range));
        true
    }

    pub fn is_normal(&self, page: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self@.normal(page),
    {
        if page % PAGE != 0 || page >= ADDRESSES || self.secure.start < page + PAGE && page < self.secure.end {
            return false;
        }
        let mut i: usize = 0;
        while i < self.count
            invariant
                self.wf(),
                i <= self.count,
                page < ADDRESSES,
                page % PAGE == 0,
                !self@.secure.touches_page(page),
                forall|k: int| 0 <= k < i ==> !(#[trigger] self@.ranges[k]).has_page(page),
            decreases self.count - i,
        {
            let range = self.ranges[i];
            assert(range == self@.ranges[i as int]);
            if range.start <= page && page + PAGE <= range.end {
                assert(self@.ranges[i as int].has_page(page));
                return true;
            }
            i += 1;
        }
        false
    }
}

} // verus!
