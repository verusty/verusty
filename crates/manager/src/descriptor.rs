//! What Linux says of the memory that it shares, in the one layout that its driver writes at version 1.1.
use verusty_adapter::config::*;
#[cfg(verus_only)]
use verusty_adapter::promise::*;
#[cfg(verus_only)]
use verusty_adapter::ram::Ram;
use verusty_adapter::ram::RamMap;
use vstd::prelude::*;

verus! {

/// Words 0 to 7 have one value each. From Linux, normal cached memory, one receiver at byte 48: the endpoint, which may read
/// and write, with the ranges described at byte 64.
pub const HEAD: [u64; 8] = [0x2f_0000, 0, 0, 0x1_0000_0010, 0x30, 0, 0x40_0002_8001, 0];
/// Word 8 has the number of pages, and in its high half that of the ranges. Word 9 is 0. Then come the ranges, two words each.
pub const FIRST_RANGE: usize = 10;

#[derive(Clone, Copy)]
pub struct Head {
    pub pages: u32,
    pub ranges: u32,
}

/// `total` bytes in all, of which `here` are in this first fragment.
pub open spec fn head_of(w: Seq<u64>, total: u32, here: u32) -> Option<Head> {
    let h = Head { pages: (w[8] % 0x1_0000_0000) as u32, ranges: (w[8] / 0x1_0000_0000) as u32 };
    if w.take(8) == HEAD@ && w[9] == 0 && 1 <= h.ranges <= h.pages <= MOST_PAGES && total == 80 + 16 * h.ranges && here == first_part(total) {
        Some(h)
    } else {
        None
    }
}

/// A fragment is full, or the last one.
pub open spec fn first_part(left: u32) -> u32 {
    if left < PAGE { left } else { PAGE as u32 }
}

pub fn read_head(w: &[u64; PAGE_WORDS], total: u32, here: u32) -> (r: Option<Head>)
    ensures
        r == head_of(w@, total, here),
{
    let mut i = 0;
    while i < 8
        invariant
            i <= 8,
            w@.take(i as int) =~= HEAD@.take(i as int),
        decreases 8 - i,
    {
        if w[i] != HEAD[i] {
            assert(w@.take(8)[i as int] != HEAD@[i as int]);
            return None;
        }
        i += 1;
    }
    assert(HEAD@.take(8) =~= HEAD@);
    let h = Head { pages: (w[8] % 0x1_0000_0000) as u32, ranges: (w[8] / 0x1_0000_0000) as u32 };
    let most = if total < PAGE as u32 { total } else { PAGE as u32 };
    if w[9] == 0 && 1 <= h.ranges && h.ranges <= h.pages && h.pages <= MOST_PAGES as u32 && total == 80 + 16 * h.ranges && here == most {
        Some(h)
    } else {
        None
    }
}

/// Range `i` is not empty, has nothing in the reserved half, and names normal memory only.
pub open spec fn is_good_range(w: Seq<u64>, i: int, ram: Ram) -> bool {
    &&& 1 <= w[2 * i + 1] <= MOST_PAGES
    &&& forall|k: int| 0 <= k < w[2 * i + 1] ==> ram.normal(#[trigger] run(w[2 * i], w[2 * i + 1] as nat)[k])
}

pub open spec fn are_good_ranges(w: Seq<u64>, n: int, ram: Ram) -> bool {
    forall|i: int| 0 <= i < n ==> #[trigger] is_good_range(w, i, ram)
}

/// How many pages the `n` ranges from word `from` on name. None if one is not good, or if there are more than `most` in all.
/// Looks at no more than `most` pages, whatever Linux writes.
pub fn count_pages(w: &[u64; PAGE_WORDS], from: usize, n: usize, most: u64, map: &RamMap) -> (r: Option<u64>)
    requires
        map.wf(),
        from + 2 * n <= PAGE_WORDS,
        most <= MOST_PAGES,
    ensures
        ({
            let list = w@.skip(from as int);
            match r {
                Some(pages) => are_good_ranges(list, n as int, map@) && pages == ranged(list, n as int).len() && n <= pages <= most,
                None => !(are_good_ranges(list, n as int, map@) && ranged(list, n as int).len() <= most),
            }
        }),
{
    let ghost list = w@.skip(from as int);
    let mut pages: u64 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            map.wf(),
            from + 2 * n <= PAGE_WORDS,
            most <= MOST_PAGES,
            list == w@.skip(from as int),
            are_good_ranges(list, i as int, map@),
            pages == ranged(list, i as int).len(),
            i <= pages <= most,
        decreases n - i,
    {
        let start = w[from + 2 * i];
        let count = w[from + 2 * i + 1];
        assert(start == list[2 * i as int] && count == list[2 * i + 1]);
        if count == 0 || count > MOST_PAGES as u64 {
            assert(!is_good_range(list, i as int, map@));
            return None;
        }
        assert(ranged(list, i + 1) == ranged(list, i as int) + run(start, count as nat)) by {
            assert(list[2 * (i + 1) - 2] == start && list[2 * (i + 1) - 1] == count);
        }
        if count > most - pages {
            proof {
                ranged_grows(list, i + 1, n as int);
            }
            return None;
        }
        let mut k: u64 = 0;
        let mut page = start;
        while k < count
            invariant
                k <= count <= MOST_PAGES,
                map.wf(),
                i < n,
                list == w@.skip(from as int),
                from + 2 * n <= PAGE_WORDS,
                start == list[2 * i as int] && count == list[2 * i + 1],
                forall|j: int| 0 <= j < k ==> map@.normal(#[trigger] run(start, count as nat)[j]),
                k < count ==> page == start + k * PAGE,
            decreases count - k,
        {
            if !map.is_normal(page) {
                assert(!map@.normal(run(list[2 * i as int], list[2 * i + 1] as nat)[k as int]));
                assert(!is_good_range(list, i as int, map@));
                return None;
            }
            assert(run(start, count as nat)[k as int] == page);
            // A normal page is far below the end of all numbers.
            page += PAGE;
            k += 1;
        }
        assert(is_good_range(list, i as int, map@));
        pages += count;
        i += 1;
    }
    Some(pages)
}

} // verus!
