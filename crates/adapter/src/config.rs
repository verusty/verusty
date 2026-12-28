//! Sizes that are fixed at build time.
use vstd::prelude::*;

verus! {

pub use verusty_calls::calls::{CORES, MEMORIES, THREADS};

/// Pages of all registrations of more than one page together: 64 MB. So also the most that one can have.
pub const MOST_PAGES: usize = 16384;
/// So many registrations, of one page each, always find an entry and room, whatever larger ones there are. Linux's
/// driver keeps its messages in single pages. If it cannot register one, it may lose a session for good, see ADAPTER.md.
pub const KEPT: usize = 32;
pub const POOL_PAGES: usize = MOST_PAGES + KEPT;
/// Ranges of normal memory in the device tree.
pub const RAMS: usize = 8;

/// The only page size that we use, in bytes and in words of 64 bits.
pub const PAGE: u64 = 4096;
pub const PAGE_WORDS: usize = 512;

} // verus!
