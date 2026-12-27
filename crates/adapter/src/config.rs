//! Sizes that are fixed at build time.
use vstd::prelude::*;

verus! {

/// As many as TF-A supports on this platform.
pub const CORES: usize = 32;
/// Linux learns this number and keeps to it.
pub const THREADS: usize = 8;
/// Registrations at one time.
pub const MEMORIES: usize = 64;
/// Pages of all registrations together: 64 MB.
pub const POOL_PAGES: usize = 16384;
/// Ranges of normal memory in the device tree.
pub const RAMS: usize = 8;

/// The only page size that we use, in bytes and in words of 64 bits.
pub const PAGE: u64 = 4096;
pub const PAGE_WORDS: usize = 512;

} // verus!
