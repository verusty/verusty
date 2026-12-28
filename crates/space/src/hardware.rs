//! What moves bytes and flushes TLBs. The image implements it and decides nothing.
use crate::spaces::*;
#[cfg(verus_only)]
use crate::user::LOG_BYTES;
use vstd::prelude::*;

verus! {

/// One thing that the hardware did for us. Together with what S-EL0 writes itself, the log tells the content of each page.
pub ghost enum Done {
    /// All of secure page `page` is zero.
    Cleared { page: int },
    /// Secure page `page` has the content of this page of the image.
    Filled { page: int, image: int },
    /// All TLBs have forgotten all entries with this ASID. The tables of its space said this then.
    Flushed { asid: int, tables: spec_fn(u64) -> Reach },
    /// `len` bytes from address `from` of space `s` to the start of secure page `page`.
    CopiedIn { s: int, from: u64, page: int, len: int },
    /// The other way.
    CopiedOut { page: int, s: int, to: u64, len: int },
    /// `len` bytes from address `from` of space `s` to the secure console.
    Printed { s: int, from: u64, len: int },
}

/// Secure page `p` is reached through the kernel's own mapping of the pool, at `spaces.pool() + 4096 * p`.
pub trait Hardware {
    /// Only a name for proofs.
    spec fn log(&self) -> Seq<Done>;

    fn clear(&mut self, spaces: &Spaces, page: usize)
        requires
            spaces.placed(),
            page < SECURE_PAGES,
            forall|s: int, va: u64| #[trigger] spaces.walk(s, va) != (Reach::User { memory: Memory::Secure(page as int), write: true, execute: false }),
        ensures
            final(self).log() == old(self).log().push(Done::Cleared { page: page as int }),
    ;

    /// `from` is the address of a page of a program in the image.
    fn fill(&mut self, spaces: &Spaces, page: usize, from: u64)
        requires
            spaces.placed(),
            page < SECURE_PAGES,
            from % PAGE == 0,
            forall|s: int, va: u64| #[trigger] spaces.walk(s, va) != (Reach::User { memory: Memory::Secure(page as int), write: true, execute: false }),
        ensures
            final(self).log() == old(self).log().push(Done::Filled { page: page as int, image: from as int }),
    ;

    /// For the ASID that `asid_of` gives: `dsb ishst`, `tlbi aside1is`, `dsb ish`, `isb`. It gets the tables, so that the compiler writes them first.
    fn flush(&mut self, spaces: &Spaces, s: usize)
        requires
            s < SPACES,
        ensures
            final(self).log() == old(self).log().push(Done::Flushed { asid: asid(s as int), tables: |va: u64| spaces.walk(s as int, va) }),
    ;

    /// With `ldtr` under the root of `s`, so that the processor checks the rights of S-EL0 once more. A fault stops the
    /// kernel: it cannot happen.
    fn copy_in(&mut self, spaces: &Spaces, s: usize, from: u64, page: usize, len: usize)
        requires
            spaces.wf(),
            page < SECURE_PAGES,
            0 < len <= PAGE,
            spaces@.allows(s as int, from, len as int, false),
        ensures
            final(self).log() == old(self).log().push(Done::CopiedIn { s: s as int, from, page: page as int, len: len as int }),
    ;

    /// With `sttr`.
    fn copy_out(&mut self, spaces: &Spaces, page: usize, s: usize, to: u64, len: usize)
        requires
            spaces.wf(),
            page < SECURE_PAGES,
            0 < len <= PAGE,
            spaces@.allows(s as int, to, len as int, true),
        ensures
            final(self).log() == old(self).log().push(Done::CopiedOut { page: page as int, s: s as int, to, len: len as int }),
    ;

    /// The text may appear later than this, but in this order.
    fn print(&mut self, spaces: &Spaces, s: usize, from: u64, len: usize)
        requires
            spaces.wf(),
            0 < len <= LOG_BYTES,
            spaces@.allows(s as int, from, len as int, false),
        ensures
            final(self).log() == old(self).log().push(Done::Printed { s: s as int, from, len: len as int }),
    ;
}

} // verus!
