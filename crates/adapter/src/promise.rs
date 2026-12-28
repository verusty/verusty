//! What the endpoint may believe of the manager of shared memory. This is the one named specification.
use crate::config::*;
use vstd::prelude::*;

verus! {

/// Memory that the endpoint has from the manager, from `retrieve` to `relinquish`.
pub ghost struct Held {
    pub pages: Seq<u64>,
    pub write: bool,
    pub secure: bool,
    /// How many pages `more` has named.
    pub given: nat,
}

impl Held {
    pub open spec fn is_read(self) -> bool {
        self.given == self.pages.len()
    }
}

/// What the manager says of a share before its list.
#[derive(Clone, Copy)]
pub struct Offer {
    pub pages: u64,
    pub write: bool,
    pub secure: bool,
}

/// The pages of the first `n` ranges in `w`. A range is its address, then a word with the number of pages in the low half.
pub open spec fn ranged(w: Seq<u64>, n: int) -> Seq<u64>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        ranged(w, n - 1) + run(w[2 * n - 2], (w[2 * n - 1] % 0x1_0000_0000) as nat)
    }
}

pub open spec fn run(start: u64, pages: nat) -> Seq<u64> {
    Seq::new(pages, |i: int| (start + i * PAGE) as u64)
}

/// The first ranges give the first pages.
pub proof fn ranged_grows(w: Seq<u64>, k: int, n: int)
    requires
        0 <= k <= n,
    ensures
        ranged(w, k).len() <= ranged(w, n).len(),
        ranged(w, k) == ranged(w, n).take(ranged(w, k).len() as int),
    decreases n - k,
{
    if k < n {
        ranged_grows(w, k, n - 1);
        assert(ranged(w, n).take(ranged(w, k).len() as int) =~= ranged(w, n - 1).take(ranged(w, k).len() as int));
    } else {
        assert(ranged(w, n).take(ranged(w, n).len() as int) =~= ranged(w, n));
    }
}

/// For our own manager all of this is proven. For another one, behind a retrieve request, each `ensures` here is something that
/// we assume, not only `keeps_promise`.
pub trait Manager {
    /// What a manager keeps besides, such as a list of shares. Only for proofs. A test can take `()`.
    type Rest;

    spec fn wf(&self) -> bool;

    /// What the endpoint has now.
    spec fn held(&self, id: u64) -> Option<Held>;

    /// None of the three functions changes this. So what a manager proves of it holds across a message.
    spec fn rest(&self) -> Self::Rest;

    /// The others say when the manager does lend, and never gives up in the middle. A manager that promises nothing of the kind
    /// says false, and then we do not say that a message or a parameter gets through.
    spec fn is_sure(&self) -> bool;

    /// The pages that `retrieve` would name.
    spec fn lends(&self, id: u64) -> Option<Seq<u64>>;

    /// So many shares more can the endpoint have.
    spec fn room(&self) -> nat;

    /// Asks for a share. None: there is none that we may have, or no room for it. One list at a time: that of the
    /// share before has to be read to its end.
    fn retrieve(&mut self, id: u64) -> (r: Option<Offer>)
        requires
            old(self).wf(),
            old(self).held(id) is None,
            forall|o: u64| #[trigger] old(self).held(o) matches Some(h) ==> h.is_read(),
        ensures
            final(self).wf(),
            forall|o: u64| o != id ==> #[trigger] final(self).held(o) == old(self).held(o),
            match r {
                None => final(self).held(id) is None,
                Some(q) => final(self).held(id) == Some(q.held(final(self).held(id)->0.pages)) && final(self).held(id)->0.pages.len() == q.pages
                    && q.pages > 0,
            },
            final(self).rest() == old(self).rest(),
            final(self).is_sure() == old(self).is_sure(),
            old(self).is_sure() && old(self).room() > 0 && old(self).lends(id) is Some ==> {
                &&& r == Some(Offer { pages: old(self).lends(id)->0.len() as u64, write: true, secure: false })
                &&& final(self).held(id)->0.pages == old(self).lends(id)->0
            },
            old(self).is_sure() ==> final(self).room() + 1 >= old(self).room() && forall|o: u64| #[trigger] final(self).lends(o) == old(self).lends(o),
    ;

    /// The next ranges of its list. Only forwards. None: the manager gave up, and the endpoint has nothing of it. Ours always
    /// answers. A manager at S-EL2 may not, and this contract would then not be true: Hafnium counts the share as retrieved
    /// until its list was read to the end, and before that it refuses `relinquish`, and Linux's reclaim. So whoever implements this
    /// for one has to ask again until the list is complete, or this trait needs a third state, retrieved but not readable.
    fn more(&mut self, id: u64, into: &mut [u64; PAGE_WORDS]) -> (n: Option<usize>)
        requires
            old(self).wf(),
            old(self).held(id) matches Some(h) && !h.is_read(),
        ensures
            final(self).wf(),
            forall|o: u64| o != id ==> #[trigger] final(self).held(o) == old(self).held(o),
            match n {
                None => final(self).held(id) is None,
                Some(n) => 0 < n <= PAGE_WORDS / 2 && gives(old(self).held(id)->0, final(self).held(id), final(into)@, n as int),
            },
            final(self).rest() == old(self).rest(),
            final(self).is_sure() == old(self).is_sure(),
            old(self).is_sure() ==> n is Some,
            old(self).is_sure() ==> final(self).room() >= old(self).room() && forall|o: u64| #[trigger] final(self).lends(o) == old(self).lends(o),
    ;

    /// Gives the memory back. Only after the whole list.
    fn relinquish(&mut self, id: u64)
        requires
            old(self).wf(),
            old(self).held(id) matches Some(h) && h.is_read(),
        ensures
            final(self).wf(),
            forall|o: u64| o != id ==> #[trigger] final(self).held(o) == old(self).held(o),
            final(self).held(id) is None,
            final(self).rest() == old(self).rest(),
            final(self).is_sure() == old(self).is_sure(),
            old(self).is_sure() ==> final(self).room() >= old(self).room() && forall|o: u64| #[trigger] final(self).lends(o) == old(self).lends(o),
    ;
}

impl Offer {
    pub open spec fn held(self, pages: Seq<u64>) -> Held {
        Held { pages, write: self.write, secure: self.secure, given: 0 }
    }
}

pub open spec fn gives(a: Held, z: Option<Held>, words: Seq<u64>, n: int) -> bool {
    &&& z matches Some(z) && z == Held { given: z.given, ..a } && a.given < z.given <= a.pages.len()
    &&& ranged(words, n) == a.pages.subrange(a.given as int, z->0.given as int)
}

pub open spec fn others_are_held<M: Manager + ?Sized>(a: &M, z: &M, id: u64) -> bool {
    forall|o: u64| o != id ==> #[trigger] z.held(o) == a.held(o)
}

/// A manager that is sure lends the same as before, and at most `n` more shares have used up its room.
pub open spec fn still_lends<M: Manager + ?Sized>(a: &M, z: &M, n: int) -> bool {
    &&& z.is_sure() == a.is_sure()
    &&& a.is_sure() ==> z.room() + n >= a.room() && forall|o: u64| #[trigger] z.lends(o) == a.lends(o)
}

pub open spec fn all_are_read<M: Manager + ?Sized>(a: &M) -> bool {
    forall|o: u64| #[trigger] a.held(o) matches Some(h) ==> h.is_read()
}

/// The promise. Whatever else happens to the manager between two of the three functions, for example because Linux shares
/// or reclaims something, the endpoint keeps what it has. For a manager of our own every other step is proven to do this.
/// For another one exactly this is assumed.
pub open spec fn keeps_promise<M: Manager + ?Sized>(a: &M, z: &M) -> bool {
    a.wf() ==> z.wf() && forall|o: u64| #[trigger] z.held(o) == a.held(o)
}

} // verus!
