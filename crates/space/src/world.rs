//! What there is: programs, who owns which page, what is shared, and what S-EL0 reaches with it. No code, only the
//! model and what follows from it. `spaces` is proven to keep its tables in step with it.
#[cfg(verus_only)]
use crate::hardware::*;
use vstd::prelude::*;

verus! {

/// The TA and its service.
pub const SPACES: usize = 2;
pub const TA: usize = 0;
pub const SERVICE: usize = 1;
/// Secure memory for programs: 2 MB.
pub const SECURE_PAGES: usize = 512;
/// Places for memory of Linux, one for each parameter. Each has a leaf table of its own.
pub const PLACES: usize = 4;
pub const PAGE: u64 = 4096;
/// All of S-EL0 lies in the second GB of the lower half. The first belongs to the kernel.
pub const USER: u64 = 0x4000_0000;
/// What one leaf table maps, in bytes and in pages. The first belongs to the program, the others to the places.
pub const REGION: u64 = 0x20_0000;
pub const REGION_PAGES: usize = 512;

/// A program in the image: whole pages of code, constants and first content of data, one after the other from `image` on.
/// Made by the build. In the address space comes: a page left out, code, constants, data, `zero` pages for memory
/// that starts as 0, a page left out, `stack` pages.
#[derive(Clone, Copy)]
pub struct Program {
    pub image: u64,
    pub code: usize,
    pub constants: usize,
    pub data: usize,
    /// For a service at least 2: the first two are its pages for input and output.
    pub zero: usize,
    pub stack: usize,
    pub entry: u64,
}

impl Program {
    /// Pages of its own.
    pub open spec fn own(self) -> int {
        self.data + self.zero + self.stack
    }

    pub open spec fn in_image(self) -> int {
        self.code + self.constants + self.data
    }

    /// Of the page left out below the stack, counted from `USER`.
    pub open spec fn gap(self) -> int {
        1 + self.in_image() + self.zero
    }

    /// The first address after the stack.
    pub open spec fn top(self) -> int {
        USER + (self.gap() + 1 + self.stack) * PAGE
    }

    /// Address of page `n` of its own.
    pub open spec fn own_at(self, n: int) -> int {
        USER + (1 + self.code + self.constants + n + if n < self.data + self.zero { 0int } else { 1 }) * PAGE
    }

    /// `image` is the part of the image where programs lie.
    pub open spec fn fits(self, image: (u64, u64)) -> bool {
        &&& self.image % PAGE == 0
        &&& image.0 <= self.image
        &&& self.image + self.in_image() * PAGE <= image.1
        &&& self.gap() + 1 + self.stack <= REGION_PAGES
        &&& self.stack > 0
        &&& self.entry % 4 == 0
        &&& USER + PAGE <= self.entry < USER + (1 + self.code) * PAGE
    }
}

/// Physical memory that S-EL0 can get to see.
pub ghost enum Memory {
    /// A page of a program in the image, by its address. Constant, and not secret.
    Image(int),
    Secure(int),
    /// A page of Linux, by its address.
    Normal(u64),
}

pub ghost enum Reach {
    Nothing,
    /// The part of the kernel. S-EL0 has no rights there. That is trusted: `memory.rs` of the image wrote these tables.
    Kernel,
    /// Cached, write-back, inner shareable. Non-secure for memory of Linux and only for that. Never executable at EL1.
    User { memory: Memory, write: bool, execute: bool },
    /// Something that this crate never sets up.
    Other,
}

/// Memory of Linux in one place.
pub ghost struct Shared {
    /// The registration, by its index in the table of the core.
    pub obj: int,
    pub pages: Seq<u64>,
    pub write: bool,
}

pub ghost struct World {
    /// `start` was called.
    pub ready: bool,
    pub image: (u64, u64),
    /// Where the secure pages and the tables lie, as `start` was told.
    pub pool: u64,
    pub tables: u64,
    /// The program of a space. None: the space is empty.
    pub program: Seq<Option<Program>>,
    /// The secure pages of a space: data, zeroed memory, stack. This is the record of who owns a page.
    pub own: Seq<Seq<int>>,
    pub shared: Seq<Seq<Option<Shared>>>,
}

pub open spec fn place_start(place: int) -> int {
    USER + (place + 1) * REGION
}

/// Address of page `i` of what leaf `k` maps.
pub open spec fn page_va(k: int, i: int) -> u64 {
    (USER + k * REGION + i * PAGE) as u64
}

/// How many pages of 4 KB hold `size` bytes from byte `offset` of the first.
pub open spec fn span(offset: int, size: int) -> int {
    (offset + size + PAGE - 1) / (PAGE as int)
}

impl World {
    /// What S-EL0 reaches at `va` in space `s`. This is the layout.
    pub open spec fn reach(self, s: int, va: u64) -> Reach {
        if va < USER {
            // Before `start` there are no tables.
            if self.ready { Reach::Kernel } else { Reach::Nothing }
        } else if !(0 <= s < SPACES) || self.program[s] is None {
            Reach::Nothing
        } else if va < USER + REGION {
            let p = self.program[s]->0;
            let n = (va - USER) / (PAGE as int) - 1;
            if n < 0 {
                Reach::Nothing
            } else if n < p.code + p.constants {
                Reach::User { memory: Memory::Image(p.image + n * PAGE), write: false, execute: n < p.code }
            } else if n < p.in_image() + p.zero {
                Reach::User { memory: Memory::Secure(self.own[s][n - p.code - p.constants]), write: true, execute: false }
            } else if p.gap() <= n < p.gap() + p.stack {
                Reach::User { memory: Memory::Secure(self.own[s][n - p.code - p.constants - 1]), write: true, execute: false }
            } else {
                Reach::Nothing
            }
        } else {
            let place = (va - USER) / (REGION as int) - 1;
            let n = (va - place_start(place)) / (PAGE as int);
            if place < PLACES && self.shared[s][place] is Some && n < self.shared[s][place]->0.pages.len() {
                let m = self.shared[s][place]->0;
                Reach::User { memory: Memory::Normal(m.pages[n]), write: m.write, execute: false }
            } else {
                Reach::Nothing
            }
        }
    }

    pub open spec fn owns(self, s: int, page: int) -> bool {
        self.own[s].contains(page)
    }

    pub open spec fn is_free(self, page: int) -> bool {
        0 <= page < SECURE_PAGES && forall|s: int| 0 <= s < SPACES ==> !#[trigger] self.owns(s, page)
    }

    /// The free pages in order. Who gets which follows from this alone.
    pub open spec fn free(self) -> Seq<int> {
        Seq::new(SECURE_PAGES as nat, |p: int| p).filter(|p: int| self.is_free(p))
    }

    /// True between any two steps.
    pub open spec fn sound(self) -> bool {
        &&& self.program.len() == SPACES && self.own.len() == SPACES && self.shared.len() == SPACES
        &&& forall|s: int| 0 <= s < SPACES ==> #[trigger] self.space_is_sound(s)
        // Each page has one owner, and lies in its space once.
        &&& forall|s: int, i: int, t: int, j: int|
            0 <= s < SPACES && 0 <= t < SPACES && 0 <= i < self.own[s].len() && 0 <= j < self.own[t].len() && #[trigger] self.own[s][i]
                == #[trigger] self.own[t][j] ==> s == t && i == j
    }

    pub open spec fn space_is_sound(self, s: int) -> bool {
        &&& self.shared[s].len() == PLACES
        &&& forall|i: int| 0 <= i < self.own[s].len() ==> 0 <= #[trigger] self.own[s][i] < SECURE_PAGES
        &&& match self.program[s] {
            Some(p) => self.ready && p.fits(self.image) && self.own[s].len() == p.own(),
            None => self.own[s].len() == 0 && forall|i: int| 0 <= i < PLACES ==> #[trigger] self.shared[s][i] is None,
        }
        &&& forall|i: int| 0 <= i < PLACES ==> (#[trigger] self.shared[s][i] matches Some(m) ==> m.pages.len() <= REGION_PAGES)
    }

    /// A buffer of a system call: S-EL0 may read, or also write, each byte itself, and it is not memory of Linux. So
    /// the kernel writes nothing to Linux on behalf of a TA.
    pub open spec fn allows(self, s: int, va: u64, len: int, write: bool) -> bool {
        &&& 0 <= s < SPACES
        &&& va + len <= u64::MAX
        &&& forall|a: int| va <= a < va + len ==> match #[trigger] self.reach(s, a as u64) {
            Reach::User { memory: Memory::Image(_), .. } => !write,
            Reach::User { memory: Memory::Secure(_), .. } => true,
            _ => false,
        }
    }

    /// Neither the pool nor the tables nor the programs have moved.
    pub open spec fn placed_as(self, z: World) -> bool {
        self.image == z.image && self.pool == z.pool && self.tables == z.tables
    }

    pub open spec fn unshared(self, s: int) -> World {
        World { shared: self.shared.update(s, Seq::new(PLACES as nat, |i: int| None)), ..self }
    }

    pub open spec fn ended(self, s: int) -> World {
        World { program: self.program.update(s, None), own: self.own.update(s, Seq::empty()), ..self.unshared(s) }
    }

    pub open spec fn built(self, s: int, p: Program) -> World {
        World { program: self.program.update(s, Some(p)), own: self.own.update(s, self.free().take(p.own())), ..self }
    }

    pub open spec fn sharing(self, s: int, place: int, m: Shared) -> World {
        World { shared: self.shared.update(s, self.shared[s].update(place, Some(m))), ..self }
    }

    pub open spec fn flush_of(self, s: int) -> Done {
        Done::Flushed { asid: asid(s), tables: |va: u64| self.reach(s, va) }
    }

    /// The end of a space, in this order: the tables are empty, the TLBs forget, each page is cleared.
    pub open spec fn end_of(self, s: int) -> Seq<Done> {
        seq![self.ended(s).flush_of(s)] + Seq::new(self.own[s].len(), |i: int| Done::Cleared { page: self.own[s][i] })
    }

    /// The first content of a space. Its other pages are clear already.
    pub open spec fn start_of(self, s: int, p: Program) -> Seq<Done> {
        Seq::new(p.data as nat, |i: int| Done::Filled { page: self.free()[i], image: p.image + (p.code + p.constants + i) * PAGE })
    }

    /// For each address in each space: nothing, the kernel without rights, constant pages of the program, own pages, or
    /// pages of Linux that are shared now. Never writable and executable, and only code of the program is executable.
    pub proof fn space_reaches_only_its_own(self, s: int, va: u64)
        requires
            self.sound(),
        ensures
            match self.reach(s, va) {
                Reach::Nothing | Reach::Kernel => true,
                Reach::User { memory: Memory::Image(at), write, execute } => {
                    &&& self.program[s] matches Some(p) && p.image <= at < p.image + (p.code + p.constants) * PAGE
                    &&& self.image.0 <= at && at + PAGE <= self.image.1
                    &&& !write
                    &&& execute ==> at < self.program[s]->0.image + self.program[s]->0.code * PAGE
                },
                Reach::User { memory: Memory::Secure(page), execute, .. } => 0 <= page < SECURE_PAGES && self.owns(s, page) && !execute,
                Reach::User { memory: Memory::Normal(page), write, execute } => !execute && exists|i: int|
                    0 <= i < PLACES && (#[trigger] self.shared[s][i] matches Some(m) && m.pages.contains(page) && write == m.write),
                Reach::Other => false,
            },
    {
        if va >= USER && 0 <= s < SPACES && self.program[s] is Some {
            assert(self.space_is_sound(s));
            let p = self.program[s]->0;
            if va < USER + REGION {
                let n = (va - USER) / (PAGE as int) - 1;
                if 0 <= n < p.code + p.constants {
                    assert(n * PAGE + PAGE <= p.in_image() * PAGE) by (nonlinear_arith)
                        requires
                            n + 1 <= p.in_image(),
                    ;
                    assert((n + 1) * PAGE <= (p.code + p.constants) * PAGE) by (nonlinear_arith)
                        requires
                            n + 1 <= p.code + p.constants,
                    ;
                    assert(n < p.code ==> n * PAGE < p.code * PAGE) by (nonlinear_arith);
                    assert(n * PAGE >= 0) by (nonlinear_arith)
                        requires
                            n >= 0,
                    ;
                } else if n >= 0 && self.reach(s, va) is User {
                    let i = if n < p.in_image() + p.zero { n - p.code - p.constants } else { n - p.code - p.constants - 1 };
                    assert(0 <= i < self.own[s].len());
                    assert(self.own[s].contains(self.own[s][i]));
                }
            } else {
                let place = (va - USER) / (REGION as int) - 1;
                if self.reach(s, va) is User {
                    let n = (va - place_start(place)) / (PAGE as int);
                    assert(self.shared[s][place]->0.pages.contains(self.shared[s][place]->0.pages[n]));
                }
            }
        }
    }

    pub proof fn page_has_one_owner(self, s: int, t: int, page: int)
        requires
            self.sound(),
            0 <= s < SPACES,
            0 <= t < SPACES,
            self.owns(s, page),
            self.owns(t, page),
        ensures
            s == t,
    {
        let i = choose|i: int| 0 <= i < self.own[s].len() && self.own[s][i] == page;
        let j = choose|j: int| 0 <= j < self.own[t].len() && self.own[t][j] == page;
        assert(self.own[s][i] == self.own[t][j]);
    }
}

/// The ASID of a space. The processor knows a space only by it: that is what it marks an entry of the TLB with.
pub open spec fn asid(s: int) -> int {
    s + 1
}

pub fn asid_of(s: usize) -> (r: u64)
    requires
        s < SPACES,
    ensures
        r == asid(s as int),
{
    s as u64 + 1
}

/// No space uses the entries of another, nor those of the kernel, which has 0. Eight bits are enough, so it does not matter
/// that `TCR` asks for no more.
pub proof fn asids_are_apart(s: int, t: int)
    requires
        0 <= s < SPACES,
        0 <= t < SPACES,
        s != t,
    ensures
        asid(s) != asid(t),
        0 < asid(s) < 0x100,
{
}

/// Whether a TLB may hold an entry: for this ASID and address, leading there.
pub type Tlb = spec_fn(int, u64, Reach) -> bool;

/// No TLB knows anything that the tables do not say now.
pub open spec fn up_to_date(tlb: Tlb, w: World) -> bool {
    forall|s: int, va: u64, r: Reach| 0 <= s < SPACES && #[trigger] tlb(asid(s), va, r) ==> r == w.reach(s, va)
}

/// Every entry that `a` had is still there.
pub open spec fn grows(a: World, b: World, s: int) -> bool {
    forall|va: u64| !(#[trigger] a.reach(s, va) is Nothing) ==> b.reach(s, va) == a.reach(s, va)
}

/// A step from `a` to `b`. If it took entries from a space, it then flushed it, with the tables as they are in `b`.
pub open spec fn flushed_after_removal(a: World, b: World, added: Seq<Done>) -> bool {
    forall|s: int| 0 <= s < SPACES ==> #[trigger] grows(a, b, s) || added.contains(b.flush_of(s))
}

/// What TLBs may hold after such a step: what they held if nobody flushed that ASID, and anything that the tables of a
/// space with this ASID say. What they learn before the flush is gone. A TLB never holds an entry for nothing.
pub open spec fn tlb_after(old: Tlb, b: World, added: Seq<Done>) -> Tlb {
    |n: int, va: u64, r: Reach| !(r is Nothing) && (is_learned(b, n, va, r) || old(n, va, r) && !is_flushed(b, n, added))
}

/// S-EL0 runs under the root of a space together with its ASID, see `Spaces::root`.
pub open spec fn is_learned(b: World, n: int, va: u64, r: Reach) -> bool {
    exists|s: int| 0 <= s < SPACES && #[trigger] asid(s) == n && r == b.reach(s, va)
}

pub open spec fn is_flushed(b: World, n: int, added: Seq<Done>) -> bool {
    exists|s: int| 0 <= s < SPACES && #[trigger] asid(s) == n && added.contains(b.flush_of(s))
}

/// So no TLB leads to a page that a space has lost.
pub proof fn old_entries_are_gone(old: Tlb, a: World, b: World, added: Seq<Done>)
    requires
        up_to_date(old, a),
        flushed_after_removal(a, b, added),
    ensures
        up_to_date(tlb_after(old, b, added), b),
{
    assert forall|s: int, va: u64, r: Reach| 0 <= s < SPACES && #[trigger] tlb_after(old, b, added)(asid(s), va, r) implies r == b.reach(s, va) by {
        if r != b.reach(s, va) {
            if is_learned(b, asid(s), va, r) {
                let t = choose|t: int| 0 <= t < SPACES && #[trigger] asid(t) == asid(s) && r == b.reach(t, va);
                asids_are_apart(s, t);
            }
            assert(old(asid(s), va, r));
            assert(grows(a, b, s));
        }
    }
}

/// Who loses a page gets it cleared, in this very step. `is_clear` of the whole log would also hold if the page was cleared
/// once before the space got it: what S-EL0 writes is in no log.
pub open spec fn cleared_when_freed(a: World, b: World, added: Seq<Done>) -> bool {
    forall|page: int| #[trigger] b.is_free(page) && !a.is_free(page) ==> is_clear(added, page)
}

/// A space that has a program before and after the step keeps its pages, and nobody clears or fills one.
pub open spec fn memory_stays(a: World, b: World, added: Seq<Done>) -> bool {
    forall|s: int| 0 <= s < SPACES && #[trigger] a.program[s] is Some && b.program[s] is Some ==> {
        &&& b.own[s] == a.own[s]
        &&& forall|i: int| 0 <= i < added.len() ==> match #[trigger] added[i] {
            Done::Cleared { page } | Done::Filled { page, .. } => !a.owns(s, page),
            _ => true,
        }
    }
}

/// The last thing that the kernel did to a page was to clear it.
pub open spec fn is_clear(log: Seq<Done>, page: int) -> bool {
    exists|i: int| 0 <= i < log.len() && #[trigger] log[i] == (Done::Cleared { page }) && forall|j: int| i < j < log.len() ==> !#[trigger] touches(log[j], page)
}

pub open spec fn touches(d: Done, page: int) -> bool {
    match d {
        Done::Filled { page: p, .. } => p == page,
        Done::CopiedIn { page: p, .. } => p == page,
        _ => false,
    }
}

/// Nobody finds anything in a free page. True between any two steps.
pub open spec fn free_pages_are_clear(w: World, log: Seq<Done>) -> bool {
    w.ready ==> forall|page: int| #[trigger] w.is_free(page) ==> is_clear(log, page)
}

/// The pages of one piece of memory of Linux, wherever the transport keeps them.
pub trait PageList {
    spec fn pages(&self) -> Seq<u64>;

    /// Each is normal memory. For SMC this follows from the registry, for FF-A from what is assumed of the manager.
    spec fn good(&self) -> bool;

    fn page(&self, i: u64) -> (r: u64)
        requires
            self.good(),
            i < self.pages().len(),
        ensures
            r == self.pages()[i as int],
            r % PAGE == 0,
            r < 0x1_0000_0000_0000,
    ;
}

/// What the last thing done to a page was does not change by steps that leave the page alone.
pub proof fn clear_stays(log: Seq<Done>, more: Seq<Done>, page: int)
    requires
        is_clear(log, page),
        forall|j: int| 0 <= j < more.len() ==> !#[trigger] touches(more[j], page),
    ensures
        is_clear(log + more, page),
{
    let i = choose|i: int|
        0 <= i < log.len() && #[trigger] log[i] == (Done::Cleared { page }) && forall|j: int| i < j < log.len() ==> !#[trigger] touches(log[j], page);
    let all = log + more;
    assert(all[i] == log[i]);
    assert forall|j: int| i < j < all.len() implies !#[trigger] touches(all[j], page) by {
        if j < log.len() {
            assert(!touches(log[j], page));
        } else {
            assert(!touches(more[j - log.len()], page));
        }
    }
}

/// For steps that copy, print, flush or share: they fill no free page, and nobody gets or loses one.
pub proof fn free_pages_stay_clear(a: World, b: World, log: Seq<Done>, more: Seq<Done>)
    requires
        free_pages_are_clear(a, log),
        b.own == a.own,
        b.ready ==> a.ready,
        forall|j: int, page: int| 0 <= j < more.len() && #[trigger] touches(more[j], page) ==> !a.is_free(page),
    ensures
        free_pages_are_clear(b, log + more),
{
    a.is_like(b);
    if b.ready {
        assert forall|page: int| #[trigger] b.is_free(page) implies is_clear(log + more, page) by {
            assert(a.is_free(page));
            clear_stays(log, more, page);
        }
    }
}

impl World {
    /// The free pages below `n`.
    pub(crate) open spec fn free_below(self, n: int) -> Seq<int> {
        Seq::new(n as nat, |p: int| p).filter(|p: int| self.is_free(p))
    }

    pub(crate) proof fn free_is_free_below(self)
        ensures
            self.free() == self.free_below(SECURE_PAGES as int),
    {
    }

    pub(crate) proof fn free_below_grows(self, n: int)
        requires
            n >= 0,
        ensures
            self.free_below(n + 1) == if self.is_free(n) { self.free_below(n).push(n) } else { self.free_below(n) },
    {
        reveal(Seq::filter);
        assert(Seq::new((n + 1) as nat, |p: int| p).drop_last() =~= Seq::new(n as nat, |p: int| p));
    }

    /// Exactly the free pages, in order, each once.
    pub(crate) proof fn free_below_is_right(self, n: int)
        requires
            n >= 0,
        ensures
            self.free_below(n).len() <= n,
            forall|i: int| 0 <= i < self.free_below(n).len() ==> 0 <= #[trigger] self.free_below(n)[i] < n && self.is_free(self.free_below(n)[i]),
            forall|i: int, j: int| 0 <= i < j < self.free_below(n).len() ==> #[trigger] self.free_below(n)[i] < #[trigger] self.free_below(n)[j],
            forall|p: int| 0 <= p < n && #[trigger] self.is_free(p) ==> self.free_below(n).contains(p),
        decreases n,
    {
        if n == 0 {
            reveal(Seq::filter);
        } else {
            self.free_below_is_right(n - 1);
            self.free_below_grows(n - 1);
            let a = self.free_below(n - 1);
            let b = self.free_below(n);
            assert forall|p: int| 0 <= p < n && #[trigger] self.is_free(p) implies b.contains(p) by {
                if p == n - 1 {
                    assert(b[b.len() - 1] == p);
                } else {
                    let i = choose|i: int| 0 <= i < a.len() && a[i] == p;
                    assert(b[i] == p);
                }
            }
        }
    }

    pub(crate) proof fn free_below_is_prefix(self, n: int, m: int)
        requires
            0 <= n <= m,
        ensures
            self.free_below(n).len() <= self.free_below(m).len(),
            self.free_below(n) == self.free_below(m).take(self.free_below(n).len() as int),
        decreases m - n,
    {
        if n < m {
            self.free_below_is_prefix(n, m - 1);
            self.free_below_grows(m - 1);
        }
        assert(self.free_below(n) =~= self.free_below(m).take(self.free_below(n).len() as int));
    }

    /// Exactly the free pages, each once.
    pub proof fn free_is_right(self)
        ensures
            self.free().no_duplicates(),
            forall|p: int| #[trigger] self.free().contains(p) <==> self.is_free(p),
    {
        self.free_below_is_right(SECURE_PAGES as int);
        self.free_is_free_below();
        assert forall|p: int| #[trigger] self.free().contains(p) implies self.is_free(p) by {
            let i = choose|i: int| 0 <= i < self.free().len() && self.free()[i] == p;
            assert(self.is_free(self.free()[i]));
        }
    }

    /// Every page is free or has an owner. So a program that fits once always fits again.
    pub proof fn pages_add_up(self)
        requires
            self.sound(),
        ensures
            self.free().len() + self.own[TA as int].len() + self.own[SERVICE as int].len() == SECURE_PAGES,
    {
        broadcast use Seq::to_set_ensures;
        self.free_is_right();
        assert(self.space_is_sound(0) && self.space_is_sound(1));
        let f = self.free();
        let a = self.own[0];
        let b = self.own[1];
        assert(a.no_duplicates());
        assert(b.no_duplicates());
        f.unique_seq_to_set();
        a.unique_seq_to_set();
        b.unique_seq_to_set();
        let ab = a.to_set().union(b.to_set());
        assert forall|p: int| !(#[trigger] a.to_set().contains(p) && b.to_set().contains(p)) by {
            if self.owns(0, p) && self.owns(1, p) {
                self.page_has_one_owner(0, 1, p);
            }
        }
        vstd::set_lib::lemma_set_disjoint_lens(a.to_set(), b.to_set());
        assert forall|p: int| !(#[trigger] f.to_set().contains(p) && ab.contains(p)) by {
            if self.is_free(p) {
                assert(!self.owns(0, p) && !self.owns(1, p));
            }
        }
        vstd::set_lib::lemma_set_disjoint_lens(f.to_set(), ab);
        vstd::set_lib::lemma_int_range(0, SECURE_PAGES as int);
        assert forall|p: int| #[trigger] f.to_set().union(ab).contains(p) <==> 0 <= p < SECURE_PAGES by {
            if self.owns(0, p) || self.owns(1, p) {
                assert(0 <= p < SECURE_PAGES);
            } else if 0 <= p < SECURE_PAGES {
                assert forall|s: int| 0 <= s < SPACES implies !#[trigger] self.owns(s, p) by {}
                assert(self.is_free(p));
            }
        }
        assert(f.to_set().union(ab) =~= vstd::set_lib::set_int_range(0, SECURE_PAGES as int));
    }

    /// Whether a byte is within reach depends only on its page.
    pub(crate) proof fn pages_are_whole(self, s: int, a: u64, b: u64)
        requires
            a / PAGE == b / PAGE,
        ensures
            self.reach(s, a) == self.reach(s, b),
    {
        let a = a as int;
        let b = b as int;
        if a >= USER && b >= USER {
            assert((a - USER) / (PAGE as int) == (b - USER) / (PAGE as int));
            assert((a - USER) / (REGION as int) == (b - USER) / (REGION as int));
            let place = (a - USER) / (REGION as int) - 1;
            assert((a - place_start(place)) / (PAGE as int) == (b - place_start(place)) / (PAGE as int));
        }
    }

    pub(crate) proof fn reach_of_place(self, s: int, place: int, i: int)
        requires
            0 <= s < SPACES,
            0 <= place < PLACES,
            0 <= i < REGION_PAGES,
        ensures
            self.program[s] is Some && self.shared[s][place] is Some && i < self.shared[s][place]->0.pages.len() ==> self.reach(s, page_va(place + 1, i))
                == (Reach::User { memory: Memory::Normal(self.shared[s][place]->0.pages[i]), write: self.shared[s][place]->0.write, execute: false }),
            !(self.program[s] is Some && self.shared[s][place] is Some && i < self.shared[s][place]->0.pages.len()) ==> self.reach(
                s,
                page_va(place + 1, i),
            ) is Nothing,
    {
        let va = page_va(place + 1, i);
        assert(va == USER + (place + 1) * REGION + i * PAGE);
        assert((va - USER) / (REGION as int) - 1 == place);
        assert((va - place_start(place)) / (PAGE as int) == i);
    }

    /// Who owns what is the same, so what is free is too.
    pub(crate) proof fn is_like(self, z: World)
        requires
            self.own == z.own,
        ensures
            forall|p: int| #[trigger] self.is_free(p) == z.is_free(p),
    {
        assert forall|p: int| #[trigger] self.is_free(p) == z.is_free(p) by {
            assert forall|s: int| #[trigger] self.owns(s, p) == z.owns(s, p) by {}
            assert forall|s: int| #[trigger] z.owns(s, p) == self.owns(s, p) by {}
        }
    }

    pub(crate) proof fn build_is_sound(self, s: int, p: Program)
        requires
            self.sound(),
            self.ready,
            0 <= s < SPACES,
            self.program[s] is None,
            p.fits(self.image),
            self.free().len() >= p.own(),
        ensures
            self.built(s, p).sound(),
    {
        let b = self.built(s, p);
        self.free_below_is_right(SECURE_PAGES as int);
        self.free_is_free_below();
        assert forall|t: int| 0 <= t < SPACES implies #[trigger] b.space_is_sound(t) by {
            assert(self.space_is_sound(t));
        }
        assert forall|t: int, i: int, u: int, j: int|
            0 <= t < SPACES && 0 <= u < SPACES && 0 <= i < b.own[t].len() && 0 <= j < b.own[u].len() && #[trigger] b.own[t][i]
                == #[trigger] b.own[u][j] implies t == u && i == j by {
            if t == s && u == s {
                assert(self.free()[i] == self.free()[j]);
            } else if t == s {
                assert(self.is_free(self.free()[i]));
                assert(self.owns(u, self.own[u][j]));
            } else if u == s {
                assert(self.is_free(self.free()[j]));
                assert(self.owns(t, self.own[t][i]));
            } else {
                assert(self.own[t][i] == self.own[u][j]);
            }
        }
    }

    pub(crate) proof fn free_after_build(self, s: int, p: Program, page: int)
        requires
            self.sound(),
            0 <= s < SPACES,
            self.program[s] is None,
        ensures
            self.built(s, p).is_free(page) == (self.is_free(page) && !self.free().take(p.own()).contains(page)),
    {
        let b = self.built(s, p);
        assert(self.space_is_sound(s));
        assert(!self.owns(s, page));
        assert(b.owns(s, page) == self.free().take(p.own()).contains(page));
        assert forall|t: int| 0 <= t < SPACES && t != s implies #[trigger] b.owns(t, page) == self.owns(t, page) by {}
        if b.is_free(page) {
            assert forall|t: int| 0 <= t < SPACES implies !#[trigger] self.owns(t, page) by {
                assert(!b.owns(t, page));
            }
            assert(!b.owns(s, page));
        }
        if self.is_free(page) && !b.owns(s, page) {
            assert forall|t: int| 0 <= t < SPACES implies !#[trigger] b.owns(t, page) by {
                assert(!self.owns(t, page));
            }
        }
    }

    pub(crate) proof fn end_is_sound(self, s: int)
        requires
            self.sound(),
            0 <= s < SPACES,
        ensures
            self.ended(s).sound(),
    {
        let b = self.ended(s);
        assert forall|t: int| 0 <= t < SPACES implies #[trigger] b.space_is_sound(t) by {
            assert(self.space_is_sound(t));
        }
        assert forall|t: int, i: int, u: int, j: int|
            0 <= t < SPACES && 0 <= u < SPACES && 0 <= i < b.own[t].len() && 0 <= j < b.own[u].len() && #[trigger] b.own[t][i]
                == #[trigger] b.own[u][j] implies t == u && i == j by {
            assert(self.own[t][i] == self.own[u][j]);
        }
    }

    /// Once space `s` is gone, nobody owns what was its page `i`.
    pub(crate) proof fn page_is_gone(self, s: int, t: int, i: int)
        requires
            self.sound(),
            0 <= s < SPACES,
            0 <= t < SPACES,
            0 <= i < self.own[s].len(),
        ensures
            !self.ended(s).owns(t, self.own[s][i]),
    {
        let b = self.ended(s);
        if b.owns(t, self.own[s][i]) {
            let j = choose|j: int| 0 <= j < b.own[t].len() && b.own[t][j] == self.own[s][i];
            assert(self.own[t][j] == self.own[s][i]);
        }
    }

    /// What was free stays clear, and what the space had is clear now.
    pub(crate) proof fn clear_after_end(self, s: int, log: Seq<Done>, page: int)
        requires
            self.sound(),
            self.ready,
            free_pages_are_clear(self, log),
            0 <= s < SPACES,
            self.ended(s).is_free(page),
        ensures
            is_clear(log + self.end_of(s), page),
    {
        let end = self.end_of(s);
        self.free_after_end(s, page);
        if self.is_free(page) {
            assert(is_clear(log, page));
            clear_stays(log, end, page);
        } else {
            let j = choose|j: int| 0 <= j < self.own[s].len() && #[trigger] self.own[s][j] == page;
            let all = log + end;
            assert(end[1 + j] == (Done::Cleared { page }));
            assert(all[log.len() + 1 + j] == (Done::Cleared { page }));
            assert forall|n: int| log.len() + 1 + j < n < all.len() implies !#[trigger] touches(all[n], page) by {
                assert(all[n] == end[n - log.len()]);
            }
        }
    }

    pub(crate) proof fn free_after_end(self, s: int, page: int)
        requires
            self.sound(),
            0 <= s < SPACES,
            0 <= page < SECURE_PAGES,
        ensures
            self.ended(s).is_free(page) == (self.is_free(page) || exists|j: int| 0 <= j < self.own[s].len() && #[trigger] self.own[s][j] == page),
    {
        let b = self.ended(s);
        assert forall|t: int| 0 <= t < SPACES && t != s implies #[trigger] b.owns(t, page) == self.owns(t, page) by {}
        assert(!b.owns(s, page));
        if self.owns(s, page) {
            let j = choose|j: int| 0 <= j < self.own[s].len() && self.own[s][j] == page;
            assert forall|t: int| 0 <= t < SPACES implies !#[trigger] b.owns(t, page) by {
                self.page_is_gone(s, t, j);
            }
        } else if b.is_free(page) {
            assert forall|t: int| 0 <= t < SPACES implies !#[trigger] self.owns(t, page) by {
                assert(!b.owns(t, page));
            }
        } else {
            assert(!self.is_free(page)) by {
                let t = choose|t: int| 0 <= t < SPACES && #[trigger] b.owns(t, page);
                assert(self.owns(t, page));
            }
        }
    }
}

/// The pages that `size` bytes from byte `offset` of a registration touch.
pub open spec fn shared_part(obj: int, pages: Seq<u64>, offset: u64, size: u64, write: bool) -> Shared {
    let first = offset / PAGE;
    Shared { obj, pages: pages.subrange(first as int, first + span((offset % PAGE) as int, size as int)), write }
}

/// Each step of this crate keeps TLBs up to date.
pub proof fn steps_flush(a: World, s: int, p: Program, place: int, m: Shared)
    requires
        a.sound(),
        0 <= s < SPACES,
        0 <= place < PLACES,
    ensures
        a.program[s] is None ==> flushed_after_removal(a, a.built(s, p), a.start_of(s, p)),
        a.shared[s][place] is None ==> flushed_after_removal(a, a.sharing(s, place, m), Seq::empty()),
        flushed_after_removal(a, a.unshared(s), seq![a.unshared(s).flush_of(s)]),
        flushed_after_removal(a, a.ended(s), a.end_of(s)),
{
    let b = a.built(s, p);
    assert(a.space_is_sound(s));
    if a.program[s] is None {
        assert forall|t: int| 0 <= t < SPACES implies #[trigger] grows(a, b, t) by {}
    }
    let c = a.sharing(s, place, m);
    if a.shared[s][place] is None {
        assert forall|t: int| 0 <= t < SPACES implies #[trigger] grows(a, c, t) by {}
    }
    let d = a.unshared(s);
    assert(seq![d.flush_of(s)][0] == d.flush_of(s));
    assert forall|t: int| 0 <= t < SPACES implies #[trigger] grows(a, d, t) || seq![d.flush_of(s)].contains(d.flush_of(t)) by {
        if t != s {
            assert(grows(a, d, t));
        }
    }
    let e = a.ended(s);
    assert(a.end_of(s)[0] == e.flush_of(s));
    assert forall|t: int| 0 <= t < SPACES implies #[trigger] grows(a, e, t) || a.end_of(s).contains(e.flush_of(t)) by {
        if t != s {
            assert(grows(a, e, t));
        }
    }
}

} // verus!
