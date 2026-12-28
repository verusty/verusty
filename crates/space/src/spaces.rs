//! Address spaces of S-EL0 and the secure memory in them.
//!
//! `World` in `world.rs` says what there is. What S-EL0 reaches is a function of it, `World::reach`, and the tables are
//! proven to say the same, `Spaces::tables_say_the_same`.
use crate::hardware::*;
use crate::tables::*;
use vstd::prelude::*;

verus! {

pub use crate::world::*;

/// Tables of one space, in this order: its root, one of level 2, one leaf for the program and one for each place.
pub const LEAVES: usize = 1 + PLACES;
pub const TABLES_EACH: usize = 2 + LEAVES;
pub const TABLES: usize = SPACES * TABLES_EACH;

pub open spec fn address_of(memory: Memory, pool: u64) -> u64 {
    match memory {
        Memory::Image(at) => at as u64,
        Memory::Secure(page) => (pool + page * PAGE) as u64,
        Memory::Normal(page) => page,
    }
}

/// The entry of a leaf that lets S-EL0 reach `r`, and nothing else.
spec fn entry_for(r: Reach, pool: u64) -> u64 {
    match r {
        Reach::User { memory, write, execute } => page_entry(address_of(memory, pool), memory is Normal, write, execute),
        _ => 0,
    }
}

/// `n` bytes from `a` and `m` bytes from `b` have none in common.
pub open spec fn apart(a: u64, n: int, b: u64, m: int) -> bool {
    a + n <= b || b + m <= a
}

/// What `start` accepts. The tables, the pool and the programs lie in three different parts of the address space of 48
/// bits. Otherwise S-EL0 could write its own tables, or the code of a program.
pub open spec fn can_start(tables: u64, pool: u64, kernel: u64, image: (u64, u64)) -> bool {
    &&& tables % PAGE == 0 && tables + TABLES * PAGE <= ADDRESSES
    &&& pool % PAGE == 0 && pool != 0 && pool + SECURE_PAGES * PAGE <= ADDRESSES
    &&& is_table(kernel)
    &&& image.0 <= image.1 <= ADDRESSES
    &&& apart(tables, TABLES * PAGE, pool, SECURE_PAGES * PAGE)
    &&& apart(tables, TABLES * PAGE, image.0, image.1 - image.0)
    &&& apart(pool, SECURE_PAGES * PAGE, image.0, image.1 - image.0)
}

/// Each shared page is the address of a page.
spec fn pages_are_good(w: World) -> bool {
    forall|s: int, place: int, i: int|
        0 <= s < SPACES && 0 <= place < PLACES && w.shared[s][place] is Some && 0 <= i < w.shared[s][place]->0.pages.len() ==> {
            &&& #[trigger] w.shared[s][place]->0.pages[i] % PAGE == 0
            &&& w.shared[s][place]->0.pages[i] < ADDRESSES
        }
}

/// All tables of S-EL0, and who owns its memory. In static memory. Only this crate writes the tables.
///
/// The tables come first, each in a page of its own, since the hardware reads them. Root and level 2 are written once, by
/// `start`. After that only entries of leaves change, from invalid to valid or back.
#[repr(C, align(4096))]
pub struct Spaces {
    tables: [[u64; ENTRIES]; TABLES],
    at: u64,
    kernel: u64,
    pool: u64,
    image: (u64, u64),
    ready: bool,
    program: [Option<Program>; SPACES],
    /// The secure pages of a space, in the order of `World::own`.
    own: [[u16; SECURE_PAGES]; SPACES],
    /// Whether a secure page has an owner.
    used: [bool; SECURE_PAGES],
    /// How many pages each place shows.
    shown: [[usize; PLACES]; SPACES],
    shared: Ghost<Seq<Seq<Option<Shared>>>>,
}

impl Spaces {
    spec fn own_of(&self, s: int) -> Seq<int> {
        Seq::new(
            match self.program@[s] {
                Some(p) => p.own() as nat,
                None => 0,
            },
            |i: int| self.own@[s]@[i] as int,
        )
    }

    pub closed spec fn view(&self) -> World {
        World {
            ready: self.ready,
            image: self.image,
            pool: self.pool,
            tables: self.at,
            program: self.program@,
            own: Seq::new(SPACES as nat, |s: int| self.own_of(s)),
            shared: self.shared@,
        }
    }

    /// What the hardware finds, once this structure has its final place.
    pub closed spec fn in_memory(&self) -> InMemory {
        InMemory {
            tables: Seq::new(TABLES as nat, |t: int| self.tables@[t]@),
            at: self.at,
            kernel: self.kernel,
            pool: self.pool,
            image: self.image,
        }
    }

    pub closed spec fn root_at(&self, s: int) -> u64 {
        (self.at + s * TABLES_EACH * PAGE) as u64
    }

    pub closed spec fn pool_at(&self) -> u64 {
        self.pool
    }

    /// Address of the first table.
    pub closed spec fn tables_at(&self) -> u64 {
        self.at
    }

    /// The address of the pool is set. Before that nobody can reach a secure page.
    pub open spec fn placed(&self) -> bool {
        self.pool_at() != 0 && self.pool_at() % PAGE == 0 && self.pool_at() + SECURE_PAGES * PAGE <= ADDRESSES
    }

    /// What the hardware makes of the tables: a walk from the root of space `s`, as `window::walk` at stage 1.
    pub open spec fn walk(&self, s: int, va: u64) -> Reach {
        if 0 <= s < SPACES {
            self.in_memory().walk(self.root_at(s), va)
        } else {
            Reach::Nothing
        }
    }

    spec fn top(&self, s: int, i: int) -> u64 {
        self.tables@[s * TABLES_EACH]@[i]
    }

    spec fn middle(&self, s: int, i: int) -> u64 {
        self.tables@[s * TABLES_EACH + 1]@[i]
    }

    spec fn leaf(&self, s: int, k: int, i: int) -> u64 {
        self.tables@[s * TABLES_EACH + 2 + k]@[i]
    }

    /// Address of table `t`.
    spec fn table(&self, t: int) -> u64 {
        (self.at + t * PAGE) as u64
    }

    /// The part of the tables that never changes. `ready`: after `start`.
    spec fn linked(&self, ready: bool) -> bool {
        if ready {
            &&& can_start(self.at, self.pool, self.kernel, self.image)
            &&& forall|s: int, i: int|
                0 <= s < SPACES && 0 <= i < ENTRIES ==> #[trigger] self.top(s, i) == if i == 0 {
                    self.kernel
                } else if i == 1 {
                    table_entry(self.table(s * TABLES_EACH + 1))
                } else {
                    0
                }
            &&& forall|s: int, i: int|
                0 <= s < SPACES && 0 <= i < ENTRIES ==> #[trigger] self.middle(s, i) == if i < LEAVES {
                    table_entry(self.table(s * TABLES_EACH + 2 + i))
                } else {
                    0
                }
        } else {
            &&& self.at == 0 && self.pool == 0
            &&& forall|s: int, i: int| 0 <= s < SPACES && 0 <= i < ENTRIES ==> #[trigger] self.top(s, i) == 0
            &&& forall|s: int, i: int| 0 <= s < SPACES && 0 <= i < ENTRIES ==> #[trigger] self.middle(s, i) == 0
        }
    }

    /// The part that does: each entry is what `w` asks for.
    spec fn leaves_say(&self, w: World) -> bool {
        forall|s: int, k: int, i: int|
            0 <= s < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES ==> #[trigger] self.leaf(s, k, i) == entry_for(w.reach(s, page_va(k, i)), self.pool)
    }

    spec fn records_agree(&self) -> bool {
        &&& forall|page: int| 0 <= page < SECURE_PAGES ==> #[trigger] self.used@[page] == !self@.is_free(page)
        &&& forall|s: int, place: int|
            0 <= s < SPACES && 0 <= place < PLACES ==> #[trigger] self.shown@[s]@[place] == match self.shared@[s][place] {
                Some(m) => m.pages.len(),
                None => 0,
            }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self@.sound()
        &&& pages_are_good(self@)
        &&& self.records_agree()
        &&& self.linked(self.ready)
        &&& self.leaves_say(self@)
    }

    /// The tables lead where `w` says. Used also between two steps, when the records are not `w` yet or no longer.
    proof fn walk_says(&self, w: World)
        requires
            w.sound(),
            pages_are_good(w),
            w.image == self.image,
            self.linked(w.ready),
            self.leaves_say(w),
        ensures
            forall|s: int, va: u64| 0 <= s < SPACES ==> #[trigger] self.walk(s, va) == w.reach(s, va),
    {
        assert forall|s: int, va: u64| 0 <= s < SPACES implies #[trigger] self.walk(s, va) == w.reach(s, va) by {
            self.walk_says_at(w, s, va);
        }
    }

    proof fn walk_says_at(&self, w: World, s: int, va: u64)
        requires
            0 <= s < SPACES,
            w.sound(),
            pages_are_good(w),
            w.image == self.image,
            self.linked(w.ready),
            self.leaves_say(w),
        ensures
            self.walk(s, va) == w.reach(s, va),
    {
        let m = self.in_memory();
        zero_leads_nowhere(m);
        assert(w.space_is_sound(s));
        if va < WALK_END {
            let i1 = va as int / ROOT_SPAN as int;
            assert(0 <= i1 < ENTRIES);
            let t = s * TABLES_EACH;
            assert(self.root_at(s) == self.table(t));
            self.fetches(t, i1);
            assert(m.tables[t][i1] == self.top(s, i1));
            if w.ready && i1 == 1 {
                let k = va as int / REGION as int % ENTRIES as int;
                let i = va as int / PAGE as int % ENTRIES as int;
                table_entry_leads_there(self.table(t + 1));
                // Not the kernel's part, whatever the entry says.
                assert(va >= USER);
                self.fetches(t + 1, k);
                assert(m.tables[t + 1][k] == self.middle(s, k));
                assert(k == (va - USER) / (REGION as int));
                if k < LEAVES {
                    table_entry_leads_there(self.table(t + 2 + k));
                    self.fetches(t + 2 + k, i);
                    assert(m.tables[t + 2 + k][i] == self.leaf(s, k, i));
                    let at = page_va(k, i);
                    assert(at / PAGE == va / PAGE);
                    w.pages_are_whole(s, at, va);
                    self.entry_leads_there(w, s, at);
                }
            }
        }
    }

    proof fn fetches(&self, t: int, i: int)
        requires
            0 <= t < TABLES,
            self.at + TABLES * PAGE <= ADDRESSES,
        ensures
            self.in_memory().fetch(self.table(t), i) == Some(self.in_memory().tables[t][i]),
    {
        assert((t * PAGE) / (PAGE as int) == t);
    }

    proof fn entry_leads_there(&self, w: World, s: int, va: u64)
        requires
            0 <= s < SPACES,
            va >= USER,
            w.sound(),
            pages_are_good(w),
            w.image == self.image,
            w.ready,
            self.linked(true),
        ensures
            self.in_memory().leaf_entry(entry_for(w.reach(s, va), self.pool)) == w.reach(s, va),
    {
        let m = self.in_memory();
        zero_leads_nowhere(m);
        assert(w.space_is_sound(s));
        w.space_reaches_only_its_own(s, va);
        if let Reach::User { memory, write, execute } = w.reach(s, va) {
            let page = address_of(memory, self.pool);
            match memory {
                Memory::Image(at) => {
                    let p = w.program[s]->0;
                    let n = (va - USER) / (PAGE as int) - 1;
                    assert(at == p.image + n * PAGE);
                },
                Memory::Secure(p) => {
                    assert((p * PAGE) / (PAGE as int) == p);
                },
                Memory::Normal(p) => {
                    let place = (va - USER) / (REGION as int) - 1;
                    let n = (va - place_start(place)) / (PAGE as int);
                    assert(p == w.shared[s][place]->0.pages[n]);
                },
            }
            assert(page % PAGE == 0 && page < ADDRESSES);
            assert(m.memory_at(page, memory is Normal) == Some(memory));
            page_entry_means(m, page, memory is Normal, write, execute);
        }
    }

    /// Nobody reaches a page without an owner, so the kernel may write it.
    proof fn nobody_reaches(&self, w: World, page: int)
        requires
            w.sound(),
            pages_are_good(w),
            w.image == self.image,
            self.linked(w.ready),
            self.leaves_say(w),
            forall|s: int| 0 <= s < SPACES ==> !#[trigger] w.owns(s, page),
        ensures
            forall|s: int, va: u64| #[trigger] self.walk(s, va) != (Reach::User { memory: Memory::Secure(page), write: true, execute: false }),
    {
        self.walk_says(w);
        assert forall|s: int, va: u64| #[trigger] self.walk(s, va) != (Reach::User { memory: Memory::Secure(page), write: true, execute: false }) by {
            w.space_reaches_only_its_own(s, va);
            if 0 <= s < SPACES {
                assert(self.walk(s, va) == w.reach(s, va));
                assert(!w.owns(s, page));
            }
        }
    }

    pub proof fn tables_say_the_same(&self)
        requires
            self.wf(),
        ensures
            self@.sound(),
            forall|s: int, va: u64| 0 <= s < SPACES ==> #[trigger] self.walk(s, va) == self@.reach(s, va),
            self@.pool == self.pool_at() && self@.tables == self.tables_at(),
    {
        self.walk_says(self@);
    }

    /// S-EL0 reaches no table, so it cannot change what it reaches. Memory of Linux is not a question: tables are read
    /// from secure memory, which has addresses of its own.
    pub proof fn tables_are_out_of_reach(&self, s: int, va: u64, t: int)
        requires
            self.wf(),
            0 <= t < TABLES,
        ensures
            self.walk(s, va) matches Reach::User { memory, .. } ==> memory is Normal || apart(
                address_of(memory, self.pool_at()),
                PAGE as int,
                (self.tables_at() + t * PAGE) as u64,
                PAGE as int,
            ),
    {
        if 0 <= s < SPACES {
            self.tables_say_the_same();
            assert(self.walk(s, va) == self@.reach(s, va));
            self@.space_reaches_only_its_own(s, va);
            assert(self@.space_is_sound(s));
        }
    }

    /// For static memory.
    pub const fn empty() -> (r: Self)
        ensures
            r.wf(),
            !r@.ready,
            forall|s: int| 0 <= s < SPACES ==> #[trigger] r@.program[s] is None,
    {
        let r = Spaces {
            tables: [[0; ENTRIES]; TABLES],
            at: 0,
            kernel: 0,
            pool: 0,
            image: (0, 0),
            ready: false,
            program: [None; SPACES],
            own: [[0; SECURE_PAGES]; SPACES],
            used: [false; SECURE_PAGES],
            shown: [[0; PLACES]; SPACES],
            shared: Ghost(Seq::new(SPACES as nat, |s: int| Seq::new(PLACES as nat, |place: int| None))),
        };
        assert(r.leaves_say(r@));
        r
    }

    /// The structure itself, for the address that `start` needs, and for tests.
    pub fn tables(&self) -> &[[u64; ENTRIES]; TABLES] {
        &self.tables
    }

    /// The only place that writes a leaf.
    fn set_leaf(&mut self, s: usize, k: usize, i: usize, e: u64)
        requires
            s < SPACES,
            k < LEAVES,
            i < ENTRIES,
            // Never from one page to another. So the flush after a removal is all that the hardware asks for.
            old(self).leaf(s as int, k as int, i as int) == 0 || e == 0,
        ensures
            old(self).only_leaves_differ(*final(self)),
            forall|s2: int, k2: int, i2: int|
                0 <= s2 < SPACES && 0 <= k2 < LEAVES && 0 <= i2 < ENTRIES ==> #[trigger] final(self).leaf(s2, k2, i2) == if s2 == s && k2 == k && i2 == i {
                    e
                } else {
                    old(self).leaf(s2, k2, i2)
                },
    {
        self.tables[s * TABLES_EACH + 2 + k][i] = e;
        proof {
            old(self).links_stay(*self);
        }
    }

    /// `z` is the same but for the entries of leaves.
    spec fn only_leaves_differ(&self, z: Spaces) -> bool {
        &&& z == Spaces { tables: z.tables, ..*self }
        &&& forall|ready: bool| self.linked(ready) ==> #[trigger] z.linked(ready)
    }

    /// Whoever leaves roots, level 2 and addresses alone keeps the links.
    proof fn links_stay(&self, z: Spaces)
        requires
            z.at == self.at && z.pool == self.pool && z.kernel == self.kernel && z.image == self.image,
            forall|s: int| 0 <= s < SPACES ==> z.tables@[#[trigger] (s * TABLES_EACH)] == self.tables@[s * TABLES_EACH],
            forall|s: int| 0 <= s < SPACES ==> z.tables@[#[trigger] (s * TABLES_EACH) + 1] == self.tables@[s * TABLES_EACH + 1],
        ensures
            forall|ready: bool| self.linked(ready) ==> #[trigger] z.linked(ready),
    {
        assert forall|ready: bool| self.linked(ready) implies #[trigger] z.linked(ready) by {
            assert forall|s: int, i: int| 0 <= s < SPACES && 0 <= i < ENTRIES implies #[trigger] z.top(s, i) == self.top(s, i) by {
                assert(z.tables@[s * TABLES_EACH] == self.tables@[s * TABLES_EACH]);
            }
            assert forall|s: int, i: int| 0 <= s < SPACES && 0 <= i < ENTRIES implies #[trigger] z.middle(s, i) == self.middle(s, i) by {
                assert(z.tables@[s * TABLES_EACH + 1] == self.tables@[s * TABLES_EACH + 1]);
            }
            assert forall|t: int| #[trigger] z.table(t) == self.table(t) by {}
        }
    }

    /// Whoever leaves tables and addresses alone keeps what the tables say.
    proof fn tables_stay(&self, z: Spaces)
        requires
            z.tables == self.tables && z.at == self.at && z.pool == self.pool && z.kernel == self.kernel && z.image == self.image,
        ensures
            forall|ready: bool| self.linked(ready) ==> #[trigger] z.linked(ready),
            forall|w: World| self.leaves_say(w) ==> #[trigger] z.leaves_say(w),
    {
        self.links_stay(z);
        assert forall|w: World| self.leaves_say(w) implies #[trigger] z.leaves_say(w) by {
            assert forall|s: int, k: int, i: int| 0 <= s < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES implies #[trigger] z.leaf(s, k, i)
                == entry_for(w.reach(s, page_va(k, i)), z.pool) by {
                assert(z.leaf(s, k, i) == self.leaf(s, k, i));
            }
        }
    }

    /// Removes the first `n` entries of a leaf.
    fn wipe(&mut self, s: usize, k: usize, n: usize)
        requires
            s < SPACES,
            k < LEAVES,
            n <= ENTRIES,
        ensures
            old(self).only_leaves_differ(*final(self)),
            forall|s2: int, k2: int, i2: int|
                0 <= s2 < SPACES && 0 <= k2 < LEAVES && 0 <= i2 < ENTRIES ==> #[trigger] final(self).leaf(s2, k2, i2) == if s2 == s && k2 == k && i2 < n {
                    0
                } else {
                    old(self).leaf(s2, k2, i2)
                },
    {
        let mut i: usize = 0;
        while i < n
            invariant
                s < SPACES,
                k < LEAVES,
                i <= n <= ENTRIES,
                old(self).only_leaves_differ(*self),
                forall|s2: int, k2: int, i2: int|
                    0 <= s2 < SPACES && 0 <= k2 < LEAVES && 0 <= i2 < ENTRIES ==> #[trigger] self.leaf(s2, k2, i2) == if s2 == s && k2 == k && i2 < i {
                        0
                    } else {
                        old(self).leaf(s2, k2, i2)
                    },
            decreases n - i,
        {
            self.set_leaf(s, k, i, 0);
            i += 1;
        }
    }

    /// Writes the root and the table of level 2 of one space.
    fn link(&mut self, s: usize)
        requires
            s < SPACES,
            can_start(old(self).at, old(self).pool, old(self).kernel, old(self).image),
            forall|i: int| 0 <= i < ENTRIES ==> #[trigger] old(self).top(s as int, i) == 0,
            forall|i: int| 0 <= i < ENTRIES ==> #[trigger] old(self).middle(s as int, i) == 0,
        ensures
            *final(self) == (Spaces { tables: final(self).tables, ..*old(self) }),
            forall|t: int| 0 <= t < TABLES && t != s * TABLES_EACH && t != s * TABLES_EACH + 1 ==> #[trigger] final(self).tables@[t] == old(self).tables@[t],
            forall|i: int|
                0 <= i < ENTRIES ==> #[trigger] final(self).top(s as int, i) == if i == 0 {
                    old(self).kernel
                } else if i == 1 {
                    table_entry(old(self).table(s * TABLES_EACH + 1))
                } else {
                    0
                },
            forall|i: int|
                0 <= i < ENTRIES ==> #[trigger] final(self).middle(s as int, i) == if i < LEAVES {
                    table_entry(old(self).table(s * TABLES_EACH + 2 + i))
                } else {
                    0
                },
    {
        let t = s * TABLES_EACH;
        let middle = self.at + (t as u64 + 1) * PAGE;
        self.tables[t][0] = self.kernel;
        self.tables[t][1] = middle | VALID | PAGE_OR_TABLE;
        let mut k: usize = 0;
        proof {
            assert forall|i: int| 0 <= i < ENTRIES implies #[trigger] self.top(s as int, i) == if i == 0 {
                self.kernel
            } else if i == 1 {
                table_entry(self.table(t + 1))
            } else {
                0
            } by {
                assert(old(self).top(s as int, i) == 0);
            }
            assert forall|i: int| 0 <= i < ENTRIES implies #[trigger] self.middle(s as int, i) == 0 by {
                assert(old(self).middle(s as int, i) == 0);
            }
        }
        while k < LEAVES
            invariant
                s < SPACES,
                t == s * TABLES_EACH,
                k <= LEAVES,
                can_start(self.at, self.pool, self.kernel, self.image),
                *self == (Spaces { tables: self.tables, ..*old(self) }),
                forall|t2: int| 0 <= t2 < TABLES && t2 != t && t2 != t + 1 ==> #[trigger] self.tables@[t2] == old(self).tables@[t2],
                forall|i: int|
                    0 <= i < ENTRIES ==> #[trigger] self.top(s as int, i) == if i == 0 {
                        self.kernel
                    } else if i == 1 {
                        table_entry(self.table(t + 1))
                    } else {
                        0
                    },
                forall|i: int|
                    0 <= i < ENTRIES ==> #[trigger] self.middle(s as int, i) == if i < k {
                        table_entry(self.table(t + 2 + i))
                    } else {
                        0
                    },
            decreases LEAVES - k,
        {
            let leaf = self.at + (t as u64 + 2 + k as u64) * PAGE;
            let ghost before = *self;
            self.tables[t + 1][k] = leaf | VALID | PAGE_OR_TABLE;
            proof {
                assert forall|i: int| 0 <= i < ENTRIES implies #[trigger] self.top(s as int, i) == before.top(s as int, i) by {}
                assert forall|i: int| 0 <= i < ENTRIES implies #[trigger] self.middle(s as int, i) == if i == k {
                    table_entry(self.table(t + 2 + k))
                } else {
                    before.middle(s as int, i)
                } by {}
                assert forall|t2: int| #[trigger] self.table(t2) == before.table(t2) by {}
            }
            k += 1;
        }
    }

    /// Once, at boot. `tables` is the address of this structure's tables, `pool` of the secure memory, `kernel` the
    /// first entry of the kernel's root. Clears the pool. False if one of these is no address of a page, or out of range.
    pub fn start<H: Hardware>(&mut self, tables: u64, pool: u64, kernel: u64, image: (u64, u64), hw: &mut H) -> (r: bool)
        requires
            old(self).wf(),
            !old(self)@.ready,
        ensures
            final(self).wf(),
            r == can_start(tables, pool, kernel, image),
            !r ==> *final(self) == *old(self) && final(hw).log() == old(hw).log(),
            r ==> final(self)@ == (World { ready: true, image, pool, tables, ..old(self)@ }) && free_pages_are_clear(final(self)@, final(hw).log()),
            r ==> final(self).pool_at() == pool && final(self).tables_at() == tables,
    {
        let tables_size = TABLES as u64 * PAGE;
        let pool_size = SECURE_PAGES as u64 * PAGE;
        if tables % PAGE != 0 || tables > ADDRESSES - tables_size || pool % PAGE != 0 || pool == 0 || pool > ADDRESSES - pool_size {
            return false;
        }
        if kernel & VALID == 0 || kernel & PAGE_OR_TABLE == 0 || kernel & !(ADDRESS | VALID | PAGE_OR_TABLE) != 0 {
            return false;
        }
        if image.0 > image.1 || image.1 > ADDRESSES {
            return false;
        }
        if !(tables + tables_size <= pool || pool + pool_size <= tables) || !(tables + tables_size <= image.0 || image.1 <= tables)
            || !(pool + pool_size <= image.0 || image.1 <= pool) {
            return false;
        }
        let ghost w = World { ready: true, image, pool, tables, ..self@ };
        proof {
            // Nothing is mapped, before and after.
            assert forall|s: int| 0 <= s < SPACES implies #[trigger] w.space_is_sound(s) && w.program[s] is None by {
                assert(self@.space_is_sound(s));
            }
            assert forall|s: int, k: int, i: int| 0 <= s < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES implies #[trigger] self.leaf(s, k, i) == 0 by {
                assert(self@.space_is_sound(s));
                assert(!(self@.reach(s, page_va(k, i)) is User));
            }
        }
        self.at = tables;
        self.pool = pool;
        self.kernel = kernel;
        self.image = image;
        proof {
            assert forall|s: int, k: int, i: int| 0 <= s < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES implies #[trigger] self.leaf(s, k, i) == 0 by {
                assert(old(self).leaf(s, k, i) == 0);
            }
            assert forall|s: int, i: int| 0 <= s < SPACES && 0 <= i < ENTRIES implies #[trigger] self.top(s, i) == 0 by {
                assert(old(self).top(s, i) == 0);
            }
            assert forall|s: int, i: int| 0 <= s < SPACES && 0 <= i < ENTRIES implies #[trigger] self.middle(s, i) == 0 by {
                assert(old(self).middle(s, i) == 0);
            }
        }
        let mut s: usize = 0;
        while s < SPACES
            invariant
                s <= SPACES,
                can_start(self.at, self.pool, self.kernel, self.image),
                self.at == tables && self.pool == pool && self.kernel == kernel && self.image == image,
                *self == (Spaces { tables: self.tables, at: self.at, pool: self.pool, kernel: self.kernel, image: self.image, ..*old(self) }),
                forall|s2: int, k: int, i: int|
                    0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES ==> #[trigger] self.leaf(s2, k, i) == 0,
                forall|s2: int, i: int|
                    0 <= s2 < SPACES && 0 <= i < ENTRIES ==> #[trigger] self.top(s2, i) == if s2 >= s {
                        0
                    } else if i == 0 {
                        self.kernel
                    } else if i == 1 {
                        table_entry(self.table(s2 * TABLES_EACH + 1))
                    } else {
                        0
                    },
                forall|s2: int, i: int|
                    0 <= s2 < SPACES && 0 <= i < ENTRIES ==> #[trigger] self.middle(s2, i) == if s2 < s && i < LEAVES {
                        table_entry(self.table(s2 * TABLES_EACH + 2 + i))
                    } else {
                        0
                    },
            decreases SPACES - s,
        {
            let ghost before = *self;
            self.link(s);
            proof {
                assert forall|s2: int, i: int| 0 <= s2 < SPACES && s2 != s && 0 <= i < ENTRIES implies #[trigger] self.top(s2, i) == before.top(s2, i) by {
                    assert(self.tables@[s2 * TABLES_EACH] == before.tables@[s2 * TABLES_EACH]);
                }
                assert forall|s2: int, i: int| 0 <= s2 < SPACES && s2 != s && 0 <= i < ENTRIES implies #[trigger] self.middle(s2, i) == before.middle(s2, i) by {
                    assert(self.tables@[s2 * TABLES_EACH + 1] == before.tables@[s2 * TABLES_EACH + 1]);
                }
                assert forall|s2: int, k: int, i: int| 0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES implies #[trigger] self.leaf(s2, k, i) == 0 by {
                    assert(self.tables@[s2 * TABLES_EACH + 2 + k] == before.tables@[s2 * TABLES_EACH + 2 + k]);
                    assert(before.leaf(s2, k, i) == 0);
                }
            }
            s += 1;
        }
        assert(self.linked(true));
        proof {
            assert forall|s: int, k: int, i: int| 0 <= s < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES implies #[trigger] self.leaf(s, k, i)
                == entry_for(w.reach(s, page_va(k, i)), self.pool) by {
                assert(old(self)@.space_is_sound(s));
                assert(w.program[s] is None);
                assert(page_va(k, i) >= USER);
            }
        }
        let ghost log = hw.log();
        let mut page: usize = 0;
        proof {
            assert forall|s: int| 0 <= s < SPACES implies #[trigger] w.program[s] is None by {
                assert(old(self)@.space_is_sound(s));
            }
            assert(log =~= log + Seq::new(0, |i: int| Done::Cleared { page: i }));
        }
        while page < SECURE_PAGES
            invariant
                page <= SECURE_PAGES,
                w.sound() && pages_are_good(w) && w.ready && w.image == self.image,
                forall|s: int| 0 <= s < SPACES ==> #[trigger] w.program[s] is None,
                self.linked(true),
                self.leaves_say(w),
                hw.log() == log + Seq::new(page as nat, |i: int| Done::Cleared { page: i }),
            decreases SECURE_PAGES - page,
        {
            proof {
                assert forall|s: int| 0 <= s < SPACES implies !#[trigger] w.owns(s, page as int) by {
                    assert(w.space_is_sound(s));
                }
                self.nobody_reaches(w, page as int);
            }
            hw.clear(self, page);
            page += 1;
            assert(hw.log() =~= log + Seq::new(page as nat, |i: int| Done::Cleared { page: i }));
        }
        let ghost cleared = *self;
        self.ready = true;
        proof {
            cleared.tables_stay(*self);
            assert(self@.own =~= w.own);
            assert(self@ == w);
            assert(self.records_agree()) by {
                assert forall|p: int| 0 <= p < SECURE_PAGES implies #[trigger] self.used@[p] == !self@.is_free(p) by {
                    assert(old(self)@.is_free(p) == w.is_free(p)) by {
                        w.is_like(old(self)@);
                    }
                    assert(self.used@[p] == old(self).used@[p]);
                }
                assert forall|s: int, place: int| 0 <= s < SPACES && 0 <= place < PLACES implies #[trigger] self.shown@[s]@[place] == match w.shared[s][place] {
                    Some(m) => m.pages.len(),
                    None => 0,
                } by {
                    assert(old(self).shown@[s]@[place] == self.shown@[s]@[place]);
                }
            }
            assert(self@.sound());
            assert(pages_are_good(self@));
            assert(self.linked(true));
            assert(self.leaves_say(w));
            assert forall|p: int| #[trigger] w.is_free(p) implies is_clear(hw.log(), p) by {
                assert(hw.log()[log.len() + p] == (Done::Cleared { page: p }));
            }
        }
        true
    }

    pub fn pool(&self) -> (r: u64)
        ensures
            r == self.pool_at(),
    {
        self.pool
    }

    /// Gives space `s` its own pages and tables. False, and no change, if memory runs out.
    pub fn build<H: Hardware>(&mut self, s: usize, program: &Program, hw: &mut H) -> (r: bool)
        requires
            old(self).wf(),
            old(self)@.ready,
            s < SPACES,
            old(self)@.program[s as int] is None,
            program.fits(old(self)@.image),
            free_pages_are_clear(old(self)@, old(hw).log()),
        ensures
            final(self).wf(),
            r == (old(self)@.free().len() >= program.own()),
            !r ==> final(self)@ == old(self)@ && final(hw).log() == old(hw).log(),
            r ==> final(self)@ == old(self)@.built(s as int, *program) && final(hw).log() == old(hw).log() + old(self)@.start_of(s as int, *program),
            free_pages_are_clear(final(self)@, final(hw).log()),
            old(self).stays_in_place(*final(self)),
    {
        let need = program.data + program.zero + program.stack;
        if self.count_free() < need {
            return false;
        }
        let ghost a = self@;
        let ghost b = a.built(s as int, *program);
        self.take_pages(s, need);
        proof {
            old(self).tables_stay(*self);
            a.build_is_sound(s as int, *program);
            assert(b.own[s as int] =~= Seq::new(need as nat, |i: int| self.own@[s as int]@[i] as int));
            assert(pages_are_good(b));
        }
        self.fill_pages(s, program, Ghost(a), hw);
        self.map_program(s, program, Ghost(a));
        let ghost mapped = *self;
        self.program[s] = Some(*program);
        proof {
            mapped.tables_stay(*self);
            assert(self@.program =~= b.program);
            assert(self.own_of(s as int) =~= b.own[s as int]);
            assert forall|s2: int| 0 <= s2 < SPACES implies self.own_of(s2) =~= #[trigger] b.own[s2] by {
                if s2 != s {
                    assert(old(self)@.own[s2] == old(self).own_of(s2));
                    assert(self.own_of(s2) =~= old(self).own_of(s2));
                }
            }
            assert(self@.own =~= b.own);
            assert(self@ == b);
            assert(self.records_agree()) by {
                assert forall|page: int| 0 <= page < SECURE_PAGES implies #[trigger] self.used@[page] == !b.is_free(page) by {
                    a.free_after_build(s as int, *program, page);
                    assert(self.used@[page] == mapped.used@[page]);
                }
                assert forall|s2: int, place: int| 0 <= s2 < SPACES && 0 <= place < PLACES implies #[trigger] self.shown@[s2]@[place] == match b.shared[s2][place] {
                    Some(m) => m.pages.len(),
                    None => 0,
                } by {
                    assert(old(self).shown@[s2]@[place] == self.shown@[s2]@[place]);
                }
            }
            let log = old(hw).log();
            let more = a.start_of(s as int, *program);
            assert forall|p: int| #[trigger] b.is_free(p) implies is_clear(log + more, p) by {
                a.free_after_build(s as int, *program, p);
                assert(is_clear(log, p));
                assert forall|j: int| 0 <= j < more.len() implies !#[trigger] touches(more[j], p) by {
                    if touches(more[j], p) {
                        assert(b.own[s as int][j] == p);
                        assert(b.owns(s as int, p));
                    }
                }
                clear_stays(log, more, p);
            }
        }
        true
    }

    /// Neither the pool nor a table moves.
    pub open spec fn stays_in_place(&self, z: Spaces) -> bool {
        z.pool_at() == self.pool_at() && z.tables_at() == self.tables_at() && forall|s: int| #[trigger] z.root_at(s) == self.root_at(s)
    }

    fn count_free(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self@.free().len(),
    {
        let mut n: usize = 0;
        let mut page: usize = 0;
        proof {
            self@.free_below_is_right(0);
        }
        while page < SECURE_PAGES
            invariant
                self.wf(),
                n <= page <= SECURE_PAGES,
                n == self@.free_below(page as int).len(),
            decreases SECURE_PAGES - page,
        {
            proof {
                self@.free_below_grows(page as int);
            }
            if !self.used[page] {
                n += 1;
            }
            page += 1;
        }
        proof {
            self@.free_is_free_below();
        }
        n
    }

    /// The first `need` free pages become those of the empty space `s`, and are marked as used.
    fn take_pages(&mut self, s: usize, need: usize)
        requires
            old(self).wf(),
            s < SPACES,
            old(self)@.program[s as int] is None,
            need <= old(self)@.free().len(),
        ensures
            *final(self) == (Spaces { own: final(self).own, used: final(self).used, ..*old(self) }),
            forall|s2: int| 0 <= s2 < SPACES && s2 != s ==> #[trigger] final(self).own@[s2] == old(self).own@[s2],
            need <= SECURE_PAGES,
            forall|i: int| 0 <= i < need ==> #[trigger] final(self).own@[s as int]@[i] == old(self)@.free()[i],
            forall|page: int|
                0 <= page < SECURE_PAGES ==> #[trigger] final(self).used@[page] == !(old(self)@.is_free(page) && !old(self)@.free().take(need as int).contains(page)),
    {
        let ghost a = self@;
        let mut n: usize = 0;
        let mut page: usize = 0;
        proof {
            a.free_below_is_right(0);
            a.free_below_is_right(SECURE_PAGES as int);
            a.free_is_free_below();
        }
        while n < need
            invariant
                s < SPACES,
                a == old(self)@,
                need <= a.free().len(),
                a.free() == a.free_below(SECURE_PAGES as int),
                n <= need,
                n <= page <= SECURE_PAGES,
                n == a.free_below(page as int).len(),
                *self == (Spaces { own: self.own, used: self.used, ..*old(self) }),
                forall|s2: int| 0 <= s2 < SPACES && s2 != s ==> #[trigger] self.own@[s2] == old(self).own@[s2],
                forall|i: int| 0 <= i < n ==> #[trigger] self.own@[s as int]@[i] == a.free_below(page as int)[i],
                forall|p: int| 0 <= p < SECURE_PAGES ==> #[trigger] self.used@[p] == (p < page || !a.is_free(p)),
            decreases SECURE_PAGES - page,
        {
            proof {
                a.free_below_grows(page as int);
            }
            if !self.used[page] {
                self.own[s][n] = page as u16;
                n += 1;
            }
            self.used[page] = true;
            page += 1;
        }
        proof {
            let first = a.free_below(page as int);
            a.free_below_is_right(page as int);
            a.free_below_is_prefix(page as int, SECURE_PAGES as int);
            assert(first =~= a.free().take(need as int));
            assert(need <= SECURE_PAGES);
        }
    }

    /// The first content of the data of a program, while nobody can reach these pages.
    fn fill_pages<H: Hardware>(&self, s: usize, program: &Program, before: Ghost<World>, hw: &mut H)
        requires
            s < SPACES,
            before@.sound() && pages_are_good(before@) && before@.ready && before@.image == self.image,
            self.linked(true),
            self.leaves_say(before@),
            program.fits(self.image),
            before@.free().len() >= program.own(),
            forall|i: int| 0 <= i < program.own() ==> #[trigger] self.own@[s as int]@[i] == before@.free()[i],
        ensures
            final(hw).log() == old(hw).log() + before@.start_of(s as int, *program),
    {
        let ghost all = before@.start_of(s as int, *program);
        let first = program.image + (program.code as u64 + program.constants as u64) * PAGE;
        let mut i: usize = 0;
        proof {
            before@.free_below_is_right(SECURE_PAGES as int);
            before@.free_is_free_below();
            assert(hw.log() =~= old(hw).log() + all.take(0));
        }
        while i < program.data
            invariant
                s < SPACES,
                i <= program.data,
                before@.sound() && pages_are_good(before@) && before@.ready && before@.image == self.image,
                self.linked(true),
                self.leaves_say(before@),
                program.fits(self.image),
                before@.free().len() >= program.own(),
                forall|i: int| 0 <= i < before@.free().len() ==> before@.is_free(#[trigger] before@.free()[i]),
                forall|i: int| 0 <= i < program.own() ==> #[trigger] self.own@[s as int]@[i] == before@.free()[i],
                first == program.image + (program.code + program.constants) * PAGE,
                all == before@.start_of(s as int, *program),
                hw.log() == old(hw).log() + all.take(i as int),
            decreases program.data - i,
        {
            let page = self.own[s][i] as usize;
            proof {
                assert(page == before@.free()[i as int]);
                self.nobody_reaches(before@, page as int);
            }
            let from = first + i as u64 * PAGE;
            hw.fill(self, page, from);
            proof {
                assert(all[i as int] == Done::Filled { page: page as int, image: from as int });
                assert(hw.log() =~= old(hw).log() + all.take(i + 1));
            }
            i += 1;
        }
        assert(all.take(program.data as int) =~= all);
    }

    /// Enters the program into its leaf.
    fn map_program(&mut self, s: usize, program: &Program, before: Ghost<World>)
        requires
            s < SPACES,
            before@.sound() && before@.ready && before@.image == old(self).image,
            before@.program[s as int] is None,
            old(self).linked(true),
            old(self).leaves_say(before@),
            program.fits(old(self).image),
            before@.free().len() >= program.own(),
            forall|i: int| 0 <= i < program.own() ==> #[trigger] old(self).own@[s as int]@[i] == before@.free()[i],
        ensures
            old(self).only_leaves_differ(*final(self)),
            final(self).leaves_say(before@.built(s as int, *program)),
    {
        let ghost b = before@.built(s as int, *program);
        let fixed = program.code + program.constants;
        let middle = fixed + program.data + program.zero;
        let end = middle + 1 + program.stack;
        let mut n: usize = 0;
        proof {
            assert(before@.space_is_sound(s as int));
            before@.free_below_is_right(SECURE_PAGES as int);
            before@.free_is_free_below();
        }
        while n < end
            invariant
                s < SPACES,
                n <= end,
                fixed == program.code + program.constants,
                middle == fixed + program.data + program.zero,
                end == middle + 1 + program.stack,
                end < ENTRIES,
                program.fits(self.image),
                before@.sound(),
                before@.program[s as int] is None,
                b == before@.built(s as int, *program),
                before@.free().len() >= program.own(),
                forall|i: int| 0 <= i < before@.free().len() ==> 0 <= #[trigger] before@.free()[i] < SECURE_PAGES,
                forall|i: int| 0 <= i < program.own() ==> #[trigger] self.own@[s as int]@[i] == before@.free()[i],
                old(self).linked(true),
                old(self).leaves_say(before@),
                old(self).only_leaves_differ(*self),
                forall|s2: int, k: int, i: int|
                    0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES ==> #[trigger] self.leaf(s2, k, i) == if s2 == s && k == 0 && 1 <= i <= n {
                        entry_for(b.reach(s2, page_va(k, i)), self.pool)
                    } else {
                        old(self).leaf(s2, k, i)
                    },
            decreases end - n,
        {
            assert(self.linked(true));
            let ghost va = page_va(0, n + 1);
            assert(old(self).leaf(s as int, 0, n + 1) == 0) by {
                assert(before@.reach(s as int, va) is Nothing);
            }
            assert((va - USER) / (PAGE as int) - 1 == n);
            if n < fixed {
                self.set_leaf(s, 0, n + 1, make_page_entry(program.image + n as u64 * PAGE, false, false, n < program.code));
            } else if n != middle {
                let i = if n < middle { n - fixed } else { n - fixed - 1 };
                assert(b.own[s as int][i as int] == before@.free()[i as int]);
                self.set_leaf(s, 0, n + 1, make_page_entry(self.pool + self.own[s][i] as u64 * PAGE, false, true, false));
            } else {
                assert(b.reach(s as int, va) is Nothing);
            }
            n += 1;
        }
        proof {
            assert forall|s2: int, k: int, i: int| 0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES implies #[trigger] self.leaf(s2, k, i) == entry_for(
                b.reach(s2, page_va(k, i)),
                self.pool,
            ) by {
                assert(old(self).leaf(s2, k, i) == entry_for(before@.reach(s2, page_va(k, i)), self.pool));
                if s2 == s {
                    let va = page_va(k, i);
                    if k == 0 {
                        assert((va - USER) / (PAGE as int) - 1 == i - 1);
                    } else {
                        assert((va - USER) / (REGION as int) - 1 == k - 1);
                        assert(before@.shared[s as int][k - 1] is None);
                    }
                }
            }
        }
    }

    /// Shows memory of Linux to space `s`: normal memory, non-secure, cached, never executable. Returns the address of the
    /// first byte. The whole pages are visible, also around the buffer. The entries become visible to the hardware
    /// by the barrier in `run_user`, before S-EL0 runs again.
    pub fn share<L: PageList>(&mut self, s: usize, place: usize, list: &L, obj: Ghost<int>, offset: u64, size: u64, write: bool) -> (r: u64)
        requires
            old(self).wf(),
            list.good(),
            size > 0,
            offset + size <= list.pages().len() * PAGE,
            offset % PAGE + size <= REGION,
            s < SPACES,
            place < PLACES,
            old(self)@.program[s as int] is Some,
            old(self)@.shared[s as int][place as int] is None,
        ensures
            final(self).wf(),
            r == place_start(place as int) + offset % PAGE,
            final(self)@ == old(self)@.sharing(s as int, place as int, shared_part(obj@, list.pages(), offset, size, write)),
            old(self).stays_in_place(*final(self)),
    {
        let ghost a = self@;
        let ghost m = shared_part(obj@, list.pages(), offset, size, write);
        let ghost b = a.sharing(s as int, place as int, m);
        let first = offset / PAGE;
        let skip = offset % PAGE;
        let count = ((skip + size + PAGE - 1) / PAGE) as usize;
        proof {
            assert(a.space_is_sound(s as int));
            assert(first + count <= list.pages().len());
            assert(m.pages.len() == count);
        }
        let mut i: usize = 0;
        while i < count
            invariant
                s < SPACES,
                place < PLACES,
                i <= count <= ENTRIES,
                list.good(),
                first + count <= list.pages().len(),
                first <= 0x10_0000_0000_0000,
                m.pages == list.pages().subrange(first as int, first + count),
                m.write == write,
                a == old(self)@ && b == a.sharing(s as int, place as int, m),
                a.sound() && a.program[s as int] is Some && a.shared[s as int][place as int] is None,
                old(self).wf(),
                old(self).only_leaves_differ(*self),
                forall|j: int| 0 <= j < i ==> #[trigger] m.pages[j] % PAGE == 0 && m.pages[j] < ADDRESSES,
                forall|s2: int, k: int, j: int|
                    0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= j < ENTRIES ==> #[trigger] self.leaf(s2, k, j) == if s2 == s && k == place + 1 && j < i {
                        entry_for(b.reach(s2, page_va(k, j)), self.pool)
                    } else {
                        old(self).leaf(s2, k, j)
                    },
            decreases count - i,
        {
            let page = list.page(first + i as u64);
            assert(page == m.pages[i as int]);
            proof {
                b.reach_of_place(s as int, place as int, i as int);
                assert(a.space_is_sound(s as int));
                a.reach_of_place(s as int, place as int, i as int);
                assert(self.leaf(s as int, place + 1, i as int) == 0);
            }
            self.set_leaf(s, place + 1, i, make_page_entry(page, true, write, false));
            i += 1;
        }
        let ghost mapped = *self;
        self.shown[s][place] = count;
        self.shared = Ghost(b.shared);
        proof {
            mapped.tables_stay(*self);
            assert(a.shared[s as int].len() == PLACES);
            b.is_like(a);
            assert(self@.own =~= b.own);
            assert(self@ == b);
            assert forall|s2: int| 0 <= s2 < SPACES implies #[trigger] b.space_is_sound(s2) by {
                assert(a.space_is_sound(s2));
            }
            assert(b.sound());
            assert forall|s2: int, place2: int, j: int|
                0 <= s2 < SPACES && 0 <= place2 < PLACES && b.shared[s2][place2] is Some && 0 <= j < b.shared[s2][place2]->0.pages.len() implies
                #[trigger] b.shared[s2][place2]->0.pages[j] % PAGE == 0 && b.shared[s2][place2]->0.pages[j] < ADDRESSES by {
                if s2 == s && place2 == place {
                    assert(m.pages[j] % PAGE == 0);
                } else {
                    assert(a.shared[s2][place2]->0.pages[j] % PAGE == 0);
                }
            }
            assert(self.leaves_say(b)) by {
                assert forall|s2: int, k: int, j: int| 0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= j < ENTRIES implies #[trigger] self.leaf(s2, k, j)
                    == entry_for(b.reach(s2, page_va(k, j)), self.pool) by {
                    assert(self.leaf(s2, k, j) == mapped.leaf(s2, k, j));
                    assert(old(self).leaf(s2, k, j) == entry_for(a.reach(s2, page_va(k, j)), self.pool));
                    if s2 == s && k > 0 {
                        b.reach_of_place(s2, k - 1, j);
                        a.reach_of_place(s2, k - 1, j);
                    }
                }
            }
        }
        USER + (place as u64 + 1) * REGION + skip
    }

    /// Takes all memory of Linux out of the tables of `s`. The TLBs may still know it.
    fn hide(&mut self, s: usize)
        requires
            old(self).wf(),
            s < SPACES,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.unshared(s as int),
            old(self).stays_in_place(*final(self)),
    {
        let ghost a = self@;
        let ghost b = a.unshared(s as int);
        let mut place: usize = 0;
        while place < PLACES
            invariant
                s < SPACES,
                place <= PLACES,
                a == old(self)@,
                old(self).wf(),
                *self == (Spaces { tables: self.tables, shown: self.shown, ..*old(self) }),
                self.linked(self.ready),
                forall|s2: int, p: int|
                    0 <= s2 < SPACES && 0 <= p < PLACES ==> #[trigger] self.shown@[s2]@[p] == if s2 == s && p < place {
                        0
                    } else {
                        old(self).shown@[s2]@[p]
                    },
                forall|s2: int, k: int, i: int|
                    0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES ==> #[trigger] self.leaf(s2, k, i) == if s2 == s && 1 <= k <= place {
                        0
                    } else {
                        old(self).leaf(s2, k, i)
                    },
            decreases PLACES - place,
        {
            let ghost before = *self;
            let n = self.shown[s][place];
            proof {
                assert(a.space_is_sound(s as int));
                assert(n <= ENTRIES);
            }
            self.wipe(s, place + 1, n);
            proof {
                // The rest of the leaf was empty already.
                assert forall|i: int| n <= i < ENTRIES implies #[trigger] old(self).leaf(s as int, place + 1, i) == 0 by {
                    a.reach_of_place(s as int, place as int, i);
                }
            }
            let ghost wiped = *self;
            self.shown[s][place] = 0;
            proof {
                wiped.links_stay(*self);
                assert forall|s2: int, k: int, i: int| 0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES implies #[trigger] self.leaf(s2, k, i)
                    == wiped.leaf(s2, k, i) by {}
            }
            place += 1;
        }
        let ghost wiped = *self;
        self.shared = Ghost(b.shared);
        proof {
            wiped.tables_stay(*self);
            b.is_like(a);
            assert(self@.own =~= b.own);
            assert(self@ == b);
            assert forall|s2: int| 0 <= s2 < SPACES implies #[trigger] b.space_is_sound(s2) by {
                assert(a.space_is_sound(s2));
            }
            assert(b.sound());
            assert(self.leaves_say(b)) by {
                assert forall|s2: int, k: int, j: int| 0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= j < ENTRIES implies #[trigger] self.leaf(s2, k, j)
                    == entry_for(b.reach(s2, page_va(k, j)), self.pool) by {
                    assert(self.leaf(s2, k, j) == wiped.leaf(s2, k, j));
                    assert(old(self).leaf(s2, k, j) == entry_for(a.reach(s2, page_va(k, j)), self.pool));
                    if s2 == s && k > 0 {
                        b.reach_of_place(s2, k - 1, j);
                    }
                }
            }
        }
    }

    /// Takes all memory of Linux away from the space, and flushes.
    pub fn unshare<H: Hardware>(&mut self, s: usize, hw: &mut H)
        requires
            old(self).wf(),
            s < SPACES,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.unshared(s as int),
            final(hw).log() == old(hw).log().push(final(self)@.flush_of(s as int)),
            old(self).stays_in_place(*final(self)),
    {
        self.hide(s);
        self.flush(s, Ghost(self@), hw);
    }

    /// Flushes, when the tables say what `w` says.
    fn flush<H: Hardware>(&self, s: usize, w: Ghost<World>, hw: &mut H)
        requires
            s < SPACES,
            w@.sound(),
            pages_are_good(w@),
            w@.image == self.image,
            self.linked(w@.ready),
            self.leaves_say(w@),
        ensures
            final(hw).log() == old(hw).log().push(w@.flush_of(s as int)),
    {
        proof {
            self.walk_says(w@);
            let walked = |va: u64| self.walk(s as int, va);
            let wanted = |va: u64| w@.reach(s as int, va);
            assert forall|va: u64| #[trigger] walked(va) == wanted(va) by {
                assert(self.walk(s as int, va) == w@.reach(s as int, va));
            }
            assert(walked =~= wanted);
        }
        hw.flush(self, s);
    }

    /// The end of a space: tables empty, flushed, then each page cleared, then free. In this order.
    pub fn end<H: Hardware>(&mut self, s: usize, hw: &mut H)
        requires
            old(self).wf(),
            s < SPACES,
            free_pages_are_clear(old(self)@, old(hw).log()),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.ended(s as int),
            final(hw).log() == old(hw).log() + old(self)@.end_of(s as int),
            free_pages_are_clear(final(self)@, final(hw).log()),
            old(self).stays_in_place(*final(self)),
    {
        let ghost a = self@;
        let ghost b = a.ended(s as int);
        self.hide(s);
        let ghost hidden = *self;
        let mut count: usize = 0;
        if let Some(p) = self.program[s] {
            assert(self@.space_is_sound(s as int));
            count = p.data + p.zero + p.stack;
            self.wipe(s, 0, 2 + p.code + p.constants + count);
        }
        proof {
            a.end_is_sound(s as int);
            assert(count == a.own[s as int].len());
            assert(pages_are_good(b));
            assert(self.leaves_say(b)) by {
                assert forall|s2: int, k: int, i: int| 0 <= s2 < SPACES && 0 <= k < LEAVES && 0 <= i < ENTRIES implies #[trigger] self.leaf(s2, k, i)
                    == entry_for(b.reach(s2, page_va(k, i)), self.pool) by {
                    assert(hidden.leaf(s2, k, i) == entry_for(hidden@.reach(s2, page_va(k, i)), self.pool));
                    if s2 == s {
                        if k == 0 {
                            assert((page_va(k, i) - USER) / (PAGE as int) - 1 == i - 1);
                        } else {
                            hidden@.reach_of_place(s2, k - 1, i);
                        }
                    }
                }
            }
        }
        self.flush(s, Ghost(b), hw);
        proof {
            a.is_like(hidden@);
            assert(hidden@.own[s as int] == hidden.own_of(s as int));
            assert forall|p: int| 0 <= p < SECURE_PAGES implies #[trigger] self.used@[p] == !a.is_free(p) by {
                assert(hidden.used@[p] == !hidden@.is_free(p));
            }
            assert(a.space_is_sound(s as int));
        }
        self.clear_pages(s, count, Ghost(a), hw);
        let ghost cleared = *self;
        self.program[s] = None;
        proof {
            let log = old(hw).log();
            let end = a.end_of(s as int);
            assert(hw.log() =~= log + end);
            cleared.tables_stay(*self);
            assert forall|t: int| 0 <= t < SPACES implies self.own_of(t) =~= #[trigger] b.own[t] by {
                assert(hidden@.own[t] == hidden.own_of(t));
            }
            assert(self@.own =~= b.own);
            assert(self@.program =~= b.program);
            assert(self@ == b);
            assert(self.records_agree()) by {
                assert forall|p: int| 0 <= p < SECURE_PAGES implies #[trigger] self.used@[p] == !b.is_free(p) by {
                    a.free_after_end(s as int, p);
                    assert(self.used@[p] == cleared.used@[p]);
                }
                assert forall|s2: int, place: int| 0 <= s2 < SPACES && 0 <= place < PLACES implies #[trigger] self.shown@[s2]@[place] == match b.shared[s2][place] {
                    Some(m) => m.pages.len(),
                    None => 0,
                } by {
                    assert(hidden.shown@[s2]@[place] == self.shown@[s2]@[place]);
                }
            }
            assert(self@.sound());
            assert(pages_are_good(self@));
            assert(self.linked(b.ready));
            assert(self.leaves_say(b));
            if b.ready {
                assert forall|p: int| #[trigger] b.is_free(p) implies is_clear(log + end, p) by {
                    a.clear_after_end(s as int, log, p);
                }
            }
        }
    }

    /// Clears all pages of `s`, once no TLB and no table leads to them, and marks them as free.
    fn clear_pages<H: Hardware>(&mut self, s: usize, count: usize, before: Ghost<World>, hw: &mut H)
        requires
            s < SPACES,
            count <= SECURE_PAGES,
            before@.sound() && before@.image == old(self).image,
            before@.own[s as int].len() == count,
            forall|i: int| 0 <= i < count ==> #[trigger] old(self).own@[s as int]@[i] == before@.own[s as int][i],
            pages_are_good(before@.ended(s as int)),
            count > 0 ==> before@.ready,
            old(self).linked(before@.ready),
            old(self).leaves_say(before@.ended(s as int)),
            forall|p: int| 0 <= p < SECURE_PAGES ==> #[trigger] old(self).used@[p] == !before@.is_free(p),
        ensures
            *final(self) == (Spaces { used: final(self).used, ..*old(self) }),
            final(self).linked(before@.ready),
            final(self).leaves_say(before@.ended(s as int)),
            forall|p: int|
                0 <= p < SECURE_PAGES ==> #[trigger] final(self).used@[p] == !(before@.is_free(p) || exists|j: int|
                    0 <= j < count && #[trigger] before@.own[s as int][j] == p),
            final(hw).log() == old(hw).log() + Seq::new(count as nat, |i: int| Done::Cleared { page: before@.own[s as int][i] }),
    {
        let ghost a = before@;
        let ghost b = a.ended(s as int);
        let mut i: usize = 0;
        proof {
            a.end_is_sound(s as int);
            assert(hw.log() =~= old(hw).log() + Seq::new(0, |i: int| Done::Cleared { page: a.own[s as int][i] }));
        }
        while i < count
            invariant
                s < SPACES,
                i <= count <= SECURE_PAGES,
                a == before@ && b == a.ended(s as int),
                a.sound() && b.sound() && pages_are_good(b),
                a.own[s as int].len() == count,
                a.image == self.image,
                count > 0 ==> a.ready,
                self.linked(a.ready),
                self.leaves_say(b),
                *self == (Spaces { used: self.used, ..*old(self) }),
                forall|i: int| 0 <= i < count ==> #[trigger] old(self).own@[s as int]@[i] == a.own[s as int][i],
                forall|p: int|
                    0 <= p < SECURE_PAGES ==> #[trigger] self.used@[p] == !(a.is_free(p) || exists|j: int| 0 <= j < i && #[trigger] a.own[s as int][j] == p),
                hw.log() == old(hw).log() + Seq::new(i as nat, |i: int| Done::Cleared { page: a.own[s as int][i] }),
            decreases count - i,
        {
            let page = self.own[s][i] as usize;
            proof {
                assert(a.space_is_sound(s as int));
                assert(page == a.own[s as int][i as int]);
                assert forall|t: int| 0 <= t < SPACES implies !#[trigger] b.owns(t, page as int) by {
                    a.page_is_gone(s as int, t, i as int);
                }
                self.nobody_reaches(b, page as int);
            }
            hw.clear(self, page);
            let ghost cleared = *self;
            self.used[page] = false;
            proof {
                cleared.tables_stay(*self);
                assert(hw.log() =~= old(hw).log() + Seq::new((i + 1) as nat, |i: int| Done::Cleared { page: a.own[s as int][i] }));
                assert forall|p: int| 0 <= p < SECURE_PAGES implies #[trigger] self.used@[p] == !(a.is_free(p) || exists|j: int|
                    0 <= j < i + 1 && #[trigger] a.own[s as int][j] == p) by {
                    if p == page {
                        assert(a.own[s as int][i as int] == p);
                    } else {
                        assert(self.used@[p] == cleared.used@[p]);
                    }
                }
            }
            i += 1;
        }
    }

    /// The check of every pointer from S-EL0.
    pub fn check(&self, s: usize, va: u64, len: usize, write: bool) -> (r: bool)
        requires
            self.wf(),
            s < SPACES,
            len <= PAGE,
        ensures
            r == self@.allows(s as int, va, len as int, write),
    {
        if va > u64::MAX - len as u64 {
            return false;
        }
        if len == 0 {
            return true;
        }
        // At most two pages, so the first byte and the last one speak for all.
        let last = va + (len as u64 - 1);
        let r = self.check_page(s, va, write) && self.check_page(s, last, write);
        proof {
            let w = self@;
            if r {
                assert forall|a: int| va <= a < va + len implies match #[trigger] w.reach(s as int, a as u64) {
                    Reach::User { memory: Memory::Image(_), .. } => !write,
                    Reach::User { memory: Memory::Secure(_), .. } => true,
                    _ => false,
                } by {
                    let b = a as u64;
                    if b / PAGE == va / PAGE {
                        w.pages_are_whole(s as int, b, va);
                    } else {
                        assert(b / PAGE == last / PAGE);
                        w.pages_are_whole(s as int, b, last);
                    }
                }
            } else {
                // One of the two bytes is the counterexample.
                assert(w.reach(s as int, va as int as u64) == w.reach(s as int, va));
                assert(w.reach(s as int, last as int as u64) == w.reach(s as int, last));
            }
        }
        r
    }

    /// The same for the page of one byte.
    fn check_page(&self, s: usize, va: u64, write: bool) -> (r: bool)
        requires
            self.wf(),
            s < SPACES,
        ensures
            r == match self@.reach(s as int, va) {
                Reach::User { memory: Memory::Image(_), .. } => !write,
                Reach::User { memory: Memory::Secure(_), .. } => true,
                _ => false,
            },
    {
        if va < USER || va >= USER + REGION {
            return false;
        }
        assert(self@.space_is_sound(s as int));
        match &self.program[s] {
            Some(p) => {
                let n = ((va - USER) / PAGE) as usize;
                let own = 1 + p.code + p.constants;
                let gap = own + p.data + p.zero;
                if n == 0 {
                    false
                } else if n < own {
                    !write
                } else {
                    n < gap || gap < n && n <= gap + p.stack
                }
            },
            None => false,
        }
    }

    /// The secure page behind page `n` of a program's own, see `World::own`.
    pub fn own_page(&self, s: usize, n: usize) -> (r: usize)
        requires
            self.wf(),
            s < SPACES,
            n < self@.own[s as int].len(),
        ensures
            r == self@.own[s as int][n as int],
            r < SECURE_PAGES,
    {
        proof {
            assert(self@.space_is_sound(s as int));
            assert(self@.own[s as int] == self.own_of(s as int));
        }
        self.own[s][n] as usize
    }

    /// For TTBR0_EL1: address of the root from which `walk(s, ..)` starts, and the ASID.
    pub fn root(&self, s: usize) -> (r: u64)
        requires
            self.wf(),
            self@.ready,
            s < SPACES,
        ensures
            r == self.root_at(s as int) + asid(s as int) * 0x1_0000_0000_0000,
            self.root_at(s as int) % PAGE == 0,
            self.root_at(s as int) < 0x1_0000_0000_0000,
    {
        let first = (s * TABLES_EACH) as u64;
        assert(first <= TABLES);
        self.at + first * PAGE + asid_of(s) * ADDRESSES
    }
}

} // verus!
