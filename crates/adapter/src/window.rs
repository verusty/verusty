//! The window: one page of address space, through which alone we reach normal memory.
//!
//! It has page tables of its own, in the upper half of the address space (TTBR1_EL1, T1SZ = 34, pages of
//! 4 KB): a root at level 2 and one leaf at level 3. Only this file writes them.
use crate::config::*;
use crate::ram::{RamMap, ADDRESSES};
use vstd::prelude::*;

verus! {

/// The first address that TTBR1_EL1 translates with T1SZ = 34.
pub const TOP: u64 = 0xffff_ffff_c000_0000;
/// The address of the window. The pages after it are never mapped.
pub const WINDOW: u64 = TOP;
/// Bytes that one entry of the root covers.
pub const ROOT_SPAN: u64 = 0x20_0000;

/// MAIR_EL1 for all our page tables: attribute 0 is a device (nGnRnE), 1 is normal memory, cached, write-back.
pub const MAIR: u64 = 0xff00;

// Bits of an entry, as the Arm architecture defines them for level 3 of the translation at EL1.
pub const VALID: u64 = 1;
/// At level 3 a page, above it the address of the next table.
pub const PAGE_OR_TABLE: u64 = 1 << 1;
/// Which attribute of `MAIR`.
pub const ATTRIBUTE: u64 = 7 << 2;
/// Attribute 1 of `MAIR`.
pub const CACHED: u64 = 1 << 2;
/// The address belongs to the normal world. The hardware then refuses secure memory.
pub const NON_SECURE: u64 = 1 << 5;
pub const EL0: u64 = 1 << 6;
pub const READ_ONLY: u64 = 1 << 7;
pub const INNER_SHAREABLE: u64 = 3 << 8;
pub const ACCESSED: u64 = 1 << 10;
pub const NO_EXECUTE_EL1: u64 = 1 << 53;
pub const NO_EXECUTE_EL0: u64 = 1 << 54;
pub const ADDRESS: u64 = 0x0000_ffff_ffff_f000;
/// The bits of a leaf entry to which `leaf_entry` gives a meaning.
pub const LEAF_BITS: u64 = VALID | PAGE_OR_TABLE | ATTRIBUTE | NON_SECURE | EL0 | READ_ONLY | INNER_SHAREABLE | ACCESSED
    | NO_EXECUTE_EL1 | NO_EXECUTE_EL0;
/// What each page in the window has.
const SHOWN: u64 = VALID | PAGE_OR_TABLE | CACHED | NON_SECURE | INNER_SHAREABLE | ACCESSED | NO_EXECUTE_EL1 | NO_EXECUTE_EL0;

/// What the hardware makes of an address.
pub ghost enum Reach {
    /// The access faults.
    Nothing,
    Page { page: u64, non_secure: bool, write: bool, execute: bool, el0: bool, cached: bool },
    /// Something that this file never sets up, such as a block, or a bit whose meaning is left out here.
    Other,
}

/// An entry of level 3. Our model of the hardware, to be compared with the Arm manual.
pub open spec fn leaf_entry(e: u64) -> Reach {
    if e & VALID == 0 || e & PAGE_OR_TABLE == 0 {
        Reach::Nothing
    } else if e & !(ADDRESS | LEAF_BITS) != 0 || e & ACCESSED == 0 {
        Reach::Other
    } else {
        Reach::Page {
            page: e & ADDRESS,
            non_secure: e & NON_SECURE != 0,
            write: e & READ_ONLY == 0,
            execute: e & NO_EXECUTE_EL1 == 0 || e & NO_EXECUTE_EL0 == 0,
            el0: e & EL0 != 0,
            // As Linux maps it. Otherwise we could read what is not in the caches yet.
            cached: e & ATTRIBUTE == CACHED && e & INNER_SHAREABLE == INNER_SHAREABLE,
        }
    }
}

/// The walk from TTBR1_EL1, for any address. `leaf` lies at address `leaf_at`.
pub open spec fn walk(root: Seq<u64>, leaf_at: u64, leaf: Seq<u64>, va: u64) -> Reach {
    if va < TOP {
        Reach::Nothing
    } else {
        let e = root[(va - TOP) / (ROOT_SPAN as int)];
        if e & VALID == 0 {
            Reach::Nothing
        } else if e & PAGE_OR_TABLE != 0 && e & !(ADDRESS | VALID | PAGE_OR_TABLE) == 0 && e & ADDRESS == leaf_at {
            leaf_entry(leaf[(va - TOP) / (PAGE as int) % (PAGE_WORDS as int)])
        } else {
            Reach::Other
        }
    }
}

/// The page that is mapped now.
pub ghost struct Shown {
    pub page: u64,
    pub write: bool,
}

/// An entry of the root that leads to the table at `leaf_at`, and does nothing else.
spec fn leads_to(e: u64, leaf_at: u64) -> bool {
    &&& e & VALID != 0
    &&& e & PAGE_OR_TABLE != 0
    &&& e & !(ADDRESS | VALID | PAGE_OR_TABLE) == 0
    &&& e & ADDRESS == leaf_at
}

proof fn zero_leads_nowhere()
    ensures
        0u64 & VALID == 0,
        leaf_entry(0) is Nothing,
{
    assert(0u64 & 1 == 0) by (bit_vector);
}

/// The one calculation with bits: the entry that `open` writes means what it should.
proof fn entry_is_safe(page: u64, write: bool, e: u64)
    requires
        page % PAGE == 0,
        page < ADDRESSES,
        e == page | SHOWN | if write { 0 } else { READ_ONLY },
    ensures
        leaf_entry(e) == (Reach::Page { page, non_secure: true, write, execute: false, el0: false, cached: true }),
{
    let ro: u64 = if write { 0 } else { READ_ONLY };
    assert(1u64 << 7 != 0) by (bit_vector);
    assert({
        &&& e & 1 != 0
        &&& e & (1u64 << 1) != 0
        &&& e & !(0x0000_ffff_ffff_f000u64 | (1u64 | (1u64 << 1) | (7u64 << 2) | (1u64 << 5) | (1u64 << 6) | (1u64 << 7) | (3u64 << 8) | (1u64 << 10)
            | (1u64 << 53) | (1u64 << 54))) == 0
        &&& e & (1u64 << 10) != 0
        &&& e & 0x0000_ffff_ffff_f000 == page
        &&& e & (1u64 << 5) != 0
        &&& (e & (1u64 << 7) == 0 <==> ro == 0)
        &&& e & (1u64 << 53) != 0
        &&& e & (1u64 << 54) != 0
        &&& e & (1u64 << 6) == 0
        &&& e & (7u64 << 2) == 1u64 << 2
        &&& e & (3u64 << 8) == 3u64 << 8
    }) by (bit_vector)
        requires
            page % 4096 == 0,
            page < 0x1_0000_0000_0000,
            ro == 0 || ro == 1u64 << 7,
            e == page | (1u64 | (1u64 << 1) | (1u64 << 2) | (1u64 << 5) | (3u64 << 8) | (1u64 << 10) | (1u64 << 53) | (1u64 << 54)) | ro,
    ;
}

/// The tables come first, each in a page of its own, since the hardware reads them.
#[repr(C, align(4096))]
pub struct Window {
    leaf: [u64; PAGE_WORDS],
    root: [u64; PAGE_WORDS],
    leaf_at: u64,
    /// How often `set_leaf` has run. Takes no room.
    changes: Ghost<nat>,
}

impl Window {
    pub closed spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 < i < PAGE_WORDS ==> #[trigger] self.leaf@[i] == 0
        &&& forall|i: int| 0 < i < PAGE_WORDS ==> #[trigger] self.root@[i] == 0
        &&& match leaf_entry(self.leaf@[0]) {
            Reach::Nothing => self.leaf@[0] == 0,
            Reach::Page { non_secure, execute, el0, cached, .. } => non_secure && !execute && !el0 && cached,
            Reach::Other => false,
        }
        &&& self.root@[0] == 0 || leads_to(self.root@[0], self.leaf_at)
        &&& self.shown() is Some ==> self.linked()
    }

    pub closed spec fn linked(&self) -> bool {
        self.root@[0] != 0
    }

    pub closed spec fn shown(&self) -> Option<Shown> {
        match leaf_entry(self.leaf@[0]) {
            Reach::Page { page, write, .. } => Some(Shown { page, write }),
            _ => None,
        }
    }

    /// How often the entry of the window was written since the start. The hardware may take up an entry as soon as it
    /// is written, without an access, so a `sync` has to follow each one: see `machine::in_step`.
    pub closed spec fn changes(&self) -> nat {
        self.changes@
    }

    pub closed spec fn reach(&self, va: u64) -> Reach {
        walk(self.root@, self.leaf_at, self.leaf@, va)
    }

    pub const fn empty() -> (r: Self)
        ensures
            r.wf(),
            !r.linked(),
            r.shown() is None,
    {
        proof {
            zero_leads_nowhere();
        }
        Window { leaf: [0; PAGE_WORDS], root: [0; PAGE_WORDS], leaf_at: 0, changes: Ghost(0) }
    }

    /// The hardware reads these two tables. Their addresses are also what boot code and tests need.
    pub fn leaf(&self) -> &[u64; PAGE_WORDS] {
        &self.leaf
    }

    pub fn root(&self) -> &[u64; PAGE_WORDS] {
        &self.root
    }

    /// Enters the leaf into the root, once this structure has its final place. `leaf_at` is the physical
    /// address of `leaf()`. False if that is no address of a page.
    pub fn link(&mut self, leaf_at: u64) -> (r: bool)
        requires
            old(self).wf(),
            old(self).shown() is None,
        ensures
            final(self).wf(),
            r == (leaf_at % PAGE == 0 && leaf_at < ADDRESSES),
            final(self).linked() == (r || old(self).linked()),
            final(self).shown() is None,
            final(self).changes() == old(self).changes(),
    {
        if leaf_at % PAGE != 0 || leaf_at >= ADDRESSES {
            return false;
        }
        let e = leaf_at | VALID | PAGE_OR_TABLE;
        assert(leads_to(e, leaf_at) && e != 0) by {
            assert(e & 1 != 0 && e & (1u64 << 1) != 0 && e & !(0x0000_ffff_ffff_f000u64 | 1 | (1u64 << 1)) == 0
                && e & 0x0000_ffff_ffff_f000 == leaf_at && e != 0) by (bit_vector)
                requires
                    leaf_at % 4096 == 0,
                    leaf_at < 0x1_0000_0000_0000,
                    e == leaf_at | 1 | (1u64 << 1),
            ;
        }
        self.root[0] = e;
        self.leaf_at = leaf_at;
        true
    }

    /// The only place that writes the leaf.
    fn set_leaf(&mut self, e: u64)
        ensures
            *final(self) == (Window { leaf: final(self).leaf, changes: final(self).changes, ..*old(self) }),
            final(self).leaf@ == old(self).leaf@.update(0, e),
            final(self).changes() == old(self).changes() + 1,
    {
        self.leaf[0] = e;
        self.changes = Ghost(self.changes@ + 1);
    }

    /// Maps a page of normal memory, cached, non-secure, never executable. The hardware may still
    /// remember the page before: `machine` leaves a step between `close` and `open`.
    pub fn open(&mut self, page: u64, write: bool, map: &RamMap) -> (r: bool)
        requires
            old(self).wf(),
            old(self).shown() is None,
            map.wf(),
        ensures
            final(self).wf(),
            final(self).linked() == old(self).linked(),
            r == (old(self).linked() && map@.normal(page)),
            final(self).shown() == if r { Some(Shown { page, write }) } else { None },
            final(self).changes() == old(self).changes() + if r { 1nat } else { 0 },
    {
        if self.root[0] == 0 || !map.is_normal(page) {
            return false;
        }
        let e = page | SHOWN | if write { 0 } else { READ_ONLY };
        proof {
            entry_is_safe(page, write, e);
        }
        self.set_leaf(e);
        true
    }

    pub fn close(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).linked() == old(self).linked(),
            final(self).shown() is None,
            final(self).changes() == old(self).changes() + if old(self).shown() is Some { 1nat } else { 0 },
    {
        proof {
            zero_leads_nowhere();
        }
        if self.leaf[0] != 0 {
            self.set_leaf(0);
        }
    }

    /// For every address: the tables lead nowhere, or from the window to the page that is shown, in normal
    /// memory, not executable, and not for EL0.
    pub proof fn window_reaches_only_what_is_shown(&self, va: u64)
        requires
            self.wf(),
        ensures
            match self.shown() {
                Some(s) if WINDOW <= va < WINDOW + PAGE => self.reach(va) == (Reach::Page {
                    page: s.page,
                    non_secure: true,
                    write: s.write,
                    execute: false,
                    el0: false,
                    cached: true,
                }),
                _ => self.reach(va) is Nothing,
            },
    {
        zero_leads_nowhere();
        if va >= TOP {
            let r = (va - TOP) / (ROOT_SPAN as int);
            assert(0 <= r < PAGE_WORDS);
            if r == 0 && self.root@[0] != 0 {
                let l = (va - TOP) / (PAGE as int) % (PAGE_WORDS as int);
                assert(l == 0 <==> va < WINDOW + PAGE);
                assert(0 <= l < PAGE_WORDS);
                assert(l != 0 ==> self.leaf@[l] == 0);
            } else {
                assert(self.root@[r] == 0);
            }
        }
    }
}

} // verus!
