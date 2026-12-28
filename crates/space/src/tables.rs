//! The page tables as the hardware reads them: what the bits of an entry mean, and the walk from `TTBR0_EL1`.
//!
//! This is our model of the hardware, to be compared with the Arm manual. It holds in secure state, for S-EL1 and S-EL0
//! with pages of 4 KB, and for these values of the image: `TCR_EL1` with T0SZ = 25, so three levels, and with TBI0, HPD0,
//! HA, HD and DS = 0; `MAIR_EL1` with normal memory, cached and write-back, as attribute 1; `SCTLR_EL1`.WXN = 1 only
//! takes rights away that we never give. `TCR2_EL1` has to be 0, as it is for a chip without FEAT_TCR2: with
//! FEAT_S1PIE the bits for rights could mean something else. `tests/tables.rs` compares the bits with `aarch64-paging`.
#[cfg(verus_only)]
use crate::spaces::*;
use vstd::prelude::*;

verus! {

/// Entries of one table. Each has 8 bytes.
pub const ENTRIES: usize = 512;
/// What one entry of a root maps.
pub const ROOT_SPAN: u64 = 0x4000_0000;
/// The first address that a walk does not translate: 39 bits, since T0SZ = 25.
pub const WALK_END: u64 = 0x80_0000_0000;
/// The first physical address that no entry can hold.
pub const ADDRESSES: u64 = 0x1_0000_0000_0000;

// Bits of an entry, for translation at EL1 and EL0.
pub const VALID: u64 = 1;
/// At level 3 a page, above it the address of the next table.
pub const PAGE_OR_TABLE: u64 = 1 << 1;
/// Which attribute of `MAIR_EL1`.
pub const ATTRIBUTE: u64 = 7 << 2;
/// Attribute 1.
pub const CACHED: u64 = 1 << 2;
/// The address belongs to the normal world. The hardware then refuses secure memory. Without it, the other way round.
pub const NON_SECURE: u64 = 1 << 5;
/// S-EL0 may read, and write if the entry is not `READ_ONLY`.
pub const EL0: u64 = 1 << 6;
pub const READ_ONLY: u64 = 1 << 7;
pub const INNER_SHAREABLE: u64 = 3 << 8;
/// Without it the first access faults.
pub const ACCESSED: u64 = 1 << 10;
/// A TLB uses the entry only together with the ASID under which it was read.
pub const NOT_GLOBAL: u64 = 1 << 11;
pub const NO_EXECUTE_EL1: u64 = 1 << 53;
pub const NO_EXECUTE_EL0: u64 = 1 << 54;
pub const ADDRESS: u64 = 0x0000_ffff_ffff_f000;
/// The bits of a page entry to which `leaf_entry` gives a meaning.
pub const LEAF_BITS: u64 = VALID | PAGE_OR_TABLE | ATTRIBUTE | NON_SECURE | EL0 | READ_ONLY | INNER_SHAREABLE | ACCESSED | NOT_GLOBAL
    | NO_EXECUTE_EL1 | NO_EXECUTE_EL0;
/// What each page of S-EL0 has.
pub const USER_PAGE: u64 = VALID | PAGE_OR_TABLE | CACHED | EL0 | INNER_SHAREABLE | ACCESSED | NOT_GLOBAL | NO_EXECUTE_EL1;

/// What the hardware finds in memory.
pub ghost struct InMemory {
    /// Table `t` lies at address `at + t * PAGE`.
    pub tables: Seq<Seq<u64>>,
    pub at: u64,
    /// The entry of the kernel's root for the first GB.
    pub kernel: u64,
    /// Secure page `p` lies at `pool + p * PAGE`.
    pub pool: u64,
    /// Where the image holds programs.
    pub image: (u64, u64),
}

/// Leads to another table, and does nothing else: no limits for all that lies below.
pub open spec fn is_table(e: u64) -> bool {
    e & VALID != 0 && e & PAGE_OR_TABLE != 0 && e & !(ADDRESS | VALID | PAGE_OR_TABLE) == 0
}

impl InMemory {
    /// Which memory a page is. The two worlds have physical addresses of their own.
    pub open spec fn memory_at(self, page: u64, non_secure: bool) -> Option<Memory> {
        if non_secure {
            Some(Memory::Normal(page))
        } else if self.pool <= page < self.pool + SECURE_PAGES * PAGE && (page - self.pool) % (PAGE as int) == 0 {
            Some(Memory::Secure((page - self.pool) / (PAGE as int)))
        } else if self.image.0 <= page && page + PAGE <= self.image.1 {
            Some(Memory::Image(page as int))
        } else {
            None
        }
    }

    /// An entry of level 3.
    pub open spec fn leaf_entry(self, e: u64) -> Reach {
        if e & VALID == 0 || e & PAGE_OR_TABLE == 0 {
            Reach::Nothing
        } else if e & !(ADDRESS | LEAF_BITS) != 0 || e & ACCESSED == 0 || e & EL0 == 0 || e & NOT_GLOBAL == 0 || e & NO_EXECUTE_EL1 == 0
            || e & ATTRIBUTE != CACHED || e & INNER_SHAREABLE != INNER_SHAREABLE {
            Reach::Other
        } else {
            match self.memory_at(e & ADDRESS, e & NON_SECURE != 0) {
                Some(memory) => Reach::User { memory, write: e & READ_ONLY == 0, execute: e & NO_EXECUTE_EL0 == 0 },
                None => Reach::Other,
            }
        }
    }

    /// Entry `index` of the table at address `table`. None if it is not one of ours.
    pub open spec fn fetch(self, table: u64, index: int) -> Option<u64> {
        let t = (table - self.at) / (PAGE as int);
        if self.at <= table && (table - self.at) % (PAGE as int) == 0 && t < self.tables.len() {
            Some(self.tables[t][index])
        } else {
            None
        }
    }

    /// The walk from the root at address `root`, levels 1 to 3. For the upper half of the address space there is
    /// `TTBR1_EL1`, whose tables hold nothing for S-EL0: `window::window_reaches_only_what_is_shown`.
    pub open spec fn walk(self, root: u64, va: u64) -> Reach {
        if va >= WALK_END {
            Reach::Nothing
        } else {
            match self.fetch(root, va as int / ROOT_SPAN as int) {
                Some(e) => if e & VALID == 0 {
                    Reach::Nothing
                } else if va < ROOT_SPAN && e == self.kernel {
                    Reach::Kernel
                } else if !is_table(e) {
                    Reach::Other
                } else {
                    self.walk_2(e & ADDRESS, va)
                },
                None => Reach::Other,
            }
        }
    }

    /// From a table of level 2.
    pub open spec fn walk_2(self, table: u64, va: u64) -> Reach {
        match self.fetch(table, va as int / REGION as int % ENTRIES as int) {
            Some(e) => if e & VALID == 0 {
                Reach::Nothing
            } else if !is_table(e) {
                Reach::Other
            } else {
                match self.fetch(e & ADDRESS, va as int / PAGE as int % ENTRIES as int) {
                    Some(e) => self.leaf_entry(e),
                    None => Reach::Other,
                }
            },
            None => Reach::Other,
        }
    }
}

/// The entry for a page of S-EL0.
pub open spec fn page_entry(page: u64, normal: bool, write: bool, execute: bool) -> u64 {
    page | USER_PAGE | (if normal { NON_SECURE } else { 0 }) | (if write { 0 } else { READ_ONLY }) | (if execute { 0 } else { NO_EXECUTE_EL0 })
}

pub fn make_page_entry(page: u64, normal: bool, write: bool, execute: bool) -> (e: u64)
    ensures
        e == page_entry(page, normal, write, execute),
{
    page | USER_PAGE | (if normal { NON_SECURE } else { 0 }) | (if write { 0 } else { READ_ONLY }) | (if execute { 0 } else { NO_EXECUTE_EL0 })
}

/// The entry for the next table.
pub open spec fn table_entry(table: u64) -> u64 {
    table | VALID | PAGE_OR_TABLE
}

pub proof fn zero_leads_nowhere(m: InMemory)
    ensures
        0u64 & VALID == 0,
        m.leaf_entry(0) is Nothing,
{
    assert(0u64 & 1 == 0) by (bit_vector);
}

pub proof fn table_entry_leads_there(table: u64)
    requires
        table % PAGE == 0,
        table < ADDRESSES,
    ensures
        is_table(table_entry(table)),
        table_entry(table) & ADDRESS == table,
{
    let e = table_entry(table);
    assert(e & 1 != 0 && e & (1u64 << 1) != 0 && e & !(0x0000_ffff_ffff_f000u64 | 1 | (1u64 << 1)) == 0 && e & 0x0000_ffff_ffff_f000 == table)
        by (bit_vector)
        requires
            table % 4096 == 0,
            table < 0x1_0000_0000_0000,
            e == table | 1 | (1u64 << 1),
    ;
}

/// The one calculation with bits: the hardware reads in an entry what we wrote into it.
pub proof fn page_entry_means(m: InMemory, page: u64, normal: bool, write: bool, execute: bool)
    requires
        page % PAGE == 0,
        page < ADDRESSES,
    ensures
        m.leaf_entry(page_entry(page, normal, write, execute)) == match m.memory_at(page, normal) {
            Some(memory) => Reach::User { memory, write, execute },
            None => Reach::Other,
        },
{
    let e = page_entry(page, normal, write, execute);
    let ns: u64 = if normal { NON_SECURE } else { 0 };
    let ro: u64 = if write { 0 } else { READ_ONLY };
    let xn: u64 = if execute { 0 } else { NO_EXECUTE_EL0 };
    assert(1u64 << 5 != 0 && 1u64 << 7 != 0 && 1u64 << 54 != 0) by (bit_vector);
    assert({
        &&& e & 1 != 0
        &&& e & (1u64 << 1) != 0
        &&& e & !(0x0000_ffff_ffff_f000u64 | (1u64 | (1u64 << 1) | (7u64 << 2) | (1u64 << 5) | (1u64 << 6) | (1u64 << 7) | (3u64 << 8) | (1u64 << 10)
            | (1u64 << 11) | (1u64 << 53) | (1u64 << 54))) == 0
        &&& e & (1u64 << 10) != 0
        &&& e & (1u64 << 6) != 0
        &&& e & (1u64 << 11) != 0
        &&& e & (1u64 << 53) != 0
        &&& e & (7u64 << 2) == 1u64 << 2
        &&& e & (3u64 << 8) == 3u64 << 8
        &&& e & 0x0000_ffff_ffff_f000 == page
        &&& (e & (1u64 << 5) == 0 <==> ns == 0)
        &&& (e & (1u64 << 7) == 0 <==> ro == 0)
        &&& (e & (1u64 << 54) == 0 <==> xn == 0)
    }) by (bit_vector)
        requires
            page % 4096 == 0,
            page < 0x1_0000_0000_0000,
            ns == 0 || ns == 1u64 << 5,
            ro == 0 || ro == 1u64 << 7,
            xn == 0 || xn == 1u64 << 54,
            e == page | (1u64 | (1u64 << 1) | (1u64 << 2) | (1u64 << 6) | (3u64 << 8) | (1u64 << 10) | (1u64 << 11) | (1u64 << 53)) | ns | ro | xn,
    ;
}

} // verus!
