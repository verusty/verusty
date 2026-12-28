//! The numbers of FF-A, and the eight registers of each answer.
use vstd::prelude::*;

verus! {

pub const ERROR: u32 = 0x8400_0060;
pub const SUCCESS: u32 = 0x8400_0061;
pub const INTERRUPT: u32 = 0x8400_0062;
pub const VERSION: u32 = 0x8400_0063;
pub const FEATURES: u32 = 0x8400_0064;
pub const RX_RELEASE: u32 = 0x8400_0065;
pub const RXTX_MAP: u32 = 0xc400_0066;
pub const RXTX_UNMAP: u32 = 0x8400_0067;
pub const PARTITION_INFO_GET: u32 = 0x8400_0068;
pub const ID_GET: u32 = 0x8400_0069;
pub const DIRECT_REQ: u32 = 0x8400_006f;
pub const DIRECT_RESP: u32 = 0x8400_0070;
pub const MEM_SHARE: u32 = 0xc400_0073;
pub const MEM_RECLAIM: u32 = 0x8400_0077;
pub const MEM_FRAG_RX: u32 = 0x8400_007a;
pub const MEM_FRAG_TX: u32 = 0x8400_007b;
pub const NORMAL_WORLD_RESUME: u32 = 0x8400_007c;
pub const SPM_ID_GET: u32 = 0x8400_0085;

pub const NOT_SUPPORTED: i32 = -1;
pub const INVALID_PARAMETERS: i32 = -2;
pub const NO_MEMORY: i32 = -3;
pub const BUSY: i32 = -4;
pub const DENIED: i32 = -6;

/// 1.1, whatever is asked.
pub const OUR_VERSION: u32 = 0x1_0001;
/// Source and destination in one register: from Linux to the endpoint, and from TF-A to us.
pub const FROM_LINUX: u32 = 0x0000_8001;
pub const FROM_TF_A: u32 = 0xffff_8000;
/// The messages of TF-A, in w2.
pub const ASKS_VERSION: u32 = 0x8000_0008;
pub const ASKS_POWER: u32 = 0x8000_0000;

/// The list of partitions: ours, 32 contexts, takes direct requests, 64 bits, with OP-TEE's UUID.
pub const PARTITIONS: [u64; 3] = [0x0000_0101_0020_8001, 0xe311_f8e7_e078_6148, 0x1bc5_d5a5_0200_5ebc];

/// Everything that can be answered. Nothing else gets into the registers.
#[derive(Clone, Copy)]
pub enum Answer {
    /// In w3 to w7, from the endpoint.
    Reply { w: [u32; 5] },
    Failed { code: i32 },
    Done,
    /// One partition.
    Count,
    /// One entry of 24 bytes is in the buffer of Linux.
    Listed,
    Shared { id: u64 },
    /// More of the list is needed. `sent` bytes are here.
    More { id: u64, sent: u32 },
    Version,
    /// A core goes off.
    PowerDone,
    /// A secure interrupt was handled.
    Resume,
}

pub open spec fn words_of(a: Answer) -> Seq<u64> {
    match a {
        Answer::Reply { w } => seq![DIRECT_RESP as u64, 0x8001_0000, 0, w[0] as u64, w[1] as u64, w[2] as u64, w[3] as u64, w[4] as u64],
        Answer::Failed { code } => seq![ERROR as u64, 0, code as u32 as u64, 0, 0, 0, 0, 0],
        Answer::Done => seq![SUCCESS as u64, 0, 0, 0, 0, 0, 0, 0],
        Answer::Count => seq![SUCCESS as u64, 0, 1, 0, 0, 0, 0, 0],
        Answer::Listed => seq![SUCCESS as u64, 0, 1, 24, 0, 0, 0, 0],
        Answer::Shared { id } => seq![SUCCESS as u64, 0, id % 0x1_0000_0000, id / 0x1_0000_0000, 0, 0, 0, 0],
        Answer::More { id, sent } => seq![MEM_FRAG_RX as u64, id % 0x1_0000_0000, id / 0x1_0000_0000, sent as u64, 0, 0, 0, 0],
        Answer::Version => seq![DIRECT_RESP as u64, 0x8000_ffff, 0x8000_0009, OUR_VERSION as u64, 0, 0, 0, 0],
        Answer::PowerDone => seq![DIRECT_RESP as u64, 0x8000_ffff, 0x8000_0002, 0, 0, 0, 0, 0],
        Answer::Resume => seq![NORMAL_WORLD_RESUME as u64, 0, 0, 0, 0, 0, 0, 0],
    }
}

pub fn answer(a: Answer) -> (r: [u64; 8])
    ensures
        r@ == words_of(a),
{
    let r = match a {
        Answer::Reply { w } => [DIRECT_RESP as u64, 0x8001_0000, 0, w[0] as u64, w[1] as u64, w[2] as u64, w[3] as u64, w[4] as u64],
        Answer::Failed { code } => [ERROR as u64, 0, code as u32 as u64, 0, 0, 0, 0, 0],
        Answer::Done => [SUCCESS as u64, 0, 0, 0, 0, 0, 0, 0],
        Answer::Count => [SUCCESS as u64, 0, 1, 0, 0, 0, 0, 0],
        Answer::Listed => [SUCCESS as u64, 0, 1, 24, 0, 0, 0, 0],
        Answer::Shared { id } => [SUCCESS as u64, 0, id % 0x1_0000_0000, id / 0x1_0000_0000, 0, 0, 0, 0],
        Answer::More { id, sent } => [MEM_FRAG_RX as u64, id % 0x1_0000_0000, id / 0x1_0000_0000, sent as u64, 0, 0, 0, 0],
        Answer::Version => [DIRECT_RESP as u64, 0x8000_ffff, 0x8000_0009, OUR_VERSION as u64, 0, 0, 0, 0],
        Answer::PowerDone => [DIRECT_RESP as u64, 0x8000_ffff, 0x8000_0002, 0, 0, 0, 0, 0],
        Answer::Resume => [NORMAL_WORLD_RESUME as u64, 0, 0, 0, 0, 0, 0, 0],
    };
    assert(r@ =~= words_of(a));
    r
}

} // verus!
