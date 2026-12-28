//! Function numbers, return codes, and the fast calls, which need no state.
use crate::config::THREADS;
use crate::message::RPC_PARAMS;
use vstd::prelude::*;

verus! {

pub const CALLS_COUNT: u32 = 0xbf00_ff00;
pub const CALLS_UID: u32 = 0xbf00_ff01;
pub const CALLS_REVISION: u32 = 0xbf00_ff03;
pub const GET_OS_UUID: u32 = 0xb200_0000;
pub const GET_OS_REVISION: u32 = 0xb200_0001;
pub const EXCHANGE_CAPABILITIES: u32 = 0xb200_0009;
pub const DISABLE_SHM_CACHE: u32 = 0xb200_000a;
pub const ENABLE_SHM_CACHE: u32 = 0xb200_000b;
pub const GET_THREAD_COUNT: u32 = 0xb200_000f;

pub const RETURN_FROM_RPC: u32 = 0x3200_0003;
pub const CALL_WITH_ARG: u32 = 0x3200_0004;
pub const CALL_WITH_RPC_ARG: u32 = 0x3200_0012;
pub const CALL_WITH_REGD_ARG: u32 = 0x3200_0013;

/// The functions above.
pub const COUNT: u32 = 13;

pub const RETURN_OK: u32 = 0;
pub const RETURN_ETHREAD_LIMIT: u32 = 1;
/// Only if the kernel names a wrong core, or one that runs a TA.
pub const RETURN_EBUSY: u32 = 2;
pub const RETURN_ERESUME: u32 = 3;
pub const RETURN_EBADADDR: u32 = 4;
pub const RETURN_EBADCMD: u32 = 5;
pub const RETURN_ENOTAVAIL: u32 = 7;
pub const RETURN_UNKNOWN_FUNCTION: u32 = 0xffff_ffff;

/// The interface that we speak. Linux compares the UID and the major revision.
pub const API_UID: [u32; 4] = [0x384f_b3e0, 0xe7f8_11e3, 0xaf63_0002, 0xa5d5_c51b];
pub const API_REVISION_MAJOR: u32 = 2;
pub const API_REVISION_MINOR: u32 = 0;
/// Verusty's own, a random UUID: we do not claim to be OP-TEE. Linux does not ask.
pub const OS_UUID: [u32; 4] = [0xb9bd_f9ab, 0xc1a5_40a6, 0x9849_dac5, 0x018e_70ca];
/// Linux prints it. Keep in step with the version in Cargo.toml.
pub const OS_REVISION_MAJOR: u32 = 0;
pub const OS_REVISION_MINOR: u32 = 1;

/// The only capability that the normal world can have, and it changes nothing for us.
pub const NSEC_CAP_UNIPROCESSOR: u32 = 1;
/// Messages may lie anywhere in normal memory, and memory can be registered.
pub const SEC_CAP_DYNAMIC_SHM: u32 = 1 << 2;
/// Room for the message of an RPC follows each message, so no RPC has to ask for it.
pub const SEC_CAP_RPC_ARG: u32 = 1 << 6;
/// A parameter of a TA can be NULL.
pub const SEC_CAP_MEMREF_NULL: u32 = 1 << 4;
pub const CAPABILITIES: u32 = 0x54;

/// Only the low half of a register counts in the 32-bit calling convention.
pub open spec fn low(x: u64) -> u32 {
    (x % 0x1_0000_0000) as u32
}

pub open spec fn high(x: u64) -> u32 {
    (x / 0x1_0000_0000) as u32
}

/// The right answer in w0 to w3. A register without a meaning is 0.
pub open spec fn fast_answer(function: u32, a1: u32) -> Seq<u32> {
    if function == CALLS_COUNT {
        seq![COUNT, 0, 0, 0]
    } else if function == CALLS_UID {
        API_UID@
    } else if function == CALLS_REVISION {
        seq![API_REVISION_MAJOR, API_REVISION_MINOR, 0, 0]
    } else if function == GET_OS_UUID {
        OS_UUID@
    } else if function == GET_OS_REVISION {
        // The third is a build number, where 0 means none.
        seq![OS_REVISION_MAJOR, OS_REVISION_MINOR, 0, 0]
    } else if function == EXCHANGE_CAPABILITIES {
        if a1 == 0 || a1 == NSEC_CAP_UNIPROCESSOR {
            seq![RETURN_OK, CAPABILITIES, 0, RPC_PARAMS]
        } else {
            seq![RETURN_ENOTAVAIL, CAPABILITIES, 0, 0]
        }
    } else if function == DISABLE_SHM_CACHE {
        // We never cache anything, so nothing is left to free.
        seq![RETURN_ENOTAVAIL, 0, 0, 0]
    } else if function == ENABLE_SHM_CACHE {
        // A permission, of which we make no use.
        seq![RETURN_OK, 0, 0, 0]
    } else if function == GET_THREAD_COUNT {
        seq![RETURN_OK, THREADS as u32, 0, 0]
    } else {
        unknown()
    }
}

pub open spec fn unknown() -> Seq<u32> {
    seq![RETURN_UNKNOWN_FUNCTION, 0, 0, 0]
}

/// `low` and `high` for the code.
pub fn low_half(x: u64) -> (r: u32)
    ensures
        r == low(x),
{
    (x % 0x1_0000_0000) as u32
}

pub fn high_half(x: u64) -> (r: u32)
    ensures
        r == high(x),
{
    (x / 0x1_0000_0000) as u32
}

/// A fast call. `x` is x0 to x7 as Linux left them.
pub fn fast_call(x: [u64; 8]) -> (r: [u32; 4])
    ensures
        r@ == fast_answer(low(x[0]), low(x[1])),
{
    let function = low_half(x[0]);
    let a1 = low_half(x[1]);
    let r = if function == CALLS_COUNT {
        [COUNT, 0, 0, 0]
    } else if function == CALLS_UID {
        API_UID
    } else if function == CALLS_REVISION {
        [API_REVISION_MAJOR, API_REVISION_MINOR, 0, 0]
    } else if function == GET_OS_UUID {
        OS_UUID
    } else if function == GET_OS_REVISION {
        [OS_REVISION_MAJOR, OS_REVISION_MINOR, 0, 0]
    } else if function == EXCHANGE_CAPABILITIES {
        if a1 == 0 || a1 == NSEC_CAP_UNIPROCESSOR {
            [RETURN_OK, CAPABILITIES, 0, RPC_PARAMS]
        } else {
            [RETURN_ENOTAVAIL, CAPABILITIES, 0, 0]
        }
    } else if function == DISABLE_SHM_CACHE {
        [RETURN_ENOTAVAIL, 0, 0, 0]
    } else if function == ENABLE_SHM_CACHE {
        [RETURN_OK, 0, 0, 0]
    } else if function == GET_THREAD_COUNT {
        [RETURN_OK, THREADS as u32, 0, 0]
    } else {
        [RETURN_UNKNOWN_FUNCTION, 0, 0, 0]
    };
    assert(r@ =~= fast_answer(function, a1));
    r
}

/// The three capabilities are all that we offer.
proof fn capabilities_are_the_three()
    ensures
        CAPABILITIES == SEC_CAP_DYNAMIC_SHM | SEC_CAP_MEMREF_NULL | SEC_CAP_RPC_ARG,
{
    assert(0x54u32 == (1u32 << 2) | (1u32 << 4) | (1u32 << 6)) by (bit_vector);
}

} // verus!
