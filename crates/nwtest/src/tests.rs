//! The tests. Each has an expectation for OP-TEE and for Verusty. Those that send
//! messages are in hostile.rs, and those with a TA in session.rs.
//!
//! What OP-TEE does is taken from its interface file optee_smc.h, with one exception: to an unknown
//! yielding call OP-TEE answers EBADCMD, where that file and the convention ask for UNKNOWN.
use crate::console::{print, println};
use crate::ffa_tests::*;
use crate::framework::{check, Test, TestResult};
use crate::hostile::*;
use crate::session::*;
use crate::smc::{self, call};
use core::cell::UnsafeCell;

/// Stage 1 has the fast calls, and registers memory, but runs no TA.
pub const STAGE1: bool = cfg!(feature = "expect-stage1");
/// Stage 2 runs the test TA. docs/TA.md says what it does.
pub const STAGE2: bool = cfg!(feature = "expect-stage2");
pub const VERUSTY: bool = STAGE1 || STAGE2;
/// BL32 is asked by FF-A, and is the manager of partitions itself. Otherwise by SMC.
pub const FFA: bool = cfg!(feature = "ffa");
pub const EXPECT: &str = match (STAGE1, STAGE2, FFA) {
    (true, ..) => "stage1",
    (_, true, false) => "stage2",
    (_, true, true) => "stage2-ffa",
    (_, _, true) => "optee-ffa",
    _ => "optee",
};
/// Fixed, so that a failure can be repeated.
pub const SEED: u64 = 0x5645_5255_5354_5931;
const RANDOM_CALLS: u32 = 4096;

macro_rules! tests {
    ($list:ident: $($name:ident),* $(,)?) => {
        static $list: &[Test] = &[$(Test { name: stringify!($name), run: $name }),*];
    };
}
/// In the order in which they run. Without a TA there are no sessions.
pub static TESTS: &[&[Test]] = if FFA && VERUSTY {
    &[
        FFA_CALLS,
        FFA_CALLS_OF_VERUSTY,
        SESSIONS,
        SESSIONS_OF_VERUSTY,
        FFA_MEMORY_OF_VERUSTY,
    ]
} else if FFA {
    &[FFA_CALLS, SESSIONS]
} else if STAGE1 {
    &[CALLS, REPORT]
} else if STAGE2 {
    &[CALLS, SESSIONS, NO_ROOM, SESSIONS_OF_VERUSTY, REPORT]
} else {
    &[CALLS, SESSIONS, REPORT]
};
tests![CALLS:
    psci_version,
    smccc_version,
    api_uid,
    api_revision,
    api_call_count,
    os_uuid,
    os_revision,
    exchange_capabilities,
    exchange_capabilities_refuses_unknown,
    thread_count,
    shm_cache_and_notifications,
    unknown_fast,
    unknown_yielding,
    unknown_reserved_bits,
    unknown_trusted_app_range,
    forged_secure_returns,
    resume_never_suspended,
    hostile_message_pointer,
    hostile_message_contents,
    hostile_registers,
    random_calls,
    alive_after_random_calls,
    open_session_device_pta,
    open_session_unknown_ta,
    open_session_malformed,
    commands_without_session,
    unknown_commands,
    message_too_long,
    message_address,
    register_use_unregister,
    register_many_pages,
    register_malformed,
    register_bad_list_address,
    register_bad_pages,
    register_circular_list,
    register_same_cookie,
    unregister_malformed,
    registered_message_place,
    register_until_full,
    more_calls_than_threads,
    random_messages,
    race_message,
    race_page_list,
    race_two_callers,
];
tests![SESSIONS:
    session_open_use_close,
    guessed_sessions,
    memory_for_a_ta,
    interrupted_call,
    interrupted_call_on_the_second_core,
    core_off_during_a_call,
    forged_tickets,
    answers_to_requests,
    waiter_without_wake_up,
    close_during_a_call,
    all_threads_suspended,
    race_for_a_ticket,
    race_two_clients,
    calls_beside_a_ta,
];
// By FF-A every message has room for a request.
tests![NO_ROOM: ta_without_room_for_a_request];
tests![SESSIONS_OF_VERUSTY:
    bad_parameters_for_a_ta,
    used_tickets,
    memory_in_use,
    message_changes_during_a_call,
    more_sessions_than_room,
    crash_with_others_waiting,
    random_commands,
    race_parameters,
    text_of_a_ta,
    system_instructions,
    system_instructions_on_the_second_core,
];
tests![REPORT: register_report];
tests![FFA_CALLS:
    ffa_version,
    psci_version,
    smccc_version,
    ffa_ids,
    ffa_buffers,
    ffa_partitions,
    ffa_partition_list,
    ffa_unknown_functions,
    ffa_messages,
    ffa_message_place,
    open_session_unknown_ta,
    open_session_malformed,
    commands_without_session,
    unknown_commands,
    ffa_share_use_reclaim,
    ffa_bad_registers,
    ffa_bad_descriptors,
    ffa_bad_ranges,
    ffa_fragments,
    ffa_handles,
    ffa_reclaim_during_a_call,
    ffa_two_handles_for_one_page,
    ffa_full_table,
    ffa_share_race,
];
tests![FFA_CALLS_OF_VERUSTY:
    ffa_features,
    ffa_version_is_a_new_start,
    ffa_every_bit_of_a_descriptor,
    ffa_every_length,
    ffa_random_calls,
];
tests![FFA_MEMORY_OF_VERUSTY: ffa_large_calls_wait];

pub const UNKNOWN: u32 = 0xffff_ffff;
pub const OK: u32 = 0;
pub const ETHREAD_LIMIT: u32 = 1;
pub const ERESUME: u32 = 3;
/// An interrupt of the normal world has stopped the call.
pub const RPC_INTERRUPT: u32 = 0xffff_0004;
/// The second message says what the call wants from the normal world.
pub const RPC_COMMAND: u32 = 0xffff_0005;
pub const EBADADDR: u32 = 4;
pub const EBADCMD: u32 = 5;
const ENOTAVAIL: u32 = 7;

const FAST: u64 = 1 << 31;
const SMC64: u64 = 1 << 30;
/// Owners 50 to 63 belong to the trusted OS; TF-A passes them all on.
const TOS_OWNERS: core::ops::RangeInclusive<u64> = 50..=63;
const OWNER_TOS: u64 = 50;
const OWNER_DISPATCHER: u64 = 62;
const OWNER_API: u64 = 63;

const fn fast(owner: u64, func: u64) -> u64 {
    FAST | owner << 24 | func
}
const fn yielding(owner: u64, func: u64) -> u64 {
    owner << 24 | func
}

const PSCI_VERSION: u64 = smccc::psci::PSCI_VERSION as u64;
const SMCCC_VERSION: u64 = smccc::arch::SMCCC_VERSION as u64;

const CALLS_COUNT: u64 = fast(OWNER_API, 0xff00);
pub const CALLS_UID: u64 = fast(OWNER_API, 0xff01);
const CALLS_REVISION: u64 = fast(OWNER_API, 0xff03);
const GET_OS_UUID: u64 = fast(OWNER_TOS, 0);
const GET_OS_REVISION: u64 = fast(OWNER_TOS, 1);
const GET_SHM_CONFIG: u64 = fast(OWNER_TOS, 7);
const L2CC_MUTEX: u64 = fast(OWNER_TOS, 8);
const EXCHANGE_CAPABILITIES: u64 = fast(OWNER_TOS, 9);
const DISABLE_SHM_CACHE: u64 = fast(OWNER_TOS, 10);
const ENABLE_SHM_CACHE: u64 = fast(OWNER_TOS, 11);
const BOOT_SECONDARY: u64 = fast(OWNER_TOS, 12);
const VM_CREATED: u64 = fast(OWNER_TOS, 13);
const VM_DESTROYED: u64 = fast(OWNER_TOS, 14);
pub const GET_THREAD_COUNT: u64 = fast(OWNER_TOS, 15);
const ENABLE_ASYNC_NOTIF: u64 = fast(OWNER_TOS, 16);
const GET_ASYNC_NOTIF_VALUE: u64 = fast(OWNER_TOS, 17);
const GET_PROTMEM_CONFIG: u64 = fast(OWNER_TOS, 20);

pub const RETURN_FROM_RPC: u64 = yielding(OWNER_TOS, 3);
pub const CALL_WITH_ARG: u64 = yielding(OWNER_TOS, 4);
pub const CALL_WITH_RPC_ARG: u64 = yielding(OWNER_TOS, 18);
pub const CALL_WITH_REGD_ARG: u64 = yielding(OWNER_TOS, 19);

/// Left out of the random calls, for both kinds of BL32 so that the sequence is the same.
const NOT_RANDOM: [(u64, &str); 10] = [
    (
        CALL_WITH_ARG,
        "a random pointer could hit our own memory, which it then writes",
    ),
    (CALL_WITH_RPC_ARG, "as above"),
    (CALL_WITH_REGD_ARG, "as above, through a registered range"),
    (DISABLE_SHM_CACHE, "changes state"),
    (ENABLE_SHM_CACHE, "changes state"),
    (BOOT_SECONDARY, "may start a core at a random address"),
    (VM_CREATED, "changes state"),
    (VM_DESTROYED, "changes state"),
    (ENABLE_ASYNC_NOTIF, "changes state, may lead to interrupts"),
    (GET_ASYNC_NOTIF_VALUE, "takes a pending value away"),
];

/// The answer to a function that nobody defines.
fn unknown_answer(fid: u64) -> u32 {
    if VERUSTY || fid & FAST != 0 {
        UNKNOWN
    } else {
        EBADCMD
    }
}

/// How many of w0 to w3 mean something when Verusty answers. The others have to be zero.
pub fn meaningful_results(fid: u64) -> usize {
    match seen_by_bl32(fid) {
        CALLS_UID | GET_OS_UUID | EXCHANGE_CAPABILITIES => 4,
        CALLS_REVISION | GET_OS_REVISION | GET_THREAD_COUNT => 2,
        _ => 1,
    }
}

/// The exact answer of Verusty to a fast call, see docs/ADAPTER.md.
fn exact_fast(fid: u64, a1: u64) -> [u32; 4] {
    // NULL as a parameter only makes sense with a TA.
    const CAPABILITIES: u32 = if STAGE1 { 0x44 } else { 0x54 };
    match seen_by_bl32(fid) {
        CALLS_COUNT => [13, 0, 0, 0],
        CALLS_UID => [0x384f_b3e0, 0xe7f8_11e3, 0xaf63_0002, 0xa5d5_c51b],
        CALLS_REVISION => [2, 0, 0, 0],
        GET_OS_UUID => [0xb9bd_f9ab, 0xc1a5_40a6, 0x9849_dac5, 0x018e_70ca],
        GET_OS_REVISION => [0, 1, 0, 0],
        EXCHANGE_CAPABILITIES if a1 as u32 <= 1 => [OK, CAPABILITIES, 0, 4],
        EXCHANGE_CAPABILITIES => [ENOTAVAIL, CAPABILITIES, 0, 0],
        DISABLE_SHM_CACHE => [ENOTAVAIL, 0, 0, 0],
        ENABLE_SHM_CACHE => [OK, 0, 0, 0],
        GET_THREAD_COUNT => [OK, 8, 0, 0],
        _ => [UNKNOWN, 0, 0, 0],
    }
}

/// Checks w0, and with OP-TEE also w1.. ; Verusty has an exact answer to each fast call.
fn expect(fid: u64, args: &[u64], optee: &[u32]) -> TestResult {
    let a = call(fid, args);
    let exact = exact_fast(fid, args.first().copied().unwrap_or(0));
    let known = VERUSTY && fid & FAST != 0 && smc::reaches_bl32(fid);
    let want = if known { &exact } else { optee };
    for (n, &want) in want.iter().enumerate() {
        check!(
            a.w(n) == want,
            "SMC {fid:#x}: w{n}={:#x}, expected {want:#x}",
            a.w(n)
        );
    }
    Ok(())
}

fn expect_unknown(fid: u64) -> TestResult {
    expect(fid, &[], &[unknown_answer(fid)])
}

fn psci_version() -> TestResult {
    let v = call(PSCI_VERSION, &[]).w(0);
    // Bit 31 would be an error code.
    check!(v >> 31 == 0 && v >> 16 >= 1, "PSCI version {v:#x}");
    Ok(())
}

/// The rules checked in smc.rs need version 1.1.
fn smccc_version() -> TestResult {
    let v = call(SMCCC_VERSION, &[]).w(0);
    check!(v >> 31 == 0 && v >= 0x1_0001, "SMCCC version {v:#x}");
    Ok(())
}

fn api_uid() -> TestResult {
    expect(
        CALLS_UID,
        &[],
        &[0x384f_b3e0, 0xe7f8_11e3, 0xaf63_0002, 0xa5d5_c51b],
    )
}

fn api_revision() -> TestResult {
    expect(CALLS_REVISION, &[], &[2, 0])
}

fn api_call_count() -> TestResult {
    if VERUSTY {
        return expect(CALLS_COUNT, &[], &[]);
    }
    let n = call(CALLS_COUNT, &[]).w(0);
    check!(n > 0 && n < 0x1_0000, "{n:#x} calls");
    Ok(())
}

fn os_uuid() -> TestResult {
    expect(
        GET_OS_UUID,
        &[],
        &[0x4861_78e0, 0xe7f8_11e3, 0xbc5e_0002, 0xa5d5_c51b],
    )
}

/// The number belongs to the image under test, so only its form is checked.
fn os_revision() -> TestResult {
    if VERUSTY {
        return expect(GET_OS_REVISION, &[], &[]);
    }
    let a = call(GET_OS_REVISION, &[]);
    println!(
        "nwtest: note OP-TEE {}.{} build {:08x}",
        a.w(0),
        a.w(1),
        a.w(2)
    );
    check!((3..100).contains(&a.w(0)) && a.w(1) < 1000, "not a version");
    Ok(())
}

fn exchange_capabilities() -> TestResult {
    const DYNAMIC_SHM: u32 = 1 << 2;
    const MEMREF_NULL: u32 = 1 << 4;
    const RPC_ARG: u32 = 1 << 6;
    const ALL_KNOWN: u32 = (1 << 10) - 1;
    // Bit 0, "one processor", is the only capability that the normal world can have.
    for nsec in [0, 1] {
        if VERUSTY {
            expect(EXCHANGE_CAPABILITIES, &[nsec], &[])?;
            // Only the low half counts.
            expect(EXCHANGE_CAPABILITIES, &[nsec | 0xdead_beef << 32], &[])?;
            continue;
        }
        let a = call(EXCHANGE_CAPABILITIES, &[nsec]);
        check!(a.w(0) == OK, "w0={:#x}", a.w(0));
        let caps = a.w(1);
        let needed = DYNAMIC_SHM | MEMREF_NULL | RPC_ARG;
        check!(
            caps & needed == needed && caps & !ALL_KNOWN == 0,
            "capabilities {caps:#x}"
        );
        check!((1..256).contains(&a.w(3)), "RPC parameters {:#x}", a.w(3));
    }
    Ok(())
}

fn exchange_capabilities_refuses_unknown() -> TestResult {
    for nsec in [2, 1 << 31, 0xffff_ffff] {
        expect(EXCHANGE_CAPABILITIES, &[nsec], &[ENOTAVAIL])?;
    }
    Ok(())
}

fn thread_count() -> TestResult {
    if VERUSTY {
        return expect(GET_THREAD_COUNT, &[], &[]);
    }
    let a = call(GET_THREAD_COUNT, &[]);
    check!(
        a.w(0) == OK && (1..1024).contains(&a.w(1)),
        "w0={:#x} w1={:#x}",
        a.w(0),
        a.w(1)
    );
    Ok(())
}

/// The functions with state, in an order that a driver could use.
fn shm_cache_and_notifications() -> TestResult {
    expect(ENABLE_SHM_CACHE, &[], &[OK])?;
    // Nothing was cached yet, and a second time it is empty as well.
    expect(DISABLE_SHM_CACHE, &[], &[ENOTAVAIL])?;
    expect(DISABLE_SHM_CACHE, &[], &[ENOTAVAIL])?;
    if VERUSTY {
        // OP-TEE's answers here depend on how it was built.
        for fid in [
            GET_SHM_CONFIG,
            L2CC_MUTEX,
            BOOT_SECONDARY,
            VM_CREATED,
            VM_DESTROYED,
            ENABLE_ASYNC_NOTIF,
            GET_ASYNC_NOTIF_VALUE,
            GET_PROTMEM_CONFIG,
        ] {
            expect_unknown(fid)?;
        }
    }
    Ok(())
}

const ODD_FUNCTIONS: [u64; 6] = [0x2a, 0xff, 0x100, 0x7fff, 0xfeff, 0xffff];

fn unknown_fast() -> TestResult {
    for owner in TOS_OWNERS {
        for func in ODD_FUNCTIONS {
            expect_unknown(fast(owner, func))?;
            expect_unknown(fast(owner, func) | SMC64)?;
        }
    }
    // Known numbers in the wrong convention, which must not be mistaken for the real ones.
    for fid in [
        GET_OS_UUID,
        EXCHANGE_CAPABILITIES,
        GET_THREAD_COUNT,
        CALLS_UID,
    ] {
        expect_unknown(fid | SMC64)?;
    }
    Ok(())
}

fn unknown_yielding() -> TestResult {
    for owner in TOS_OWNERS {
        for func in ODD_FUNCTIONS {
            expect_unknown(yielding(owner, func))?;
            expect_unknown(yielding(owner, func) | SMC64)?;
        }
    }
    for fid in [RETURN_FROM_RPC, CALL_WITH_ARG] {
        expect_unknown(fid | SMC64)?;
    }
    Ok(())
}

/// Bits 17 to 23 must be zero in a fast call. TF-A refuses the others itself, but does not look
/// at these bits of a yielding call.
fn unknown_reserved_bits() -> TestResult {
    for bit in 17..=23 {
        expect_unknown(EXCHANGE_CAPABILITIES | 1 << bit)?;
        expect_unknown(CALL_WITH_ARG | 1 << bit)?;
    }
    Ok(())
}

/// Owners 48 and 49, for trusted applications: nobody answers there, not even OP-TEE.
fn unknown_trusted_app_range() -> TestResult {
    for owner in [48, 49] {
        for fid in [fast(owner, 0), yielding(owner, 0)] {
            for fid in [fid, fid | SMC64] {
                let w0 = call(fid, &[]).w(0);
                check!(w0 == UNKNOWN, "SMC {fid:#x}: w0={w0:#x}");
            }
        }
    }
    Ok(())
}

/// The numbers with which BL32 itself reports to TF-A, sent by us.
fn forged_secure_returns() -> TestResult {
    for func in 0..=8 {
        for x1 in [0, 0x6000_0000] {
            let fid = fast(OWNER_DISPATCHER, func);
            expect(fid, &[x1, x1, x1, x1], &[UNKNOWN])?;
        }
    }
    Ok(())
}

fn resume_never_suspended() -> TestResult {
    let threads = [
        0,
        1,
        2,
        3,
        0x7f,
        0xffff,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_fffe,
        0xffff_ffff,
        // Thread 0 for whoever forgets that only the low half counts, and the other way round.
        1 << 32,
        0xffff_ffff_0000_0001,
        u64::MAX,
    ];
    for thread in threads {
        // a3 is the thread, a1, a2, a4 and a5 the results of an RPC that never was.
        expect(
            RETURN_FROM_RPC,
            &[u64::MAX, 0, thread, u64::MAX, 0],
            &[ERESUME],
        )?;
        expect(RETURN_FROM_RPC, &[thread; 7], &[ERESUME])?;
    }
    Ok(())
}

/// One page of normal memory for a message.
#[repr(C, align(4096))]
struct Page(UnsafeCell<[u32; 1024]>);
// SAFETY: one core; the secure world may use it only during an SMC.
unsafe impl Sync for Page {}
static PAGE: Page = Page(UnsafeCell::new([0; 1024]));

/// Word offsets in struct optee_msg_arg.
const MSG_CMD: usize = 0;
const MSG_NUM_PARAMS: usize = 7;

fn page_address() -> u64 {
    PAGE.0.get() as u64
}

fn fill_page(cmd: u32, num_params: u32) {
    let page = PAGE.0.get() as *mut u32;
    // SAFETY: inside the page. Volatile, since the secure world reads it.
    unsafe {
        for n in 0..1024 {
            page.add(n).write_volatile(0);
        }
        page.add(MSG_CMD).write_volatile(cmd);
        page.add(MSG_NUM_PARAMS).write_volatile(num_params);
    }
}

/// Calls with a message at `address`. Junk in the upper halves must not matter.
fn expect_message(fid: u64, address: u64, optee: u32) -> TestResult {
    let junk = 0xdead_beef_0000_0000;
    expect(
        fid,
        &[junk | address >> 32, junk | (address & 0xffff_ffff), 0],
        &[optee],
    )
}

fn hostile_message_pointer() -> TestResult {
    fill_page(0xffff, 0);
    let addresses = [
        0,
        0x0400_0000,        // second flash
        0x0900_0000,        // our serial port, a device
        0x0e00_1000,        // secure SRAM, with TF-A
        0x0e10_0000,        // secure memory, with BL32
        0x0eff_f000,        // its last page
        0x8210_0000,        // just after the end of normal memory (-m 1057)
        page_address() + 1, // misaligned
        page_address() + 8, // aligned, but not a page
        page_address() | 1 << 40,
        0xffff_ffff_ffff_f000,
        u64::MAX,
    ];
    for address in addresses {
        for fid in [CALL_WITH_ARG, CALL_WITH_RPC_ARG] {
            expect_message(fid, address, EBADADDR)?;
        }
        // Here the number is the handle of a registration, and there is none.
        expect_message(CALL_WITH_REGD_ARG, address, EBADADDR)?;
    }
    Ok(())
}

fn hostile_message_contents() -> TestResult {
    // More parameters than fit into the page: 32 bytes each, after 32 bytes.
    for num_params in [128, 0xffff, 0x0800_0000, 0xffff_ffff] {
        fill_page(0xffff, num_params);
        expect_message(CALL_WITH_ARG, page_address(), EBADADDR)?;
        expect_message(CALL_WITH_RPC_ARG, page_address(), EBADADDR)?;
    }
    for cmd in [0xffff, 0x8000_0000, 0xffff_ffff] {
        fill_page(cmd, 0);
        expect_message(CALL_WITH_ARG, page_address(), EBADCMD)?;
        expect_message(CALL_WITH_RPC_ARG, page_address(), EBADCMD)?;
    }
    // Refused, so nothing may have been written.
    // SAFETY: as in fill_page.
    let intact = (0..1024).all(|n| {
        let want = if n == MSG_CMD { 0xffff_ffff } else { 0 };
        unsafe { (PAGE.0.get() as *const u32).add(n).read_volatile() == want }
    });
    check!(intact, "the refused message was changed");
    Ok(())
}

/// Every argument register at once with values that are easy to get wrong.
fn hostile_registers() -> TestResult {
    let values = [
        0,
        1,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        1 << 32,
        0x0e10_0000,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        0xffff_0000_0000_0000,
        u64::MAX,
    ];
    for v in values {
        for fid in [fast(OWNER_TOS, 0x2a), yielding(OWNER_TOS, 0x2a)] {
            expect(fid, &[v; 17], &[unknown_answer(fid)])?;
        }
        // Only the low half of x0 is the function.
        let fid = fast(OWNER_TOS, 0x2a) | 0xdead_beef_0000_0000;
        expect(fid, &[v; 17], &[UNKNOWN])?;
        // A call without arguments has to ignore them.
        expect(CALLS_UID, &[v; 17], &[0x384f_b3e0])?;
    }
    Ok(())
}

pub struct Random(pub u64);

impl Random {
    /// xorshift64*
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    /// The upper bits are the better ones.
    pub fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 32) % n
    }

    fn function(&mut self) -> u64 {
        let owner = match self.below(4) {
            0 => OWNER_TOS,
            1 => OWNER_API,
            2 => OWNER_DISPATCHER,
            _ => TOS_OWNERS.start() + self.below(14),
        };
        // Defined functions have small numbers or start at 0xff00.
        let func = match self.below(4) {
            0 | 1 => self.below(32),
            2 => 0xff00 + self.below(8),
            _ => self.below(0x1_0000),
        };
        let mut fid = owner << 24 | func | self.below(2) << 31;
        if self.below(4) == 0 {
            fid |= SMC64;
        }
        if self.below(8) == 0 {
            fid |= self.below(256) << 16;
        }
        if self.below(8) == 0 {
            fid |= self.next() << 32;
        }
        fid
    }

    fn argument(&mut self) -> u64 {
        match self.below(6) {
            0 => self.below(16),
            1 => self.next(),
            2 => self.next() >> 32,
            3 => u64::MAX - self.below(16),
            4 => 0x0e00_0000 + self.below(0x0100_0000),
            _ => 1 << self.below(64),
        }
    }
}

/// The function as BL32 sees it: TF-A takes only the low half, and clears bit 16, a hint for SVE.
fn seen_by_bl32(fid: u64) -> u64 {
    fid & 0xfffe_ffff
}

/// The answer, if it is known without looking into the configuration of OP-TEE.
fn predict(fid: u64) -> Option<u32> {
    let seen = seen_by_bl32(fid);
    match seen {
        RETURN_FROM_RPC => Some(ERESUME),
        CALLS_COUNT
        | CALLS_UID
        | CALLS_REVISION
        | GET_OS_UUID
        | GET_OS_REVISION
        | GET_SHM_CONFIG
        | L2CC_MUTEX
        | EXCHANGE_CAPABILITIES
        | GET_THREAD_COUNT
        | GET_PROTMEM_CONFIG => None,
        _ => Some(unknown_answer(seen)),
    }
}

fn random_calls() -> TestResult {
    for (fid, why) in NOT_RANDOM {
        println!("nwtest: note not among the random calls: {fid:#010x}, {why}");
    }
    let mut random = Random(SEED);
    let mut done = 0;
    let mut wrong = 0;
    while done < RANDOM_CALLS {
        let fid = random.function();
        let mut args = [0; 17];
        args.fill_with(|| random.argument());
        if NOT_RANDOM.iter().any(|&(f, _)| f == seen_by_bl32(fid)) {
            continue;
        }
        let a = call(fid, &args);
        let w0 = a.w(0);
        done += 1;
        let exact = exact_fast(fid, args[0]);
        let bad = if VERUSTY && fid & FAST != 0 && smc::reaches_bl32(fid) {
            (0..4).any(|n| a.w(n) != exact[n])
        } else {
            predict(fid).is_some_and(|want| w0 != want)
        };
        if bad {
            wrong += 1;
            if wrong <= 5 {
                println!("nwtest: note random call {done}: SMC {fid:#x}: w0={w0:#x}");
            }
        }
    }
    check!(
        wrong == 0,
        "{wrong} of {done} random calls had a wrong answer"
    );
    Ok(())
}

fn alive_after_random_calls() -> TestResult {
    psci_version()?;
    api_uid()?;
    // A yielding call too, since it needs a free thread.
    fill_page(0xffff, 0);
    expect_message(CALL_WITH_ARG, page_address(), EBADCMD)
}

/// Shows which of x1 to x17 came back different, and with what. For OP-TEE only a person can tell
/// whether such a value is a result or was left over, so this fails only on what smc.rs forbids.
fn register_report() -> TestResult {
    let calls = [
        ("psci_version", PSCI_VERSION),
        ("trusted_app_range", fast(48, 0)),
        ("unknown_fast", fast(OWNER_TOS, 0x2a)),
        ("unknown_fast_64", fast(OWNER_TOS, 0x2a) | SMC64),
        ("unknown_yielding", yielding(OWNER_TOS, 0x2a)),
        ("unknown_yielding_64", yielding(OWNER_TOS, 0x2a) | SMC64),
        ("return_from_rpc", RETURN_FROM_RPC),
        ("calls_uid", CALLS_UID),
        ("os_revision", GET_OS_REVISION),
        ("exchange_capabilities", EXCHANGE_CAPABILITIES),
        ("thread_count", GET_THREAD_COUNT),
    ];
    for (name, fid) in calls {
        let a = call(fid, &[]);
        print!(
            "nwtest: regs {name} fid={fid:#010x} x0={:#x} changed:",
            a.after.x[0]
        );
        print_changed(a.changed(), Some(&a.after.x));
    }
    print!("nwtest: regs all calls, changed at least once:");
    print_changed(smc::changed_ever(), None);
    Ok(())
}

fn print_changed(mask: u32, values: Option<&[u64; 31]>) {
    if mask & 0x3_fffe == 0 {
        print!(" none");
    }
    for n in (1..=17).filter(|n| mask & 1 << n != 0) {
        match values {
            Some(x) => print!(" x{n}={:#x}", x[n]),
            None => print!(" x{n}"),
        }
    }
    println!("");
}
