//! The way to BL32 by FF-A. With the feature `ffa` the tests with a TA use it as well: they say what they always say,
//! and here it becomes a direct request, or memory that is shared.
//!
//! The numbers are our own, though the crate `arm-ffa` has them. Most calls here are wrong on purpose, and that crate
//! makes only right ones. Nor do we take them from `crates/manager`, since a wrong one there has to be noticed.
use crate::console::println;
use crate::framework::{check, TestResult};
use crate::message::*;
use crate::second_core::OWN_MESSAGE;
use crate::smc::{self, Answer};
use crate::tests::*;
use core::sync::atomic::{compiler_fence, fence, Ordering::SeqCst};

/// x0 to x7 of a call, and of its answer.
pub type Words = [u64; 8];

pub const F_ERROR: u64 = 0x8400_0060;
pub const F_SUCCESS: u64 = 0x8400_0061;
pub const F_VERSION: u64 = 0x8400_0063;
pub const F_FEATURES: u64 = 0x8400_0064;
pub const F_RX_RELEASE: u64 = 0x8400_0065;
pub const F_RXTX_MAP: u64 = 0xc400_0066;
pub const F_RXTX_UNMAP: u64 = 0x8400_0067;
pub const F_PARTITION_INFO_GET: u64 = 0x8400_0068;
pub const F_ID_GET: u64 = 0x8400_0069;
pub const F_DIRECT_REQ: u64 = 0x8400_006f;
pub const F_DIRECT_RESP: u64 = 0x8400_0070;
pub const F_MEM_SHARE: u64 = 0xc400_0073;
pub const F_MEM_RECLAIM: u64 = 0x8400_0077;
pub const F_FRAG_RX: u64 = 0x8400_007a;
pub const F_FRAG_TX: u64 = 0x8400_007b;
pub const F_SPM_ID_GET: u64 = 0x8400_0085;
pub const F_DIRECT_REQ2: u64 = 0xc400_008d;

pub const NOT_SUPPORTED: i32 = -1;
pub const INVALID: i32 = -2;
pub const NO_MEMORY: i32 = -3;
pub const F_BUSY: i32 = -4;
pub const DENIED: i32 = -6;

/// From Linux to the endpoint, and the other way round.
pub const TO_TEE: u64 = 0x0000_8001;
pub const FROM_TEE: u64 = 0x8001_0000;
// What OP-TEE's messages ask for, in w3.
pub const GET_VERSION: u64 = 0;
pub const UNREGISTER: u64 = 3;
pub const CALL: u64 = 0x8000_0000;
pub const RESUME: u64 = 0x8000_0001;

/// Our two buffers, and what we know of our shares: a count, then for each the name that the tests use, the handle, and
/// where the memory begins in its first page.
pub const TX: u64 = 0x5070_0000;
pub const RX: u64 = TX + PAGE;
const NAMES: u64 = 0x5071_0000;
const MOST_NAMES: u64 = 500;
/// The handle for the messages of the second core, which must not look into the list while the first one changes it.
const OWN_HANDLE: u64 = SHARED + 0x870;

pub const fn failed(code: i32) -> Words {
    [F_ERROR, 0, code as u32 as u64, 0, 0, 0, 0, 0]
}
pub const fn done() -> Words {
    [F_SUCCESS, 0, 0, 0, 0, 0, 0, 0]
}
pub const fn shared(handle: u64) -> Words {
    let mut w = done();
    (w[2], w[3]) = (handle & 0xffff_ffff, handle >> 32);
    w
}
pub const fn more(handle: u64, sent: u64) -> Words {
    let (low, high) = (handle & 0xffff_ffff, handle >> 32);
    [F_FRAG_RX, low, high, sent, 0, 0, 0, 0]
}
pub const fn reply(w: [u64; 5]) -> Words {
    [F_DIRECT_RESP, FROM_TEE, 0, w[0], w[1], w[2], w[3], w[4]]
}
pub const fn request(w: [u64; 5]) -> Words {
    [F_DIRECT_REQ, TO_TEE, 0, w[0], w[1], w[2], w[3], w[4]]
}
/// A call with a handle in x1 and x2.
pub const fn with_handle(function: u64, handle: u64, w3: u64) -> Words {
    let (low, high) = (handle & 0xffff_ffff, handle >> 32);
    [function, low, high, w3, 0, 0, 0, 0]
}

/// One call. All registers are checked as in `smc::call`.
pub fn ffa(x: Words) -> Words {
    full(&x).1
}

fn full(x: &Words) -> (Answer, Words) {
    // The compiler must not move our writes behind the SMC, which it cannot see through.
    compiler_fence(SeqCst);
    let a = smc::call_ffa(x);
    compiler_fence(SeqCst);
    // An error of TF-A itself, or of OP-TEE, can have the sign in the upper half.
    let w = core::array::from_fn(|n| a.after.x[n] & 0xffff_ffff);
    (a, w)
}

/// The same from the second core, without the checks.
pub fn plain(x: Words) -> Words {
    let mut args = [0; 17];
    args[..7].copy_from_slice(&x[1..]);
    fence(SeqCst);
    let result = smccc::smc64(x[0] as u32, args);
    fence(SeqCst);
    core::array::from_fn(|n| result[n] & 0xffff_ffff)
}

// ---- Messages

/// OP-TEE's own answer to an unknown command by FF-A. Verusty has one for all messages that it refuses.
const NOT_IMPLEMENTED: u32 = 0xffff_0009;
pub const UNKNOWN_COMMAND: Got = Refused(if VERUSTY && FFA { EBADADDR } else { EBADCMD });

/// What the answer to a call or a resume would be by SMC, in w0 to w3. None: no such answer exists.
fn as_by_smc(w: &Words, resumed: bool) -> Option<[u32; 4]> {
    let ticket = w[7] as u32;
    let refused = if resumed { ERESUME } else { EBADADDR };
    let (code, ticket) = match [w[3] as u32, w[4] as u32] {
        [0, 0] => (OK, 0),
        [0, 1] => (RPC_COMMAND, ticket),
        [0, 2] => (RPC_INTERRUPT, ticket),
        [BUSY, 0] => (ETHREAD_LIMIT, 0),
        [BAD_PARAMETERS, 0] => (refused, 0),
        [NOT_IMPLEMENTED, 0] if !VERUSTY && !resumed => (EBADCMD, 0),
        _ => return None,
    };
    // All that has no meaning is 0. Of OP-TEE nobody asks that.
    let mut want = *w;
    (want[0], want[1], want[2]) = (F_DIRECT_RESP, FROM_TEE, 0);
    if VERUSTY {
        (want[5], want[6], want[7]) = (0, 0, ticket as u64);
    }
    (*w == want).then_some([code, 0, 0, ticket])
}

fn talk(x: Words, resumed: bool) -> Answer {
    let (mut a, w) = full(&x);
    let by_smc = as_by_smc(&w, resumed).unwrap_or_else(|| {
        smc::violation(x[0], format_args!("no answer to a message: {w:x?}"));
        [UNKNOWN, 0, 0, 0]
    });
    for (n, w) in by_smc.into_iter().enumerate() {
        a.after.x[n] = w as u64;
    }
    a
}

/// Only what is ours looks at the low half alone. OP-TEE compares some registers as a whole.
const JUNK: u64 = if VERUSTY { 0xdead_beef << 32 } else { 0 };

fn call_words(handle: u64, offset: u64) -> Words {
    let (low, high) = (handle & 0xffff_ffff, handle >> 32);
    request([CALL, JUNK | low, JUNK | high, JUNK | offset, JUNK | 0x7777])
}

/// Starts the call whose message lies at this offset of the shared memory. The answer is as by SMC.
pub fn begin(handle: u64, offset: u64) -> Answer {
    talk(call_words(handle, offset), false)
}

/// The same for a message in memory that we share when it is needed, a page at a time as Linux's driver does.
pub fn begin_at(at: u64) -> Answer {
    let page = at & !(PAGE - 1);
    share_for_messages(page);
    begin(handle(page), at - page)
}

/// Shares this page, if it is not yet. A test in which no other share may come in between has to do it first.
pub fn share_for_messages(page: u64) {
    if named(page).is_none() {
        if let Err(w) = share_list(page, 0, 1, |_| page) {
            smc::violation(F_MEM_SHARE, format_args!("no memory for messages: {w:x?}"));
        }
    }
}

/// The same for a message at this offset of memory that a test has shared under a name.
pub fn begin_in(name: u64, offset: u64) -> Answer {
    let start = named(name).map_or(0, |at| read(at + 16));
    begin(handle(name), start + offset)
}

/// Brings a ticket back. `junk` goes into the registers that mean nothing.
pub fn resume(ticket: u64, junk: [u64; 3]) -> Answer {
    talk(request([RESUME, junk[0], junk[1], junk[2], ticket]), true)
}

/// For the second core: the message at OWN_MESSAGE.
pub fn plain_begin() -> [u32; 4] {
    let w = plain(call_words(read(OWN_HANDLE), 0));
    as_by_smc(&w, false).unwrap_or([UNKNOWN; 4])
}

pub fn plain_resume(ticket: u64) -> [u32; 4] {
    as_by_smc(&plain(request([RESUME, 0, 0, 0, ticket])), true).unwrap_or([UNKNOWN; 4])
}

/// Each time before the second core starts.
pub fn share_own_message(page: u64) {
    share_for_messages(page);
    write(OWN_HANDLE, handle(page));
}

/// The version, and what the endpoint can do. A call with a message would need a thread.
pub fn fast_calls() -> TestResult {
    let w = ffa(request([GET_VERSION, 0, 0, 0, 0]));
    check!(w == reply([1, 0, 0, 0, 0]), "the version: {w:x?}");
    let w = ffa([F_ID_GET, 0, 0, 0, 0, 0, 0, 0]);
    check!(w == done(), "our own number: {w:x?}");
    Ok(())
}

/// What the second core calls all the time. The number of wrong answers.
pub fn calls_of_second_core(round: u64) -> u64 {
    let mut wrong = (plain(request([GET_VERSION, 0, 0, 0, 0])) != reply([1, 0, 0, 0, 0])) as u64;
    let m = if round.is_multiple_of(2) {
        Message::new(0xffff, &[])
    } else {
        // Refused before OP-TEE looks for a session, for which it could have to wait.
        Message::new(CMD_OPEN, &[])
    };
    m.put_only(OWN_MESSAGE);
    let got = match plain_begin()[0] {
        OK => Done(read32(OWN_MESSAGE + 20)),
        code => Refused(code),
    };
    let want = if round.is_multiple_of(2) {
        UNKNOWN_COMMAND
    } else {
        Done(BAD_PARAMETERS)
    };
    wrong += (got != want) as u64;
    wrong
}

// ---- Shares

/// Word n of a descriptor for so many pages in so many ranges, as Linux writes it at version 1.1.
pub const fn head(pages: u32, ranges: u32) -> [u64; 10] {
    let count = pages as u64 | (ranges as u64) << 32;
    let receiver = 0x40_0002_8001;
    [
        0x2f_0000,
        0,
        0,
        0x1_0000_0010,
        0x30,
        0,
        receiver,
        0,
        count,
        0,
    ]
}
pub const HEAD_BYTES: u64 = 80;

/// Writes these words into our buffer.
pub fn put(at: u64, words: &[u64]) {
    for (n, &word) in words.iter().enumerate() {
        write(TX + at + 8 * n as u64, word);
    }
}

/// The bytes of a list, and those of its first fragment.
pub fn lengths(ranges: u64) -> (u64, u64) {
    let total = HEAD_BYTES + 16 * ranges;
    (total, total.min(PAGE))
}

/// Shares so many pages in so many ranges, each an address and a number of pages, in as many fragments as it needs. The
/// last answer if that fails.
pub fn share_ranges(
    pages: u64,
    ranges: u64,
    mut next: impl FnMut() -> (u64, u64),
) -> Result<u64, Words> {
    let (total, mut here) = lengths(ranges);
    put(0, &head(pages as u32, ranges as u32));
    let (mut at, mut sent, mut handle) = (HEAD_BYTES, 0, 0);
    loop {
        while at < here {
            let (address, count) = next();
            put(at, &[address, count]);
            at += 16;
        }
        let first = sent == 0;
        let w = if first {
            ffa([F_MEM_SHARE, total, here, 0, 0, 0, 0, 0])
        } else {
            ffa(with_handle(F_FRAG_TX, handle, here))
        };
        sent += here;
        let given = match w[0] {
            F_SUCCESS => w[2] | w[3] << 32,
            F_FRAG_RX => w[1] | w[2] << 32,
            _ => return Err(w),
        };
        let want = if sent == total {
            shared(given)
        } else {
            more(given, sent)
        };
        if w != want || !first && given != handle {
            smc::violation(
                F_MEM_SHARE,
                format_args!("{sent} of {total} bytes: {w:x?}, expected {want:x?}"),
            );
            return Err(w);
        }
        if sent == total {
            return Ok(given);
        }
        handle = given;
        (at, here) = (0, (total - sent).min(PAGE));
    }
}

/// What Linux asks before it takes memory back.
pub fn end_use(handle: u64) -> Words {
    ffa(request([
        UNREGISTER,
        handle & 0xffff_ffff,
        handle >> 32,
        0,
        0,
    ]))
}

/// Gives the memory back. OP-TEE keeps what a call has used until it is told that this is over.
pub fn reclaim(handle: u64) -> Words {
    if !VERUSTY {
        end_use(handle);
    }
    ffa(with_handle(F_MEM_RECLAIM, handle, 0))
}

// ---- The names of the tests

fn entry(n: u64) -> u64 {
    NAMES + 8 + 24 * n
}

/// The place of a name in our list.
fn named(name: u64) -> Option<u64> {
    (0..read(NAMES)).map(entry).find(|&at| read(at) == name)
}

/// The handle that belongs to a name, or the name itself, which is a handle that nobody gave.
pub fn handle(name: u64) -> u64 {
    named(name).map_or(name, |at| read(at + 8))
}

/// Shares pages one by one, neighbours as one range, under a name for the tests.
pub fn share_list(
    name: u64,
    offset: u64,
    count: u64,
    page: impl Fn(u64) -> u64,
) -> Result<(), Words> {
    let ends = |n: u64| n + 1 == count || page(n + 1) != page(n) + PAGE;
    let ranges = (0..count).filter(|&n| ends(n)).count() as u64;
    let mut n = 0;
    let given = share_ranges(count, ranges, || {
        let first = n;
        while !ends(n) {
            n += 1;
        }
        n += 1;
        (page(first), n - first)
    })?;
    let at = entry(read(NAMES));
    assert!(read(NAMES) < MOST_NAMES, "too many names");
    write(at, name);
    write(at + 8, given);
    write(at + 16, offset);
    write(NAMES, read(NAMES) + 1);
    Ok(())
}

/// Registers memory of `size` bytes from this offset of its first page, as the tests do.
pub fn register(name: u64, offset: u64, size: u64, pages: impl Iterator<Item = u64>) -> TestResult {
    let count = (offset + size).div_ceil(PAGE);
    // The list is only for us, one word for each page.
    for (n, page) in (0..count).zip(pages) {
        write(LISTS + 8 * n, page);
    }
    let shared = share_list(name, offset, count, |n| read(LISTS + 8 * n));
    check!(shared.is_ok(), "share {count} pages: {shared:x?}");
    Ok(())
}

/// The handle of these pages, which stay shared.
pub fn handle_of_pages(first: u64, count: u64) -> u64 {
    if named(first).is_none() && share_list(first, 0, count, |n| first + PAGE * n).is_err() {
        println!("nwtest: note no memory for a request");
    }
    handle(first)
}

/// The name that belongs to a handle.
pub fn name(handle: u64) -> u64 {
    let mut all = (0..read(NAMES)).map(entry);
    all.find(|&at| read(at + 8) == handle).map_or(handle, read)
}

/// Takes the memory with this name back.
pub fn take_back(name: u64) -> Words {
    let Some(at) = named(name) else {
        return reclaim(name);
    };
    let w = reclaim(read(at + 8));
    if w == done() {
        let last = entry(read(NAMES) - 1);
        for word in [0, 8, 16] {
            write(at + word, read(last + word));
        }
        write(NAMES, read(NAMES) - 1);
    }
    w
}

/// A parameter as FF-A has it: the handle, and where the memory begins in its page in the upper bits of the offset.
pub fn param(p: [u64; 4]) -> [u64; 4] {
    match named(p[3]) {
        Some(at) if FFA && matches!(p[0] & 0xff, 5..=7) => [
            p[0],
            p[1] & 0xffff_ffff_ffff | read(at + 16) << 48,
            p[2],
            read(at + 8),
        ],
        _ => p,
    }
}

/// Before the first call. No names are given yet.
pub fn start() {
    write(NAMES, 0);
}
