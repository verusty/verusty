//! Hostile calls of FF-A. What Verusty has to answer is said in docs/FFA.md, and each answer is compared in all eight
//! registers. OP-TEE as manager differs in places, and the test names its answer.
//!
//! The first test finds a manager without buffers, and leaves it with ours. From then on each test does the same.
use crate::arch;
use crate::console::println;
use crate::ffa::{begin, NOT_SUPPORTED, *};
use crate::framework::{check, TestError, TestResult};
use crate::hostile::NOT_NORMAL;
use crate::message::*;
use crate::second_core::{self, after, ask, change, order, Target, REST};
use crate::smc::call;
use crate::tests::*;
use core::fmt::Display;

const V1_1: u64 = 0x1_0001;
/// Pages for the ranges that the tests share.
const FREE: u64 = DATA + 0x8_0000;

/// What OP-TEE answers.
#[derive(Clone, Copy)]
enum Other {
    /// The same.
    Same,
    /// This, which is as right.
    Is(Words),
    /// Some error.
    Fails,
    /// It depends on what it was built for, or it is more generous. If it gives us a handle, we give that back.
    Any,
}
use Other::{Any, Fails, Is, Same};

fn expect(name: &dyn Display, got: Words, verusty: Words, optee: Other) -> TestResult {
    if got == verusty {
        return Ok(());
    }
    let fine = !VERUSTY
        && match optee {
            Same => false,
            Is(other) => got == other,
            Fails => got[0] == F_ERROR,
            Any => true,
        };
    check!(fine, "{name}: {got:x?}, expected {verusty:x?}");
    println!("nwtest: note OP-TEE differs, {name}: {got:x?}, Verusty: {verusty:x?}");
    Ok(())
}

fn send(name: &dyn Display, x: Words, verusty: Words, optee: Other) -> TestResult {
    expect(name, ffa(x), verusty, optee)
}

const fn words(function: u64, x1: u64, x2: u64, x3: u64) -> Words {
    [function, x1, x2, x3, 0, 0, 0, 0]
}
const INVALID_WORDS: Words = failed(INVALID);
const MAP: Words = words(F_RXTX_MAP, TX, RX, 1);
const UNMAP: Words = words(F_RXTX_UNMAP, 0, 0, 0);
const RELEASE: Words = words(F_RX_RELEASE, 0, 0, 0);

fn map() -> TestResult {
    send(&"map the buffers", MAP, done(), Same)
}

fn version(asked: u64) -> Words {
    ffa(words(F_VERSION, asked, 0, 0))
}

/// Everything still works for a good driver: a share, a message in it, and back.
fn good() -> TestResult {
    good_calls()
}

/// Shares these pages, and gives the handle.
fn share(pages: &[u64]) -> Result<u64, TestError> {
    let ranges = pages.iter().map(|&page| (page, 1));
    let mut ranges = ranges;
    let given = share_ranges(pages.len() as u64, pages.len() as u64, || {
        ranges.next().unwrap_or((0, 0))
    });
    given.map_err(|w| {
        println!("nwtest: note share {} pages: {w:x?}", pages.len());
        TestError::Failed
    })
}

fn expect_reclaim(handle: u64) -> TestResult {
    expect(&"take back", reclaim(handle), done(), Same)
}

/// Whether a message at this offset is answered, as one that closes a session that is not there.
fn answers_in(handle: u64, offset: u64, address: u64) -> bool {
    Message::new(CMD_CLOSE, &[]).put(address);
    begin(handle, offset).w(0) == OK && Got::read(address) == Done(ITEM_NOT_FOUND)
}

fn is_refused(handle: u64, offset: u64) -> bool {
    begin(handle, offset).w(0) == EBADADDR
}

// ---- Set-up calls

/// The first calls of all. The normal world may ask as often as it likes, until TF-A sees another call. Then the version
/// counts for TF-A, which would keep more registers for a later one. So the last one here is as high as it can be.
pub fn ffa_version() -> TestResult {
    start();
    let ours = if VERUSTY { V1_1 } else { 0x1_0002 };
    for asked in [
        V1_1,
        0,
        1,
        0x1_0000,
        0x2_0000,
        0x1_ffff,
        0x7fff_0000,
        0x7fff_ffff,
    ] {
        let w = version(asked);
        check!(w[0] == ours, "version {asked:#x}: {w:x?}");
        check!(!VERUSTY || w[1..] == [0; 7], "version {asked:#x}: {w:x?}");
    }
    // TF-A says no to these itself.
    for asked in [1 << 31, 0xffff_ffff] {
        let w = version(asked);
        check!(w[0] == 0xffff_ffff, "version {asked:#x}: {w:x?}");
    }
    let mut x = [0x1111_1111; 8];
    (x[0], x[1]) = (F_DIRECT_REQ2, TO_TEE);
    send(
        &"a direct request of version 1.2",
        x,
        failed(NOT_SUPPORTED),
        Any,
    )?;
    // From here on as Linux does it.
    let w = version(V1_1);
    check!(w[0] == ours, "version 1.1: {w:x?}");
    fast_calls()
}

pub fn ffa_ids() -> TestResult {
    let mut spm = done();
    spm[2] = 0x8000;
    for junk in [0, u64::MAX] {
        let mut x = [junk; 8];
        x[0] = F_ID_GET;
        send(&"our number", x, done(), Same)?;
        x[0] = F_SPM_ID_GET;
        send(&"the number of the manager", x, spm, Same)?;
    }
    Ok(())
}

pub fn ffa_buffers() -> TestResult {
    let list = {
        let mut x = words(F_PARTITION_INFO_GET, 0, 0, 0);
        x[5] = 0;
        x
    };
    let denied = failed(DENIED);
    // Before there are any.
    send(&"unmap nothing", UNMAP, INVALID_WORDS, Same)?;
    send(&"release nothing", RELEASE, denied, Same)?;
    send(&"a list without a buffer", list, INVALID_WORDS, Fails)?;
    put(0, &head(1, 1));
    put(HEAD_BYTES, &[FREE, 1]);
    let x = words(F_MEM_SHARE, 96, 96, 0);
    send(&"share without a buffer", x, INVALID_WORDS, Is(denied))?;
    send(
        &"a fragment without a buffer",
        words(F_FRAG_TX, 0, 0, 16),
        INVALID_WORDS,
        Fails,
    )?;

    for (name, bad) in NOT_NORMAL {
        for (tx, rx) in [(bad, RX), (TX, bad), (bad, bad)] {
            let name = format_args!("map {tx:#x} and {rx:#x}, {name}");
            send(&name, words(F_RXTX_MAP, tx, rx, 1), INVALID_WORDS, Fails)?;
        }
    }
    // OP-TEE takes more than we do. A Linux with larger pages tries one page after such an answer.
    for (name, x) in [
        ("one page for both", words(F_RXTX_MAP, TX, TX, 1)),
        ("two pages each", words(F_RXTX_MAP, TX, TX + 2 * PAGE, 2)),
    ] {
        let w = ffa(x);
        expect(&name, w, INVALID_WORDS, Is(done()))?;
        if w == done() {
            send(&"unmap", UNMAP, done(), Same)?;
        }
    }
    for size in [0, 64, 0xffff, 0x8000_0001, 0xffff_ffff] {
        let name = format_args!("{size:#x} pages for each buffer");
        send(&name, words(F_RXTX_MAP, TX, RX, size), INVALID_WORDS, Any)?;
    }
    for _ in 0..3 {
        map()?;
        send(&"map twice", MAP, denied, Same)?;
        send(&"map others", words(F_RXTX_MAP, RX, TX, 1), denied, Same)?;
        send(&"release without a list", RELEASE, done(), Is(denied))?;
        good()?;
        send(&"unmap", UNMAP, done(), Same)?;
        send(&"unmap twice", UNMAP, INVALID_WORDS, Same)?;
        send(&"share after unmapping", x, INVALID_WORDS, Is(denied))?;
    }
    map()?;
    good()
}

/// The numbers of OP-TEE's service, as the driver gives them.
const UUID: [u64; 4] = [0xe078_6148, 0xe311_f8e7, 0x0200_5ebc, 0x1bc5_d5a5];

fn info(uuid: [u64; 4], flags: u64) -> Words {
    [
        F_PARTITION_INFO_GET,
        uuid[0],
        uuid[1],
        uuid[2],
        uuid[3],
        flags,
        0,
        0,
    ]
}

pub fn ffa_partitions() -> TestResult {
    let mut one = done();
    one[2] = 1;
    send(&"count all", info([0; 4], 1), one, Same)?;
    send(&"count ours", info(UUID, 1), one, Same)?;
    for word in 0..4 {
        for bit in [0, 7, 31] {
            let mut uuid = UUID;
            uuid[word] ^= 1 << bit;
            let name = format_args!("count {uuid:x?}");
            send(&name, info(uuid, 1), INVALID_WORDS, Is(done()))?;
        }
        let mut uuid = [0; 4];
        uuid[word] = UUID[word];
        send(
            &format_args!("count {uuid:x?}"),
            info(uuid, 1),
            INVALID_WORDS,
            Is(done()),
        )?;
    }
    if VERUSTY {
        for flags in [2, 3, 0x8000_0000, 0xffff_ffff] {
            let name = format_args!("a list with flags {flags:#x}");
            send(&name, info(UUID, flags), INVALID_WORDS, Same)?;
        }
    }
    Ok(())
}

pub fn ffa_partition_list() -> TestResult {
    let mut listed = done();
    (listed[2], listed[3]) = (1, 24);
    let ours = [
        0x0000_0101_0020_8001,
        0xe311_f8e7_e078_6148,
        0x1bc5_d5a5_0200_5ebc,
    ];
    for uuid in [[0; 4], UUID] {
        for n in 0..PAGE / 8 {
            write(RX + 8 * n, 0x5a5a_0000 + n);
        }
        send(&"the list", info(uuid, 0), listed, Same)?;
        for n in 0..PAGE / 8 {
            let got = read(RX + 8 * n);
            let want = ours.get(n as usize).copied().unwrap_or(0x5a5a_0000 + n);
            // How many calls at once, and what else it can do, is OP-TEE's own matter.
            let theirs = !VERUSTY && n == 0 && got as u16 == 0x8001;
            check!(
                got == want || theirs,
                "word {n} of the list is {got:#x}, expected {want:#x}"
            );
        }
        send(&"a second list", info(uuid, 0), listed, Is(failed(F_BUSY)))?;
        send(&"release", RELEASE, done(), Same)?;
    }
    good()
}

/// Every number of FF-A, but those that we know.
pub fn ffa_unknown_functions() -> TestResult {
    let known = [
        F_VERSION,
        F_FEATURES,
        F_RX_RELEASE,
        F_RXTX_MAP,
        F_RXTX_UNMAP,
        F_PARTITION_INFO_GET,
        F_ID_GET,
        F_DIRECT_REQ,
        F_MEM_SHARE,
        F_MEM_RECLAIM,
        F_FRAG_TX,
        F_SPM_ID_GET,
    ];
    // TF-A keeps these for itself, whoever the manager is: MSG_WAIT, MSG_YIELD, INTERRUPT.
    let of_tf_a = [0x8400_006b, 0x8400_006c, 0x8400_0062];
    for number in 0x60..=0x90 {
        for kind in [0x8400_0000, 0xc400_0000] {
            let f = kind | number;
            if known.contains(&f) || !VERUSTY && !of_tf_a.contains(&f) {
                continue;
            }
            // NORMAL_WORLD_RESUME is a number of the manager. TF-A says no to it.
            let code = if f == 0x8400_007c {
                DENIED
            } else {
                NOT_SUPPORTED
            };
            // Direct messages from others than Linux do not get to us.
            let is_direct = matches!(number, 0x6f | 0x70);
            for x in [0, 1, TO_TEE, u64::MAX] {
                if is_direct && x == u64::MAX {
                    continue;
                }
                let mut all = [x; 8];
                all[0] = f;
                send(
                    &format_args!("function {f:#x} with {x:#x}"),
                    all,
                    failed(code),
                    Same,
                )?;
            }
        }
    }
    // OP-TEE's own numbers lead nowhere now.
    for f in [
        CALLS_UID,
        GET_THREAD_COUNT,
        CALL_WITH_ARG,
        CALL_WITH_RPC_ARG,
        RETURN_FROM_RPC,
    ] {
        let w0 = call(f, &[MESSAGE >> 32, MESSAGE & 0xffff_ffff, 0]).w(0);
        check!(w0 == UNKNOWN, "SMC {f:#x}: {w0:#x}");
    }
    good()
}

pub fn ffa_features() -> TestResult {
    let known = [
        F_ERROR,
        F_SUCCESS,
        F_VERSION,
        F_FEATURES,
        F_RX_RELEASE,
        F_RXTX_MAP,
        F_RXTX_UNMAP,
        F_PARTITION_INFO_GET,
        F_ID_GET,
        F_DIRECT_REQ,
        F_DIRECT_RESP,
        F_MEM_SHARE,
        F_MEM_RECLAIM,
        F_FRAG_RX,
        F_FRAG_TX,
        F_SPM_ID_GET,
    ];
    let numbers = (0x60..=0x90).flat_map(|n| [0x8400_0000 | n, 0xc400_0000 | n]);
    // The first ones are interrupts of notifications, which we do not have.
    for f in numbers
        .chain(0..8)
        .chain([0x60, 0x8000_0063, 0x8500_0063, 0xffff_ffff])
    {
        let want = if known.contains(&f) {
            done()
        } else {
            failed(NOT_SUPPORTED)
        };
        for junk in [0, u64::MAX] {
            let mut x = [junk; 8];
            (x[0], x[1]) = (F_FEATURES, f);
            send(&format_args!("feature {f:#x}"), x, want, Same)?;
        }
    }
    Ok(())
}

// ---- Messages

pub fn ffa_messages() -> TestResult {
    let bad = reply([BAD_PARAMETERS as u64, 0, 0, 0, 0]);
    send(
        &"the version of messages",
        request([0, 0, 0, 0, 0]),
        reply([1, 0, 0, 0, 0]),
        Same,
    )?;
    send(
        &"the version of the OS",
        request([1, 0, 0, 0, 0]),
        reply([0, 1, 0, 0, 0]),
        Any,
    )?;
    send(
        &"what it can do",
        request([2, 0, 0, 0, 0]),
        reply([0, 4, 1, 0, 0]),
        Any,
    )?;
    let w = request([UNREGISTER, 0xabcd, 0x7f, 0, 0]);
    send(&"unregister what nobody has", w, reply([0; 5]), Same)?;
    for f in [6, 7, 0x7f, 0xffff, 0x1_0000, 0x7fff_ffff] {
        send(
            &format_args!("message {f:#x}"),
            request([f, 1, 2, 3, 4]),
            bad,
            Same,
        )?;
    }
    if VERUSTY {
        for f in [4, 5, 0x8000_0002, 0x8000_0003, 0xc000_0000, 0xffff_ffff] {
            send(
                &format_args!("message {f:#x}"),
                request([f, 1, 2, 3, 4]),
                bad,
                Same,
            )?;
        }
    }
    // From others than Linux, to others than us, and as if TF-A itself had something to say. These two would forget our
    // buffers, or switch off the core.
    for (from_to, by_tf_a) in [
        (0xffff_8000, true),
        (0xffff_8001, true),
        (0x8000_8001, true),
        (0x8001_8001, true),
        (0x0000_ffff, true),
        (0x0000_8000, false),
        (0x0000_8002, false),
        (0x0000_0000, false),
        (0x0000_0001, false),
        (0x0000_7fff, false),
        (0x0001_8001, false),
        (0x7fff_8001, false),
    ] {
        for w2 in [0, 0x8000_0008, 0x8000_0000, 0x8000_0009, 0x8000_0002] {
            for w3 in [0, UNREGISTER, V1_1] {
                // OP-TEE looks at less of this, and once is enough to see it.
                if !VERUSTY && !by_tf_a && w2 | w3 != 0 {
                    continue;
                }
                let x = [F_DIRECT_REQ, from_to, w2, w3, 0, 0, 0, 0];
                let name = format_args!("a message with w1 {from_to:#x} and w2 {w2:#x}");
                send(&name, x, INVALID_WORDS, if by_tf_a { Same } else { Any })?;
            }
        }
    }
    for w2 in [1, 0x8000_0008, 0x8000_0000, 0x7fff_ffff, 0xffff_ffff] {
        let x = [F_DIRECT_REQ, TO_TEE, w2, 0, 0, 0, 0, 0];
        send(
            &format_args!("a message with w2 {w2:#x}"),
            x,
            INVALID_WORDS,
            Any,
        )?;
    }
    // Our buffers are still there.
    send(&"map twice", MAP, failed(DENIED), Same)?;
    for ticket in [0, 1, 7, 8, 0x100, 0x7fff_ffff, 0xffff_ffff] {
        let x = request([RESUME, 0, 0, 0, ticket]);
        send(
            &format_args!("resume {ticket:#x}, which nobody has"),
            x,
            bad,
            Same,
        )?;
    }
    good()
}

/// The message has to lie in the memory, with room for a second one, as in `registered_message_place`.
pub fn ffa_message_place() -> TestResult {
    let needed = message_size(0) + RPC_SIZE;
    let last = PAGE - needed;
    let handle = share(&[FREE, FREE + 2 * PAGE])?;
    for (offset, address) in [
        (0, FREE),
        (8, FREE + 8),
        (last, FREE + last),
        (PAGE, FREE + 2 * PAGE),
        (PAGE + last, FREE + 2 * PAGE + last),
    ] {
        check!(
            answers_in(handle, offset, address),
            "a message at {offset:#x}"
        );
    }
    let mut far = [0; 32];
    for (bit, far) in far.iter_mut().enumerate() {
        *far = 1 << bit;
    }
    Message::new(CMD_CLOSE, &[]).put(FREE);
    for offset in [
        PAGE + last + 8,
        2 * PAGE - 8,
        2 * PAGE,
        0x7fff_fff8,
        0xffff_f000,
        0xffff_fff8,
    ]
    .into_iter()
    .chain(far.into_iter().filter(|&n| n >= 2 * PAGE))
    {
        check!(is_refused(handle, offset), "a message at {offset:#x}");
    }
    if VERUSTY {
        // OP-TEE maps the pages side by side, and does not mind how a message lies.
        for offset in [last + 8, PAGE - 8, 1, 2, 4, 12, PAGE + 4] {
            check!(is_refused(handle, offset), "a message at {offset:#x}");
        }
    }
    check!(read32(FREE + 20) == UNTOUCHED, "a message was used");
    for n in [122, 123, 127, 128, 0xffff_ffff] {
        let mut m = Message::new(CMD_OPEN, &[]);
        m.num_params = n;
        m.put(FREE);
        let w0 = begin(handle, 0).w(0);
        // OP-TEE finds the next page behind.
        let fits = if VERUSTY { n <= 122 } else { n <= 127 };
        let want = if fits { OK } else { EBADADDR };
        check!(w0 == want, "a message with {n:#x} parameters: {w0:#x}");
    }
    expect_reclaim(handle)?;
    check!(is_refused(handle, 0), "a message in memory that is gone");
    for unknown in [0x7777, u64::MAX, 1 << 63, 0x3fff_ffff_ffff_ffff] {
        check!(is_refused(unknown, 0), "a message in memory {unknown:#x}");
    }
    good()
}

// ---- Shares

/// Words 0 to 11 of a buffer, and the lengths in the call.
#[derive(Clone, Copy)]
struct Descriptor {
    words: [u64; 12],
    total: u64,
    here: u64,
}

fn descriptor(address: u64, count: u64) -> Descriptor {
    let mut words = [0; 12];
    words[..10].copy_from_slice(&head(count as u32, 1));
    (words[10], words[11]) = (address, count);
    Descriptor {
        words,
        total: 96,
        here: 96,
    }
}

impl Descriptor {
    fn with(mut self, word: usize, value: u64) -> Self {
        self.words[word] = value;
        self
    }

    fn send(&self) -> Words {
        put(0, &self.words);
        ffa(words(F_MEM_SHARE, self.total, self.here, 0))
    }

    /// It has to fail. What OP-TEE accepts all the same, we take back.
    fn fails(&self, name: &dyn Display, optee: Other) -> TestResult {
        let w = self.send();
        expect(name, w, INVALID_WORDS, optee)?;
        if w[0] == F_SUCCESS {
            expect_reclaim(w[2] | w[3] << 32)?;
        }
        Ok(())
    }
}

pub fn ffa_share_use_reclaim() -> TestResult {
    let mut before = [0; 4];
    for round in 0..3 {
        // One page, neighbours as two ranges, and more than one fragment holds.
        let one = share(&[FREE])?;
        let two = share(&[FREE + PAGE, FREE + 2 * PAGE])?;
        check!(answers_in(one, 64, FREE + 64), "a message in one page");
        check!(
            answers_in(two, PAGE + 64, FREE + 2 * PAGE + 64),
            "a message in the second page"
        );
        let page = |n: u64| BIG + 2 * PAGE * n;
        let mut n = 0;
        let long = share_ranges(700, 700, || {
            n += 1;
            if n == 600 {
                (FREE + 3 * PAGE, 1)
            } else {
                (page(n), 1)
            }
        });
        let Ok(long) = long else {
            println!("nwtest: note 700 ranges: {long:x?}");
            return Err(TestError::Failed);
        };
        check!(
            answers_in(long, 599 * PAGE, FREE + 3 * PAGE),
            "a message in page 599"
        );
        // Many pages in one range need no record of ours, up to 1024.
        let large = share_ranges(1024, 1, || (BIG, 1024)).unwrap_or(0);
        for handle in [one, two, long, large] {
            check!(
                !VERUSTY || !before.contains(&handle),
                "handle {handle:#x} came again at once"
            );
        }
        before = [one, two, long, large];
        for handle in [two, long] {
            expect_reclaim(handle)?;
            expect(&"take back twice", reclaim(handle), INVALID_WORDS, Same)?;
            check!(
                is_refused(handle, 0),
                "round {round}: memory that is gone was used"
            );
        }
        for handle in [one, large] {
            expect_reclaim(handle)?;
            // The handle says all, and so it stays good. The memory is still Linux's.
            expect(
                &"take one range back twice",
                reclaim(handle),
                done(),
                Is(INVALID_WORDS),
            )?;
        }
    }
    good()
}

pub fn ffa_bad_registers() -> TestResult {
    let good_one = descriptor(FREE, 1);
    for (name, x) in [
        ("an address in x3", words(F_MEM_SHARE, 96, 96, TX)),
        ("a high half in x3", words(F_MEM_SHARE, 96, 96, 1 << 32)),
        ("pages in w4", [F_MEM_SHARE, 96, 96, 0, 1, 0, 0, 0]),
        (
            "an address and pages",
            [F_MEM_SHARE, 96, 96, TX, 1, 0, 0, 0],
        ),
        (
            "an address of ours",
            [F_MEM_SHARE, 96, 96, SECURE, 1, 0, 0, 0],
        ),
    ] {
        put(0, &good_one.words);
        let w = ffa(x);
        // OP-TEE can read a list from other memory than the buffer.
        expect(&name, w, INVALID_WORDS, Any)?;
        if w[0] == F_SUCCESS {
            expect_reclaim(w[2] | w[3] << 32)?;
        }
    }
    // Wrong registers of a fragment change nothing, so the share can go on.
    let mut n = 0;
    put(0, &head(300, 300));
    for at in (HEAD_BYTES..PAGE).step_by(16) {
        put(at, &[BIG + 2 * PAGE * n, 1]);
        n += 1;
    }
    let (total, here) = lengths(300);
    let w = ffa(words(F_MEM_SHARE, total, here, 0));
    let handle = w[1] | w[2] << 32;
    expect(&"the first fragment", w, more(handle, here), Same)?;
    if VERUSTY {
        for w3 in [
            0,
            1,
            8,
            total - here + 1,
            4097,
            4112,
            0x8000_0000,
            0xffff_fff0,
        ] {
            let x = with_handle(F_FRAG_TX, handle, w3);
            send(
                &format_args!("a fragment of {w3} bytes"),
                x,
                INVALID_WORDS,
                Same,
            )?;
        }
        let mut x = with_handle(F_FRAG_TX, handle, total - here);
        x[4] = 1;
        send(&"a fragment for somebody else", x, INVALID_WORDS, Same)?;
    }
    for wrong in [handle ^ 1, handle ^ 1 << 32, 0, u64::MAX] {
        let x = with_handle(F_FRAG_TX, wrong, total - here);
        send(&"a fragment with a wrong handle", x, INVALID_WORDS, Same)?;
    }
    for at in (0..total - here).step_by(16) {
        put(at, &[BIG + 2 * PAGE * n, 1]);
        n += 1;
    }
    let x = with_handle(F_FRAG_TX, handle, total - here);
    send(&"the last fragment", x, shared(handle), Same)?;
    send(&"one more fragment", x, INVALID_WORDS, Same)?;
    for w3 in [1, 2, 0x8000_0000] {
        // Memory that is wiped first, and other flags.
        let x = with_handle(F_MEM_RECLAIM, handle, w3);
        send(
            &format_args!("take back with flags {w3:#x}"),
            x,
            INVALID_WORDS,
            Same,
        )?;
    }
    expect_reclaim(handle)?;
    good()
}

pub fn ffa_bad_descriptors() -> TestResult {
    let d = descriptor(FREE, 1);
    let cases = [
        ("from somebody else", 0, 0x2f_0001, Any),
        ("from us", 0, 0x2f_8001, Any),
        ("memory of a device", 0, 0x13_0000, Fails),
        ("memory without a cache", 0, 0x27_0000, Fails),
        ("memory without a type", 0, 0, Fails),
        ("to be wiped", 0, 1 << 32 | 0x2f_0000, Any),
        ("all flags", 0, 0xffff_ffff << 32 | 0x2f_0000, Fails),
        ("with a handle", 1, 1, Any),
        ("with a tag", 2, 1, Any),
        ("no receiver", 3, 0x10, Fails),
        ("two receivers", 3, 0x2_0000_0010, Fails),
        ("2^32 - 1 receivers", 3, 0xffff_ffff_0000_0010, Fails),
        ("receivers of no size", 3, 0x1_0000_0000, Fails),
        ("receivers of 8 bytes", 3, 0x1_0000_0008, Any),
        ("receivers of 32 bytes", 3, 0x1_0000_0020, Any),
        ("receivers of 2^32 - 16 bytes", 3, 0x1_ffff_fff0, Fails),
        ("receivers at the start", 4, 0, Fails),
        ("receivers at byte 49", 4, 0x31, Fails),
        ("receivers at the ranges", 4, 0x50, Fails),
        ("receivers behind the end", 4, 0x1000, Fails),
        ("receivers at 2^32 - 16", 4, 0xffff_fff0, Fails),
        ("reserved words", 5, 1, Any),
        ("for somebody else", 6, 0x40_0002_8002, Fails),
        ("for Linux itself", 6, 0x40_0002_0000, Fails),
        ("only to read", 6, 0x40_0001_8001, Fails),
        ("without rights", 6, 0x40_0000_8001, Fails),
        ("to run code", 6, 0x40_000a_8001, Fails),
        ("ranges at the start", 6, 0x0002_8001, Fails),
        ("ranges at byte 65", 6, 0x41_0002_8001, Fails),
        ("ranges at the next word", 6, 0x48_0002_8001, Fails),
        ("ranges behind the end", 6, 0x1000_0002_8001, Fails),
        ("ranges at 2^32 - 16", 6, 0xffff_fff0_0002_8001, Fails),
        ("a reserved word of the receiver", 7, 1, Any),
        ("no pages", 8, 1 << 32, Fails),
        ("too many pages", 8, 1 << 32 | 2, Fails),
        ("2^32 - 1 pages", 8, 1 << 32 | 0xffff_ffff, Fails),
        ("no ranges", 8, 1, Fails),
        // 16 times these is small again, or 0.
        ("2^28 ranges", 8, 1 << 60 | 0x1000_0000, Fails),
        ("2^28 + 1 ranges", 8, 0x1000_0001 << 32 | 0x1000_0001, Fails),
        ("2^32 - 1 ranges", 8, u64::MAX, Fails),
        ("a reserved word before the ranges", 9, 1, Any),
        ("an empty range", 11, 0, Fails),
        ("a range that is longer", 11, 2, Fails),
        ("a range with 2^32 - 1 pages", 11, 0xffff_ffff, Fails),
        ("a reserved word of the range", 11, 1 << 32 | 1, Any),
    ];
    for (name, word, value, optee) in cases {
        d.with(word, value).fails(&name, optee)?;
        good()?;
    }
    // With the lengths that these numbers of ranges would have in 32 bits.
    for ranges in [0x1000_0000, 0x1000_0001, 0xf000_0001] {
        let mut d = d.with(8, ranges << 32 | ranges);
        d.total = (HEAD_BYTES + 16 * ranges) & 0xffff_ffff;
        d.here = d.total;
        d.fails(
            &format_args!("{ranges:#x} ranges and {} bytes", d.total),
            Fails,
        )?;
    }
    good()
}

pub fn ffa_bad_ranges() -> TestResult {
    for (name, address) in NOT_NORMAL {
        // OP-TEE takes an address inside of a page, if the page is normal memory.
        let inside = address % PAGE != 0;
        descriptor(address, 1).fails(&name, if inside { Any } else { Fails })?;
    }
    for (name, address, count) in [
        ("up to the end and one more", NORMAL.end - PAGE, 2),
        ("one before the start", NORMAL.start - PAGE, 2),
        ("over our memory", NORMAL.start - 0x3200_0000, 0x3_2001),
        ("one page of ours at the end", SECURE - PAGE, 2),
        ("to the end of all addresses", !(PAGE - 1), 1),
        ("over the end of all addresses", !(PAGE - 1), 2),
        ("2^20 pages", FREE, 1 << 20),
        ("2^32 - 1 pages", FREE, 0xffff_ffff),
        ("a sum that is 0", !(PAGE - 1) << 20, 1 << 20),
    ] {
        descriptor(address, count).fails(&format_args!("a range {name}"), Fails)?;
    }
    // One bad range, first, in the middle and last, also in the second fragment.
    for bad in [SECURE, NORMAL.start - PAGE, NORMAL.end] {
        for count in [3u64, 400] {
            for place in [0, 1, count - 1] {
                let mut n = 0;
                let w = share_ranges(count, count, || {
                    n += 1;
                    let address = if n - 1 == place {
                        bad
                    } else {
                        BIG + 2 * PAGE * n
                    };
                    (address, 1)
                });
                let name = format_args!("range {place} of {count} at {bad:#x}");
                check!(w == Err(INVALID_WORDS), "{name}: {w:x?}");
            }
        }
        good()?;
    }
    // Sums of two ranges that are right in 32 bits.
    for counts in [[0xffff_ffff, 2], [0x8000_0000, 0x8000_0001], [1, 0], [0, 1]] {
        // For OP-TEE an empty range is no harm.
        if !VERUSTY && counts.contains(&0) {
            continue;
        }
        let mut n = 0;
        let w = share_ranges(1, 2, || {
            n += 1;
            (FREE + 2 * PAGE * n, counts[n as usize - 1])
        });
        check!(
            w == Err(INVALID_WORDS),
            "ranges with {counts:x?} pages: {w:x?}"
        );
    }
    // The same page twice is no harm.
    let handle = share(&[FREE, FREE])?;
    check!(answers_in(handle, PAGE, FREE), "a page that is there twice");
    expect_reclaim(handle)?;
    if VERUSTY {
        let w = share_ranges(16385, 1, || (NORMAL.start, 16385));
        check!(w == Err(INVALID_WORDS), "16385 pages: {w:x?}");
    }
    good()
}

/// Starts a share of 600 single pages, which needs three fragments. The handle, and what is still to send.
fn begin_long() -> Result<(u64, u64, u64), TestError> {
    let (total, here) = lengths(600);
    put(0, &head(600, 600));
    for (n, at) in (HEAD_BYTES..PAGE).step_by(16).enumerate() {
        put(at, &[BIG + 2 * PAGE * n as u64, 1]);
    }
    let w = ffa(words(F_MEM_SHARE, total, here, 0));
    let handle = w[1] | w[2] << 32;
    expect(&"the first fragment", w, more(handle, here), Same)?;
    // All further fragments have the same words, as a page may be there twice.
    for (n, at) in (0..PAGE).step_by(16).enumerate() {
        put(at, &[BIG + 2 * PAGE * n as u64, 1]);
    }
    Ok((handle, here, total))
}

fn end_long(handle: u64, sent: u64, total: u64) -> TestResult {
    let x = with_handle(F_FRAG_TX, handle, PAGE);
    send(&"the second fragment", x, more(handle, sent + PAGE), Same)?;
    let x = with_handle(F_FRAG_TX, handle, total - sent - PAGE);
    send(&"the last fragment", x, shared(handle), Same)?;
    expect_reclaim(handle)
}

pub fn ffa_fragments() -> TestResult {
    second_core::start()?;
    // Any other share ends an unfinished one, also a share of the page for messages.
    share_for_messages(MESSAGE);
    let (handle, sent, total) = begin_long()?;
    // Not a share before all of it is here.
    check!(is_refused(handle, 0), "a message in an unfinished share");
    let x = with_handle(F_MEM_RECLAIM, handle, 0);
    send(&"take an unfinished share back", x, INVALID_WORDS, Same)?;
    end_long(handle, sent, total)?;

    // The other core brings the second one. Nothing ties a share to a core.
    let (handle, sent, total) = begin_long()?;
    let w = ask(with_handle(F_FRAG_TX, handle, PAGE))?;
    expect(
        &"a fragment from the second core",
        w,
        more(handle, sent + PAGE),
        Same,
    )?;
    let x = with_handle(F_FRAG_TX, handle, total - sent - PAGE);
    send(&"the last fragment", x, shared(handle), Same)?;
    let w = ask(with_handle(F_MEM_RECLAIM, handle, 0))?;
    expect(&"take back on the second core", w, done(), Same)?;

    if !VERUSTY {
        return good();
    }
    // Each of these ends the share, so that even the right one comes too late.
    for (name, w3, word, value) in [
        ("a short one", 16, 0, BIG),
        ("one that is not full", PAGE - 16, 0, BIG),
        ("a bad range at the end", PAGE, 510, SECURE),
        ("a range with more pages than there are", PAGE, 511, 600),
        ("an empty range", PAGE, 1, 0),
    ] {
        let (handle, _, _) = begin_long()?;
        let old = read(TX + 8 * word);
        put(8 * word, &[value]);
        send(
            &name,
            with_handle(F_FRAG_TX, handle, w3),
            INVALID_WORDS,
            Same,
        )?;
        put(8 * word, &[old]);
        let x = with_handle(F_FRAG_TX, handle, PAGE);
        send(&format_args!("after {name}"), x, INVALID_WORDS, Same)?;
        good()?;
    }
    // So does another share, also a bad one. A message does not.
    for bad in [false, true] {
        let (handle, _, _) = begin_long()?;
        if bad {
            descriptor(SECURE, 1).fails(&"a bad share in between", Same)?;
        } else {
            expect_reclaim(share(&[FREE])?)?;
        }
        let x = with_handle(F_FRAG_TX, handle, PAGE);
        send(&"a fragment after another share", x, INVALID_WORDS, Same)?;
    }
    let (handle, sent, total) = begin_long()?;
    let got = put_and_send(Way::RpcArg, MESSAGE, &Message::new(CMD_CLOSE, &[]));
    judge(
        &"a message in between",
        got,
        Done(ITEM_NOT_FOUND),
        OpTee::Same,
    )?;
    end_long(handle, sent, total)?;
    good()
}

/// Only with Verusty: `VERSION` is how a new driver begins. The old buffers and the unfinished share are gone, but not
/// what was shared.
pub fn ffa_version_is_a_new_start() -> TestResult {
    let kept = share(&[FREE, FREE + 2 * PAGE])?;
    for asked in [V1_1, 0, 0x7fff_ffff] {
        let (handle, ..) = begin_long()?;
        let w = version(asked);
        check!(w[0] == V1_1, "version: {w:x?}");
        let x = with_handle(F_FRAG_TX, handle, PAGE);
        send(&"a fragment without buffers", x, INVALID_WORDS, Same)?;
        send(&"release without buffers", RELEASE, failed(DENIED), Same)?;
        map()?;
        send(&"a fragment after a new start", x, INVALID_WORDS, Same)?;
        good()?;
    }
    let (handle, ..) = begin_long()?;
    send(&"unmap during a share", UNMAP, done(), Same)?;
    map()?;
    for at in (0..PAGE).step_by(16) {
        put(at, &[BIG + at * 512, 1]);
    }
    let x = with_handle(F_FRAG_TX, handle, PAGE);
    send(&"a fragment for new buffers", x, INVALID_WORDS, Same)?;
    check!(answers_in(kept, 0, FREE), "an old share is gone");
    expect_reclaim(kept)?;
    good()
}

/// One bit after the other in the words of a good descriptor. Only another good page may be accepted.
pub fn ffa_every_bit_of_a_descriptor() -> TestResult {
    let d = descriptor(FREE, 1);
    let mut accepted = 0;
    for word in 0..12 {
        for bit in 0..64 {
            let changed = d.with(word, d.words[word] ^ 1 << bit);
            let page = changed.words[10];
            let fine = word == 10 && page.is_multiple_of(PAGE) && NORMAL.contains(&page);
            let name = format_args!("word {word} with bit {bit} the other way");
            if !fine {
                changed.fails(&name, Same)?;
                continue;
            }
            let w = changed.send();
            check!(w[0] == F_SUCCESS, "{name}: {w:x?}");
            expect_reclaim(w[2] | w[3] << 32)?;
            accepted += 1;
        }
    }
    check!(accepted >= 10, "only {accepted} other pages were good");
    good()
}

/// All lengths up to 160 bytes, and some large ones. Only 96 and 96 is right for one range.
pub fn ffa_every_length() -> TestResult {
    let mut d = descriptor(FREE, 1);
    let large = [
        4095,
        4096,
        4097,
        8192,
        0x1_0000,
        0x8000_0060,
        0xffff_ffff,
        0xffff_fff0,
    ];
    let all = || (0..=160).chain(large);
    for total in all() {
        for here in all().filter(|&here| (total, here) != (96, 96)) {
            (d.total, d.here) = (total, here);
            d.fails(&format_args!("{total} bytes, {here} of them here"), Same)?;
        }
    }
    // Only the low halves count.
    put(0, &d.words);
    let w = ffa(words(F_MEM_SHARE, 7 << 32 | 96, 9 << 32 | 96, 0));
    check!(w[0] == F_SUCCESS, "lengths with junk above: {w:x?}");
    expect_reclaim(w[2] | w[3] << 32)?;
    good()
}

// ---- Handles

pub fn ffa_handles() -> TestResult {
    let pages = [FREE, FREE + 2 * PAGE];
    let handle = share(&pages)?;
    let single = share(&pages[..1])?;
    // A handle of one range says it all, so to take back any of them is right for us.
    let says_all = |h: u64| h >> 62 == 1;
    let mut random = Random(SEED);
    let flipped = (0..64).flat_map(|bit| [handle ^ 1 << bit, single ^ 1 << bit]);
    let odd = [
        0,
        1,
        u64::MAX,
        !handle,
        handle + 1,
        handle.wrapping_sub(1),
        handle.swap_bytes(),
    ];
    let guesses = flipped.chain(odd).chain((0..500).map(|_| random.next()));
    for guess in guesses.filter(|&h| h != handle && h != single) {
        // OP-TEE numbers its shares from 0, so these are others of ours.
        if !VERUSTY && guess >> 32 == handle >> 32 && guess as u32 <= 64 {
            continue;
        }
        let name = format_args!("take {guess:#x} back");
        let x = with_handle(F_MEM_RECLAIM, guess, 0);
        if VERUSTY && says_all(guess) {
            send(&name, x, done(), Same)?;
        } else {
            send(&name, x, INVALID_WORDS, Same)?;
            check!(is_refused(guess, 0), "a message in {guess:#x}");
        }
    }
    if VERUSTY {
        // These say themselves where the memory is. It has to be normal, all of it.
        let say = |page: u64, count: u64| 1 << 62 | (count - 1) << 36 | (page / PAGE % (1 << 36));
        for (name, address) in NOT_NORMAL.into_iter().take(12) {
            // Bits above 47 cannot be said.
            if address >> 48 == 0 {
                check!(is_refused(say(address, 1), 0), "a message in {name}");
            }
        }
        check!(
            is_refused(say(NORMAL.end - PAGE, 2), 0),
            "one page too many"
        );
        check!(
            is_refused(say(SECURE - 1023 * PAGE, 1024), 0),
            "our page at the end"
        );
        check!(
            answers_in(say(FREE, 1), 0, FREE),
            "a handle that Linux made itself"
        );
        check!(
            !answers_in(say(NORMAL.end - 2 * PAGE, 2), 0, FREE),
            "a message elsewhere"
        );
    }
    check!(
        answers_in(handle, PAGE, pages[1]),
        "a message in the good one"
    );
    check!(
        answers_in(single, 0, pages[0]),
        "a message in the good one of one page"
    );
    expect_reclaim(handle)?;
    expect_reclaim(single)?;
    good()
}

/// The table is full. Then a call still has to work, or no session could be closed.
///
/// OP-TEE has 64 places. We stop before the last one: when none is left, OP-TEE frees the first one although it is in
/// use, and the next share ends in a panic.
pub fn ffa_full_table() -> TestResult {
    let pages = |n: u64| {
        [
            FREE + 2 * PAGE * (n % 16),
            FREE + 2 * PAGE * (n % 16) + PAGE,
        ]
    };
    let full = Err(failed(NO_MEMORY));
    let two = |n: u64| {
        let mut k = 0;
        share_ranges(2, 2, || {
            k += 1;
            (pages(n)[k - 1], 1)
        })
    };
    let mut handles = [0; 256];
    let most = if VERUSTY { handles.len() } else { 30 };
    for _ in 0..2 {
        let mut given = 0;
        let last = loop {
            match two(given as u64) {
                Ok(handle) if given < most => handles[given] = handle,
                Ok(handle) if !VERUSTY => {
                    expect_reclaim(handle)?;
                    break full;
                }
                other => break other,
            }
            given += 1;
        };
        check!(last == full, "after {given} shares: {last:x?}");
        check!(
            given == if VERUSTY { 216 } else { most },
            "only {given} shares"
        );
        println!("nwtest: note {given} shares of two pages each");
        for (n, &handle) in handles[..given].iter().enumerate() {
            let [first, second] = pages(n as u64);
            check!(answers_in(handle, 0, first), "a message in share {n}");
            check!(answers_in(handle, PAGE, second), "a message in share {n}");
        }
        if VERUSTY {
            for n in 0..1000 {
                let w = share_ranges(1, 1, || (FREE, 1));
                check!(w.is_ok(), "share {n} of one page: {w:x?}");
            }
            good()?;
        }
        // One goes, and there is room for one.
        expect_reclaim(handles[7])?;
        let Ok(again) = two(7) else {
            println!("nwtest: note no room for one share");
            return Err(TestError::Failed);
        };
        handles[7] = again;
        check!(!VERUSTY || two(8) == full, "room for two shares");
        for &handle in &handles[..given] {
            expect_reclaim(handle)?;
        }
        good()?;
    }
    if !VERUSTY {
        return Ok(());
    }
    // All pages, twice, to see that they come back.
    for _ in 0..2 {
        let w = share_ranges(16384, 1, || (BIG, 16384));
        let Ok(all) = w else {
            println!("nwtest: note all pages: {w:x?}");
            return Err(TestError::Failed);
        };
        check!(two(0) == full, "two pages more");
        good()?;
        expect_reclaim(all)?;
        let w = two(0);
        check!(w.is_ok(), "two pages after all: {w:x?}");
        expect_reclaim(w.unwrap_or(0))?;
    }
    // A share that fails for want of room is given up as a whole.
    good()
}

/// The descriptor changes while it is read. What comes out has to be a good share, or none.
pub fn ffa_share_race() -> TestResult {
    second_core::start()?;
    let target = |word: u64, values| Target {
        address: TX + 8 * word,
        half: false,
        values,
    };
    // OP-TEE takes such an address, and then no message is where we look for it.
    let unaligned = if VERUSTY { FREE + 1 } else { SECURE };
    let mut mine = [0; 12];
    mine[..10].copy_from_slice(&head(2, 2));
    put(0, &mine);
    change(&[
        target(8, [2 << 32 | 2, 2 << 32 | 2, 1 << 32 | 1, u64::MAX]),
        target(10, [FREE, FREE + 2 * PAGE, FREE, SECURE]),
        target(11, [1, 1, 1, 2]),
        target(12, [FREE, FREE + 2 * PAGE, SECURE, unaligned]),
        target(13, [1, 1, 1, 0xffff_ffff]),
    ])?;
    let (mut accepted, mut refused) = (0, 0);
    let (enough, late) = (after(700), after(6000));
    while !(late() || enough() && accepted > 20 && refused > 20) {
        let w = ffa(words(F_MEM_SHARE, 112, 112, 0));
        // OP-TEE may see too many pages, for which it has no room.
        if w == INVALID_WORDS || !VERUSTY && w == failed(NO_MEMORY) {
            refused += 1;
            continue;
        }
        let handle = w[2] | w[3] << 32;
        check!(w == shared(handle), "during a race: {w:x?}");
        accepted += 1;
        // Whichever pages it took, a message is there.
        for address in [FREE, FREE + 2 * PAGE] {
            Message::new(CMD_CLOSE, &[]).put_only(address);
        }
        // OP-TEE takes one range with the length of two.
        for offset in [0, PAGE].into_iter().take(if VERUSTY { 2 } else { 1 }) {
            let w0 = begin(handle, offset).w(0);
            check!(w0 == OK, "a message in a share from a race: {w0:#x}");
        }
        expect_reclaim(handle)?;
    }
    order(REST)?;
    println!("nwtest: note race for a share: {accepted} times shared, {refused} times refused");
    check!(
        accepted > 20 && refused > 20,
        "an answer never came, so there was no race"
    );
    good()
}

// ---- Random calls

/// What the table in docs/FFA.md says of calls without memory: which numbers, buffers and lengths.
fn model(x: &Words, mapped: &mut bool) -> Option<Words> {
    let w = x.map(|x| x & 0xffff_ffff);
    let when = |good: bool, answer: Words| if good { answer } else { INVALID_WORDS };
    let nobody = [w[1], w[2], w[3], w[4]] == [0; 4] || [w[1], w[2], w[3], w[4]] == UUID;
    Some(match w[0] {
        F_FEATURES | F_MEM_SHARE | F_MEM_RECLAIM => return None,
        F_RXTX_MAP if *mapped => failed(DENIED),
        F_RXTX_MAP => {
            let fine = |x: u64| x.is_multiple_of(PAGE) && NORMAL.contains(&x);
            *mapped = fine(x[1]) && fine(x[2]) && x[1] != x[2] && w[3] == 1;
            when(*mapped, done())
        }
        F_RXTX_UNMAP => when(core::mem::replace(mapped, false), done()),
        F_RX_RELEASE => {
            if *mapped {
                done()
            } else {
                failed(DENIED)
            }
        }
        F_PARTITION_INFO_GET if w[5] == 1 => when(nobody, [F_SUCCESS, 0, 1, 0, 0, 0, 0, 0]),
        F_PARTITION_INFO_GET => when(
            nobody && w[5] == 0 && *mapped,
            [F_SUCCESS, 0, 1, 24, 0, 0, 0, 0],
        ),
        // No share is open here.
        F_FRAG_TX => INVALID_WORDS,
        F_DIRECT_REQ if w[1] != TO_TEE || w[2] != 0 => INVALID_WORDS,
        F_DIRECT_REQ => match w[3] {
            0 => reply([1, 0, 0, 0, 0]),
            1 => reply([0, 1, 0, 0, 0]),
            2 => reply([0, 4, 1, 0, 0]),
            UNREGISTER => reply([0; 5]),
            CALL => return None,
            _ => reply([BAD_PARAMETERS as u64, 0, 0, 0, 0]),
        },
        _ => return None,
    })
}

/// Calls with registers that are nearly right, in any order, against a model of the buffers.
pub fn ffa_random_calls() -> TestResult {
    const CALLS: u32 = 20_000;
    let functions = [
        F_RXTX_MAP,
        F_RXTX_UNMAP,
        F_RX_RELEASE,
        F_PARTITION_INFO_GET,
        F_DIRECT_REQ,
        F_FRAG_TX,
    ];
    let values = [
        0,
        1,
        2,
        3,
        TO_TEE,
        TX,
        RX,
        SECURE,
        PAGE,
        96,
        RESUME,
        u64::MAX,
    ];
    let mut random = Random(SEED);
    let mut mapped = true;
    let mut good_ones = 0;
    for number in 0..CALLS {
        let mut x: Words = core::array::from_fn(|_| {
            let value = values[random.below(values.len() as u64) as usize];
            if random.below(8) == 0 {
                value ^ 1 << random.below(64)
            } else {
                value
            }
        });
        x[0] = functions[random.below(functions.len() as u64) as usize];
        // Most of them begin with something that makes sense.
        match (x[0], random.below(4)) {
            (_, 0) => {}
            (F_RXTX_MAP, _) => (x[1], x[2], x[3]) = (TX, RX, x[3] & 1),
            (F_PARTITION_INFO_GET, n) => {
                x[1..5].copy_from_slice(&if n == 1 { [0; 4] } else { UUID });
                x[5] &= 1;
            }
            (F_DIRECT_REQ, _) => (x[1], x[2]) = (TO_TEE, 0),
            _ => {}
        }
        let Some(want) = model(&x, &mut mapped) else {
            continue;
        };
        let w = ffa(x);
        check!(
            w == want,
            "random call {number}, {x:x?}: {w:x?}, expected {want:x?}"
        );
        good_ones += (w[0] != F_ERROR) as u32;
    }
    println!("nwtest: note random calls of FF-A: {good_ones} of {CALLS} without an error");
    check!(good_ones > CALLS / 10, "nearly all calls fail");
    let _ = ffa(UNMAP);
    map()?;
    arch::interrupt_after(None);
    good()
}
