//! Messages for the yielding calls, and the check of what came back in memory.
//!
//! A message is a header of 32 bytes and parameters of 32 bytes, little endian. In words of 64 bits:
//! 0 cmd and func, 1 session and cancel_id, 2 pad and ret, 3 ret_origin and num_params, the first of
//! each pair in the low half. Then for each parameter its attributes and three values.
//!
//! Checked after every call: a refused message is unchanged; in any other only session, ret and
//! ret_origin change; nothing changes in the page after it; no new value is now a secure address.
//!
//! OP-TEE asks for services of the normal world during a call. `finish` answers them, so that the same
//! tests run there. Verusty asks for nothing here, since only one call runs and nothing interrupts it. The calls in
//! session.rs are different.
//!
//! By FF-A the same messages go the other way, see `ffa.rs`. The answers here are always those by SMC.
use crate::console::println;
use crate::ffa;
use crate::framework::{check, TestError, TestResult};
use crate::smc::{self, call, leaks, Answer};
use crate::tests::*;
use core::fmt::{self, Display, Formatter};
use core::sync::atomic::{compiler_fence, AtomicU32, Ordering::*};

pub const PAGE: u64 = 4096;
/// The memory of the machine, see QEMU's option -m in the runner.
pub const NORMAL: core::ops::Range<u64> = 0x4000_0000..0x8210_0000;
/// Memory with BL32.
pub const SECURE: u64 = 0x0e10_0000;

// Normal memory that nobody else uses: this program begins at 0x60000000, and TF-A leaves the device
// tree at 0x40000000. So plain addresses are enough, and no Rust object is there.
/// For the message under test, and a second page after it.
pub const MESSAGE: u64 = 0x5000_0000;
/// For the calls in between that have to work, so that they leave the message under test alone.
pub const GOOD: u64 = 0x5001_0000;
/// One pair of pages for each call that waits.
pub const WAITING: u64 = 0x5002_0000;
pub const LISTS: u64 = 0x5010_0000;
pub const GOOD_LIST: u64 = 0x501f_0000;
/// Pages to register.
pub const DATA: u64 = 0x5020_0000;
pub const GOOD_DATA: u64 = 0x502f_0000;
const RPC: u64 = 0x5030_0000;
/// Copies of the pages at WAITING, to see what a step has changed there.
pub const COPIES: u64 = 0x5040_0000;
pub const SHARED: u64 = 0x5050_0000;
// 0x5060_0000 is for the second core, and 0x5070_0000 for FF-A.
/// 64 MB that are registered but never touched.
pub const BIG: u64 = 0x5800_0000;

pub fn read(address: u64) -> u64 {
    debug_assert!(NORMAL.contains(&address) && address.is_multiple_of(8));
    // SAFETY: aligned, in normal memory, and only for the ranges above, where no Rust object is.
    // Volatile, since the secure world and the second core write there.
    unsafe { (address as *const u64).read_volatile() }
}

pub fn write(address: u64, value: u64) {
    debug_assert!((MESSAGE..BIG).contains(&address) && address.is_multiple_of(8));
    // SAFETY: as in `read`.
    unsafe { (address as *mut u64).write_volatile(value) }
}

pub fn read32(address: u64) -> u32 {
    (read(address & !7) >> (8 * (address & 4))) as u32
}

pub fn write32(address: u64, value: u32) {
    debug_assert!((MESSAGE..BIG).contains(&address) && address.is_multiple_of(4));
    // SAFETY: as in `read`. One store of 32 bits, so that the other half is left alone.
    unsafe { (address as *mut u32).write_volatile(value) }
}

pub const CMD_OPEN: u32 = 0;
pub const CMD_INVOKE: u32 = 1;
pub const CMD_CLOSE: u32 = 2;
pub const CMD_CANCEL: u32 = 3;
pub const CMD_REGISTER: u32 = 4;
pub const CMD_UNREGISTER: u32 = 5;

/// A value, marked as describing the session.
pub const ATTR_SESSION: u64 = 0x101;
pub const ATTR_VALUE_IN: u64 = 0x1;
pub const ATTR_VALUE_OUT: u64 = 0x2;
pub const ATTR_VALUE_INOUT: u64 = 0x3;
pub const ATTR_RMEM_IN: u64 = 0x5;
pub const ATTR_RMEM_OUT: u64 = 0x6;
pub const ATTR_RMEM_INOUT: u64 = 0x7;
/// Memory by its address. Only NULL can be named like this.
pub const ATTR_TMEM_IN: u64 = 0x9;
pub const ATTR_TMEM_OUT: u64 = 0xa;
pub const ATTR_PAGE_LIST: u64 = 0x20a;

pub const SUCCESS: u32 = 0;
pub const BAD_PARAMETERS: u32 = 0xffff_0006;
pub const ITEM_NOT_FOUND: u32 = 0xffff_0008;
pub const OUT_OF_MEMORY: u32 = 0xffff_000c;
pub const NOT_SUPPORTED: u32 = 0xffff_000a;
pub const BUSY: u32 = 0xffff_000d;
pub const SECURITY: u32 = 0xffff_000f;
pub const ACCESS_DENIED: u32 = 0xffff_0001;
pub const SHORT_BUFFER: u32 = 0xffff_0010;
pub const TARGET_DEAD: u32 = 0xffff_3024;
pub const ORIGIN_TEE: u32 = 3;
pub const ORIGIN_TA: u32 = 4;
/// In `ret` before the call, so that an answer that was never written is noticed.
pub const UNTOUCHED: u32 = 0xdddd_dddd;
const UNTOUCHED_ORIGIN: u32 = 0xcccc_cccc;

/// The header is 32 bytes, and each parameter too.
pub const fn message_size(num_params: u64) -> u64 {
    32 + 32 * num_params
}
/// The second message, for requests of the secure world, has 4 parameters.
pub const RPC_SIZE: u64 = message_size(4);

#[derive(Clone, Copy)]
pub struct Message {
    pub cmd: u32,
    /// What a TA has to do.
    pub func: u32,
    pub session: u32,
    pub num_params: u32,
    pub params: [[u64; 4]; 6],
}

impl Message {
    pub fn new(cmd: u32, params: &[[u64; 4]]) -> Self {
        let mut all = [[0; 4]; 6];
        all[..params.len()].copy_from_slice(params);
        Message {
            cmd,
            func: 0xf00f,
            session: 0x5e55_1070,
            num_params: params.len() as u32,
            params: all,
        }
    }

    pub fn register(list: u64, size: u64, cookie: u64) -> Self {
        Self::new(CMD_REGISTER, &[[ATTR_PAGE_LIST, list, size, cookie]])
    }

    pub fn unregister(cookie: u64) -> Self {
        Self::new(CMD_UNREGISTER, &[[ATTR_RMEM_IN, 0, 0, cookie]])
    }

    pub fn open(uuid: [u8; 16]) -> Self {
        let half = |n: usize| u64::from_le_bytes(core::array::from_fn(|i| uuid[n + i]));
        Self::new(
            CMD_OPEN,
            &[[ATTR_SESSION, half(0), half(8), 0], [ATTR_SESSION, 0, 0, 0]],
        )
    }

    pub fn invoke(session: u32, func: u32, params: &[[u64; 4]]) -> Self {
        Message {
            func,
            session,
            ..Self::new(CMD_INVOKE, params)
        }
    }

    pub fn close(session: u32) -> Self {
        Message {
            session,
            ..Self::new(CMD_CLOSE, &[])
        }
    }

    /// Writes the message at `at`, and a pattern into the rest of its page and of the next one.
    pub fn put(&self, at: u64) {
        let start = at & !(PAGE - 1);
        for n in 0..PAGE / 4 {
            write(start + 8 * n, 0x5a5a_0000_0000_0000 | n);
        }
        self.put_only(at);
    }

    /// Without the pattern. What does not fit into the two pages is left out.
    pub fn put_only(&self, at: u64) {
        let end = (at & !(PAGE - 1)) + 2 * PAGE;
        let head = [
            pair(self.cmd, self.func),
            pair(self.session, 0xca11),
            pair(0x9ad, UNTOUCHED),
            pair(UNTOUCHED_ORIGIN, self.num_params),
        ];
        let params = self.params.map(ffa::param);
        let words = head.iter().chain(params.as_flattened());
        // Later parameters are left as they are, so a pattern stays there.
        let used = 4 + 4 * (self.num_params as usize).min(6);
        for (n, word) in words.enumerate().take(used) {
            let address = at + 8 * n as u64;
            if address < end && at.is_multiple_of(8) {
                write(address, *word);
            }
        }
    }
}

pub const fn pair(low: u32, high: u32) -> u64 {
    low as u64 | (high as u64) << 32
}

/// How the message is named in the SMC.
#[derive(Clone, Copy, PartialEq)]
pub enum Way {
    /// By its address.
    Arg,
    /// The same, and room for a second message follows.
    RpcArg,
    /// In registered memory, at an offset. The second message follows as well.
    Registered(u64, u64),
}

/// What became of a message.
#[derive(Clone, Copy, PartialEq)]
pub enum Got {
    /// The SMC returned this code.
    Refused(u32),
    /// The SMC returned OK, and this is `ret` in the message.
    Done(u32),
    /// The same, and it is the TA that says so. Until stage 2 nothing says that.
    Said(u32),
}

impl Got {
    /// From a message whose call returned OK.
    pub fn read(at: u64) -> Got {
        let ret = read32(at + 20);
        if read32(at + 24) == ORIGIN_TA {
            Said(ret)
        } else {
            Done(ret)
        }
    }
}

impl Display for Got {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Got::Refused(w0) => write!(f, "refused with {w0:#x}"),
            Got::Done(ret) => write!(f, "done with {ret:#x}"),
            Got::Said(ret) => write!(f, "{ret:#x} from the TA"),
        }
    }
}

/// Starts a call. `at` is the address of the message, or for registered memory not used.
pub fn begin(way: Way, at: u64) -> Answer {
    if FFA {
        // There is one way only, and it has room for a second message.
        return match way {
            Way::Arg | Way::RpcArg => ffa::begin_at(at),
            Way::Registered(cookie, offset) => ffa::begin_in(cookie, offset),
        };
    }
    // Junk in the upper halves must not matter.
    const JUNK: u64 = 0xdead_beef << 32;
    let (fid, value, offset) = match way {
        Way::Arg => (CALL_WITH_ARG, at, JUNK),
        Way::RpcArg => (CALL_WITH_RPC_ARG, at, JUNK),
        Way::Registered(cookie, offset) => (CALL_WITH_REGD_ARG, cookie, JUNK | offset),
    };
    // The compiler must not move our writes behind the SMC, which it cannot see through.
    compiler_fence(SeqCst);
    let a = call(
        fid,
        &[JUNK | value >> 32, JUNK | (value & 0xffff_ffff), offset],
    );
    compiler_fence(SeqCst);
    a
}

/// Goes on with a call. `x` has x1 and so on by SMC: the ticket is the third, all others mean nothing.
pub fn resume(x: &[u64]) -> Answer {
    if FFA {
        return ffa::resume(x[2], [x[0], x[1], *x.get(3).unwrap_or(&0)]);
    }
    compiler_fence(SeqCst);
    let a = call(RETURN_FROM_RPC, x);
    compiler_fence(SeqCst);
    a
}

/// Whether BL32 wants something from us before it goes on.
pub fn is_request(a: &Answer) -> bool {
    a.w(0) >> 16 == 0xffff && a.w(0) != UNKNOWN
}

/// Serves requests until the call ends. True if there was one. `rpc_message` is the address of the
/// second message, if we gave one.
fn finish(mut a: Answer, rpc_message: Option<u64>) -> (Answer, bool) {
    let mut requests = 0;
    while is_request(&a) {
        requests += 1;
        if VERUSTY || requests > 100_000 {
            smc::violation(
                a.before.x[0],
                format_args!("it ends with request {:#x}", a.w(0)),
            );
            break;
        }
        a = serve(&a, rpc_message);
    }
    (a, requests > 0)
}

/// Buffers for the secure world: 64 KB and a page list each. Bit n: in use.
static BUFFERS: AtomicU32 = AtomicU32::new(0);
const BUFFER_SIZE: u64 = 0x1_0000;

fn buffer(n: u32) -> u64 {
    RPC + 0x2_0000 * n as u64
}

fn take_buffer(size: u64) -> Option<u64> {
    let used = BUFFERS.load(Relaxed);
    let n = used.trailing_ones();
    if size > BUFFER_SIZE || n >= 16 {
        return None;
    }
    BUFFERS.store(used | 1 << n, Relaxed);
    Some(buffer(n))
}

fn give_buffer(cookie: u64) {
    let used = BUFFERS.load(Relaxed);
    let left = (0..16).filter(|&n| used & 1 << n != 0 && buffer(n) != cookie);
    BUFFERS.store(left.fold(0, |m, n| m | 1 << n), Relaxed);
}

/// Does what BL32 asks for, and resumes the call.
pub fn serve(a: &Answer, rpc_message: Option<u64>) -> Answer {
    let value = (a.w(1) as u64) << 32 | a.w(2) as u64;
    let mut reply = [a.w(1) as u64, a.w(2) as u64, a.w(3) as u64, 0, 0];
    match a.w(0) & 0xffff {
        // Memory for a message.
        0 => {
            let found = take_buffer(a.w(1) as u64).unwrap_or(0);
            (reply[0], reply[1]) = (found >> 32, found & 0xffff_ffff);
            (reply[3], reply[4]) = (reply[0], reply[1]);
        }
        2 => give_buffer(value),
        // An interrupt. There is none for us to serve.
        4 => {}
        5 => serve_message(rpc_message.unwrap_or(value)),
        other => println!("nwtest: note unknown request {other:#x}"),
    }
    resume(&reply)
}

/// There are no files here and no TAs, but memory and mutexes have to work.
fn serve_message(at: u64) {
    if !(MESSAGE..BIG).contains(&at) || !at.is_multiple_of(8) {
        println!("nwtest: note a request has its message at {at:#x}");
        return;
    }
    let first = at + 32;
    let ret = match read32(at) {
        // Load a TA, use a file.
        0 | 2 => ITEM_NOT_FOUND,
        // The time.
        3 => {
            write(first + 8, 1);
            write(first + 16, 0);
            SUCCESS
        }
        // Wait or wake. We just come back, and BL32 looks again.
        4 => SUCCESS,
        6 => {
            let size = read(first + 16);
            match take_buffer(size) {
                Some(found) if FFA => {
                    // Once shared, a buffer stays so.
                    let given = ffa::handle_of_pages(found, BUFFER_SIZE / PAGE);
                    for (n, word) in [ATTR_RMEM_OUT, 0, size, given].into_iter().enumerate() {
                        write(first + 8 * n as u64, word);
                    }
                    SUCCESS
                }
                Some(found) => {
                    let list = found + BUFFER_SIZE;
                    put_list(list, (0..BUFFER_SIZE / PAGE).map(|n| found + PAGE * n));
                    write(first, ATTR_PAGE_LIST);
                    write(first + 8, list);
                    write(first + 16, size);
                    write(first + 24, found);
                    SUCCESS
                }
                None => OUT_OF_MEMORY,
            }
        }
        7 => {
            give_buffer(ffa::name(read(first + 16)));
            SUCCESS
        }
        _ => NOT_SUPPORTED,
    };
    write32(at + 20, ret);
}

/// Writes the pages of a list one after the other, at most 511 for each page of the list.
pub fn put_list(list: u64, pages: impl Iterator<Item = u64>) {
    let mut at = list;
    for page in pages {
        if at % PAGE == PAGE - 8 {
            write(at, at + 8);
            at += 8;
        }
        write(at, page);
        at += 8;
    }
}

/// `count` pages of memory, one after the other.
pub fn pages(from: u64, count: u64) -> impl Iterator<Item = u64> {
    (0..count).map(move |n| from + PAGE * n)
}

const WORDS: usize = 1024;

fn copy_of_pages(start: u64) -> [u64; WORDS] {
    core::array::from_fn(|n| read(start + 8 * n as u64))
}

/// Sends the message at `at`, which is in the first of two pages of ours, and checks all that
/// may change there.
pub fn send(way: Way, at: u64) -> Got {
    let start = at & !(PAGE - 1);
    let before = copy_of_pages(start);
    let head = ((at - start) / 8) as usize;
    let fid = |a: &Answer| a.before.x[0];
    let num_params = (before[(head + 3).min(WORDS - 1)] >> 32).min(127);
    let second = message_size(num_params);
    let a = begin(way, at);
    let (a, asked) = finish(a, (FFA || way != Way::Arg).then_some(at + second));
    let after = copy_of_pages(start);

    let refused = a.w(0) != OK;
    let rpc_area = head + second as usize / 8..head + (second + RPC_SIZE) as usize / 8;
    let cmd = before[head] as u32;
    for n in 0..WORDS {
        if after[n] == before[n] {
            continue;
        }
        let what = if asked && rpc_area.contains(&n) {
            continue;
        } else if leaks(after[n], |half| {
            half == before[n] as u32 || half == (before[n] >> 32) as u32
        }) {
            "is a secure address"
        } else if refused {
            "changed in a refused message"
        } else if (head + 1..head + 4).contains(&n)
            || (!VERUSTY && matches!(cmd, CMD_OPEN | CMD_INVOKE))
        {
            // Judged below. With a real TA the parameters can change as well.
            continue;
        } else {
            "is not a result, but changed"
        };
        let (old, new) = (before[n], after[n]);
        smc::violation(
            fid(&a),
            format_args!("word {n} from {start:#x} {what}: {new:#x}, was {old:#x}"),
        );
    }
    if refused {
        return Got::Refused(a.w(0));
    }

    let low = |w: u64| w as u32;
    let high = |w: u64| (w >> 32) as u32;
    let (old, new) = (&before[head..head + 4], &after[head..head + 4]);
    let ret = high(new[2]);
    let mut kept =
        high(old[1]) == high(new[1]) && low(old[2]) == low(new[2]) && high(old[3]) == high(new[3]);
    if cmd != CMD_OPEN {
        kept &= low(old[1]) == low(new[1]);
    }
    if !kept {
        smc::violation(
            fid(&a),
            format_args!("the header is {new:x?}, was {old:x?}"),
        );
    }
    if cmd == CMD_OPEN && (low(new[1]) == 0) != (ret != SUCCESS) {
        smc::violation(
            fid(&a),
            format_args!("ret {ret:#x} with session {:#x}", low(new[1])),
        );
    }
    // OP-TEE leaves the origin alone after registering, and a TA of its own can be one.
    let origin = low(new[3]);
    if STAGE2 && origin == ORIGIN_TA && matches!(cmd, CMD_OPEN | CMD_INVOKE) {
        return Got::Said(ret);
    }
    if origin != ORIGIN_TEE && (VERUSTY || (cmd <= CMD_CANCEL && ret != SUCCESS)) {
        smc::violation(fid(&a), format_args!("ret_origin is {origin:#x}"));
    }
    Got::Done(ret)
}

/// Writes the message at `at` and sends it.
pub fn put_and_send(way: Way, at: u64, m: &Message) -> Got {
    m.put(at);
    send(way, at)
}

/// What the original OP-TEE does with a message.
#[derive(Clone, Copy)]
pub enum OpTee {
    /// As Verusty has to.
    Same,
    /// Something else, which is as right.
    Is(Got),
    /// It depends on its configuration. Only shown.
    Any,
}
pub use Got::{Done, Refused, Said};
pub use OpTee::{Any, Is, Same};

/// Compares. For OP-TEE, the differences from Verusty are shown.
pub fn judge(name: &dyn Display, got: Got, verusty: Got, optee: OpTee) -> TestResult {
    let want = match optee {
        _ if VERUSTY => verusty,
        Same => verusty,
        Is(other) => other,
        Any => got,
    };
    if got != want {
        println!("nwtest: note {name}: {got}, expected: {want}");
        return Err(TestError::Failed);
    }
    if got != verusty {
        println!("nwtest: note OP-TEE differs, {name}: {got}, Verusty: {verusty}");
    }
    Ok(())
}

/// One hostile message, and then good ones that have to work.
pub fn case(
    name: &dyn Display,
    way: Way,
    at: u64,
    m: &Message,
    verusty: Got,
    optee: OpTee,
) -> TestResult {
    judge(name, put_and_send(way, at, m), verusty, optee)?;
    good_calls()
}

/// The TA that lists the devices, 7011a688-ddde-4053-a5a9-7b3c4ddf13b8.
pub const DEVICE_PTA: [u8; 16] = [
    0x70, 0x11, 0xa6, 0x88, 0xdd, 0xde, 0x40, 0x53, 0xa5, 0xa9, 0x7b, 0x3c, 0x4d, 0xdf, 0x13, 0xb8,
];
/// The test TA of Verusty, bd109f21-175f-439b-a758-04ff04d4a284, see docs/TA.md.
pub const TEST_TA: [u8; 16] = [
    0xbd, 0x10, 0x9f, 0x21, 0x17, 0x5f, 0x43, 0x9b, 0xa7, 0x58, 0x04, 0xff, 0x04, 0xd4, 0xa2, 0x84,
];
pub const GOOD_COOKIE: u64 = 0x600d_c001_0000_0001;

pub fn close(session: u32) -> TestResult {
    // A TA is only entered with room for a request, see `Way`.
    let way = if STAGE2 { Way::RpcArg } else { Way::Arg };
    judge(
        &"close a session",
        put_and_send(way, GOOD, &Message::close(session)),
        Done(SUCCESS),
        Same,
    )
}

/// Opens a session with the device PTA and closes it again, if there is a PTA. At stage 2 the same with the test TA.
pub fn good_open(way: Way) -> TestResult {
    if STAGE2 {
        let got = put_and_send(Way::RpcArg, GOOD, &Message::open(TEST_TA));
        judge(&"open the test TA", got, Said(SUCCESS), Same)?;
        return close(read32(GOOD + 8));
    }
    let got = put_and_send(way, GOOD, &Message::open(DEVICE_PTA));
    if STAGE1 {
        return judge(&"open the device PTA", got, Done(ITEM_NOT_FOUND), Same);
    }
    judge(&"open the device PTA", got, Done(SUCCESS), Same)?;
    close(read32(GOOD + 8))
}

/// Opens a session, and registers a page, uses it for a message and gives it back.
pub fn good_calls() -> TestResult {
    good_open(Way::Arg)?;
    if FFA {
        ffa::register(GOOD_COOKIE, 0, PAGE, pages(GOOD_DATA, 1))?;
    } else {
        put_list(GOOD_LIST, pages(GOOD_DATA, 1));
        let register = Message::register(GOOD_LIST, PAGE, GOOD_COOKIE);
        let got = put_and_send(Way::RpcArg, GOOD, &register);
        judge(&"good registration", got, Done(SUCCESS), Same)?;
    }
    // There is no such session, but the answer shows that the message was read there.
    let way = Way::Registered(GOOD_COOKIE, 64);
    let got = put_and_send(way, GOOD_DATA + 64, &Message::new(CMD_CLOSE, &[]));
    judge(&"good registered message", got, Done(ITEM_NOT_FOUND), Same)?;
    unregister(GOOD_COOKIE)
}

pub fn unregister(cookie: u64) -> TestResult {
    if FFA {
        let w = ffa::take_back(cookie);
        check!(w == ffa::done(), "take memory back: {w:x?}");
        return Ok(());
    }
    let got = put_and_send(Way::Arg, GOOD, &Message::unregister(cookie));
    judge(&"good unregistration", got, Done(SUCCESS), Same)
}

/// Unregisters a cookie until BL32 no longer knows it. Returns how often that worked.
pub fn forget(cookie: u64) -> u32 {
    let mut times = 0;
    while put_and_send(Way::Arg, GOOD, &Message::unregister(cookie)) == Done(SUCCESS) {
        times += 1;
    }
    times
}
