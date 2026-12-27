//! What a message from Linux asks for. Pure: it sees only our private copy.
//!
//! A message is a header of 32 bytes and up to 127 parameters of 32 bytes, all little endian. In words
//! of 64 bits: 0 cmd and func, 1 session and cancel_id, 2 pad and ret, 3 ret_origin and num_params, the
//! first of each pair in the low half. Then for each parameter 0 attr, 1 to 3 three values.
use crate::config::*;
#[cfg(verus_only)]
use crate::registry::{good_range, page_count};
use crate::smc::*;
use vstd::prelude::*;

verus! {

pub const HEADER_WORDS: usize = 4;
pub const PARAM_WORDS: usize = 4;
/// Together they fill one page.
pub const MAX_PARAMS: u32 = 127;
/// Two that describe the session, and four for the TA. No command that we know has more.
pub const USED_PARAMS: u32 = 6;
/// We copy no more than this: the header and the parameters that can matter.
pub const COPY_WORDS: usize = 28;
/// Parameters of the RPC message that follows a message. Its content is not looked at in stage 1.
pub const RPC_PARAMS: u32 = 4;
/// The answer: words 1 to 3 of the header.
pub const ANSWER_WORDS: usize = 3;

pub const CMD_OPEN_SESSION: u32 = 0;
pub const CMD_INVOKE_COMMAND: u32 = 1;
pub const CMD_CLOSE_SESSION: u32 = 2;
pub const CMD_CANCEL: u32 = 3;
pub const CMD_REGISTER_SHM: u32 = 4;
pub const CMD_UNREGISTER_SHM: u32 = 5;

/// A value from Linux, marked as describing the session.
pub const ATTR_SESSION: u64 = 0x101;
/// Registered memory, input.
pub const ATTR_RMEM_INPUT: u64 = 0x5;
/// Memory given by a list of pages, output. The only form in which memory is registered.
pub const ATTR_PAGE_LIST: u64 = 0x20a;

/// More than this never fits into the registry.
const MAX_BYTES: u64 = POOL_PAGES as u64 * PAGE;

pub const TEE_SUCCESS: u32 = 0;
pub const TEE_ERROR_BAD_PARAMETERS: u32 = 0xffff_0006;
pub const TEE_ERROR_ITEM_NOT_FOUND: u32 = 0xffff_0008;
pub const TEE_ERROR_OUT_OF_MEMORY: u32 = 0xffff_000c;
pub const TEE_ORIGIN_TEE: u32 = 3;

#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Request {
    /// The SMC returns this code, and nothing is written.
    Refuse { code: u32 },
    /// Nothing to do but to answer. The SMC returns OK.
    Answer { ret: u32 },
    /// `list` is the address of the first page of the list, not checked yet but for its alignment.
    Register { cookie: u64, list: u64, offset: u64, size: u64 },
    Unregister { cookie: u64 },
}

/// Bytes of a message with `n` parameters.
pub open spec fn message_size(n: u32) -> int {
    32 + 32 * n
}

/// The kinds of login that Linux can claim. We cannot check the claim.
pub open spec fn login_exists(login: u64) -> bool {
    login == 0 || login == 1 || login == 2 || 4 <= login <= 6 || login == 0x8000_0000
}

/// None, value, registered memory or an address, each in, out or both, and not marked for the session.
pub open spec fn attr_is_valid(attr: u64) -> bool {
    let kind = attr % 0x100;
    kind <= 11 && kind != 4 && kind != 8 && (attr / 0x100) % 2 == 0
}

/// There are no TAs, so the UUID does not matter. Nor do we look at the memory in the parameters.
pub open spec fn open_result(words: Seq<u64>, n: u32) -> u32 {
    if 2 <= n <= USED_PARAMS && words[4] == ATTR_SESSION && words[8] == ATTR_SESSION && login_exists(words[11])
        && forall|i: int| 2 <= i < n ==> attr_is_valid(#[trigger] words[4 + 4 * i]) {
        TEE_ERROR_ITEM_NOT_FOUND
    } else {
        TEE_ERROR_BAD_PARAMETERS
    }
}

pub open spec fn register_request(words: Seq<u64>, n: u32) -> Request {
    let offset = words[5] % PAGE;
    let (size, cookie) = (words[6], words[7]);
    if n != 1 || words[4] != ATTR_PAGE_LIST || size == 0 || cookie == 0 {
        Request::Answer { ret: TEE_ERROR_BAD_PARAMETERS }
    } else if page_count(offset, size) > POOL_PAGES {
        Request::Answer { ret: TEE_ERROR_OUT_OF_MEMORY }
    } else {
        Request::Register { cookie, list: (words[5] - offset) as u64, offset, size }
    }
}

/// What the message asks for. `words` begins with our copy. `room` is the number of bytes from the start
/// of the message to the end of the memory that we may use. `rpc`: a second message has to follow.
pub open spec fn request(words: Seq<u64>, room: int, rpc: bool) -> Request {
    let cmd = low(words[0]);
    let n = high(words[3]);
    if n > MAX_PARAMS || message_size(n) + (if rpc { message_size(RPC_PARAMS) } else { 0 }) > room {
        Request::Refuse { code: RETURN_EBADADDR }
    } else if cmd == CMD_OPEN_SESSION {
        Request::Answer { ret: open_result(words, n) }
    } else if cmd == CMD_CLOSE_SESSION {
        Request::Answer { ret: if n == 0 { TEE_ERROR_ITEM_NOT_FOUND } else { TEE_ERROR_BAD_PARAMETERS } }
    } else if cmd == CMD_INVOKE_COMMAND || cmd == CMD_CANCEL {
        // No session exists.
        Request::Answer { ret: TEE_ERROR_BAD_PARAMETERS }
    } else if cmd == CMD_REGISTER_SHM {
        register_request(words, n)
    } else if cmd == CMD_UNREGISTER_SHM {
        if n == 1 && words[4] == ATTR_RMEM_INPUT {
            Request::Unregister { cookie: words[7] }
        } else {
            Request::Answer { ret: TEE_ERROR_BAD_PARAMETERS }
        }
    } else {
        Request::Refuse { code: RETURN_EBADCMD }
    }
}

/// How many words to copy when `room` bytes are there.
pub open spec fn copy_words(room: int) -> int {
    if room / 8 < COPY_WORDS { room / 8 } else { COPY_WORDS as int }
}

/// `attr_is_valid` for the code.
fn is_valid_attr(attr: u64) -> (r: bool)
    ensures
        r == attr_is_valid(attr),
{
    let kind = attr % 0x100;
    kind <= 11 && kind != 4 && kind != 8 && (attr / 0x100) % 2 == 0
}

fn check_open(words: &[u64; PAGE_WORDS], n: u32) -> (r: u32)
    ensures
        r == open_result(words@, n),
{
    if n < 2 || n > USED_PARAMS || words[4] != ATTR_SESSION || words[8] != ATTR_SESSION {
        return TEE_ERROR_BAD_PARAMETERS;
    }
    let login = words[11];
    if !(login <= 2 || login >= 4 && login <= 6 || login == 0x8000_0000) {
        return TEE_ERROR_BAD_PARAMETERS;
    }
    let mut i: usize = 2;
    while i < n as usize
        invariant
            2 <= i <= n <= USED_PARAMS,
            forall|k: int| 2 <= k < i ==> attr_is_valid(#[trigger] words@[4 + 4 * k]),
        decreases n - i,
    {
        if !is_valid_attr(words[HEADER_WORDS + PARAM_WORDS * i]) {
            assert(!attr_is_valid(words@[4 + 4 * (i as int)]));
            return TEE_ERROR_BAD_PARAMETERS;
        }
        i += 1;
    }
    TEE_ERROR_ITEM_NOT_FOUND
}

fn check_register(words: &[u64; PAGE_WORDS], n: u32) -> (r: Request)
    ensures
        r == register_request(words@, n),
{
    let offset = words[5] % PAGE;
    let (size, cookie) = (words[6], words[7]);
    if n != 1 || words[4] != ATTR_PAGE_LIST || size == 0 || cookie == 0 {
        Request::Answer { ret: TEE_ERROR_BAD_PARAMETERS }
    } else if size > MAX_BYTES || offset + size > MAX_BYTES {
        // The first test keeps the sum of the second from running over.
        Request::Answer { ret: TEE_ERROR_OUT_OF_MEMORY }
    } else {
        Request::Register { cookie, list: words[5] - offset, offset, size }
    }
}

/// `request` for the code. `words` may be anything.
pub fn read_message(words: &[u64; PAGE_WORDS], room: usize, rpc: bool) -> (r: Request)
    requires
        32 <= room <= PAGE,
    ensures
        r == request(words@, room as int, rpc),
{
    let cmd = low_half(words[0]);
    let n = high_half(words[3]);
    if n > MAX_PARAMS {
        return Request::Refuse { code: RETURN_EBADADDR };
    }
    let second = if rpc { 32 + 32 * RPC_PARAMS } else { 0 };
    if (32 + 32 * n + second) as usize > room {
        return Request::Refuse { code: RETURN_EBADADDR };
    }
    if cmd == CMD_OPEN_SESSION {
        Request::Answer { ret: check_open(words, n) }
    } else if cmd == CMD_CLOSE_SESSION {
        Request::Answer { ret: if n == 0 { TEE_ERROR_ITEM_NOT_FOUND } else { TEE_ERROR_BAD_PARAMETERS } }
    } else if cmd == CMD_INVOKE_COMMAND || cmd == CMD_CANCEL {
        Request::Answer { ret: TEE_ERROR_BAD_PARAMETERS }
    } else if cmd == CMD_REGISTER_SHM {
        check_register(words, n)
    } else if cmd == CMD_UNREGISTER_SHM {
        if n == 1 && words[4] == ATTR_RMEM_INPUT {
            Request::Unregister { cookie: words[7] }
        } else {
            Request::Answer { ret: TEE_ERROR_BAD_PARAMETERS }
        }
    } else {
        Request::Refuse { code: RETURN_EBADCMD }
    }
}

/// `answer_words` for the code.
pub fn answer(header: &[u64; HEADER_WORDS], ret: u32) -> (r: [u64; ANSWER_WORDS])
    ensures
        r@ == answer_words(header@, ret),
{
    let session = if low_half(header[0]) == CMD_OPEN_SESSION { 0 } else { low_half(header[1]) };
    let r = [
        join(session, high_half(header[1])),
        join(low_half(header[2]), ret),
        join(TEE_ORIGIN_TEE, high_half(header[3])),
    ];
    assert(r@ =~= answer_words(header@, ret));
    r
}

/// `pair` for the code.
pub fn join(low: u32, high: u32) -> (r: u64)
    ensures
        r == pair(low, high),
{
    low as u64 + high as u64 * 0x1_0000_0000
}

/// The words that go back to Linux, for the header that we copied. `cancel_id`, `pad` and `num_params`
/// return as they came, and `session` too, unless a session was to be opened.
pub open spec fn answer_words(header: Seq<u64>, ret: u32) -> Seq<u64> {
    let session = if low(header[0]) == CMD_OPEN_SESSION { 0 } else { low(header[1]) };
    seq![
        pair(session, high(header[1])),
        pair(low(header[2]), ret),
        pair(TEE_ORIGIN_TEE, high(header[3])),
    ]
}

pub open spec fn pair(low: u32, high: u32) -> u64 {
    (low + high * 0x1_0000_0000) as u64
}

/// Words that we did not copy, and that may be left over from an older message, change nothing.
pub proof fn only_the_copy_counts(a: Seq<u64>, b: Seq<u64>, room: int, rpc: bool)
    requires
        32 <= room,
        forall|i: int| 0 <= i < copy_words(room) ==> a[i] == b[i],
    ensures
        request(a, room, rpc) == request(b, room, rpc),
{
    let n = high(a[3]);
    if n <= MAX_PARAMS && message_size(n) <= room {
        assert(n <= USED_PARAMS ==> 4 + 4 * n <= copy_words(room));
        if n <= USED_PARAMS {
            assert(forall|i: int| 0 <= i < n ==> #[trigger] a[4 + 4 * i] == b[4 + 4 * i]);
        }
    }
}

/// Whatever Linux writes, no answer says that a session is open.
pub proof fn no_session_opens(words: Seq<u64>, room: int, rpc: bool)
    requires
        low(words[0]) == CMD_OPEN_SESSION,
    ensures
        match request(words, room, rpc) {
            Request::Refuse { code } => code == RETURN_EBADADDR,
            Request::Answer { ret } => ret == TEE_ERROR_ITEM_NOT_FOUND || ret == TEE_ERROR_BAD_PARAMETERS,
            _ => false,
        },
{
}

/// The message with which Linux opens a session without parameters, as for the list of devices.
pub proof fn well_formed_open_is_not_found(words: Seq<u64>, room: int, rpc: bool)
    requires
        low(words[0]) == CMD_OPEN_SESSION,
        high(words[3]) == 2,
        words[4] == ATTR_SESSION,
        words[8] == ATTR_SESSION,
        words[11] == 0,
        room >= 256,
    ensures
        request(words, room, rpc) == (Request::Answer { ret: TEE_ERROR_ITEM_NOT_FOUND }),
{
}

/// The message with which the driver of Linux registers memory, written with the numbers of the interface: command 4, one
/// parameter, a list of pages that is not contiguous (0x20a). `list` and `offset` share a word.
pub proof fn linux_registration_is_read(words: Seq<u64>, room: int, rpc: bool)
    requires
        low(words[0]) == 4,
        high(words[3]) == 1,
        words[4] == 0x20a,
        words[6] > 0,
        words[7] != 0,
        page_count((words[5] % 4096) as u64, words[6]) <= 16384,
        room >= 224,
    ensures
        request(words, room, rpc) == (Request::Register {
            cookie: words[7],
            list: (words[5] - words[5] % 4096) as u64,
            offset: words[5] % 4096,
            size: words[6],
        }),
{
}

/// The same for the end of a registration: command 5, one parameter, registered memory (5).
pub proof fn linux_unregistration_is_read(words: Seq<u64>, room: int, rpc: bool)
    requires
        low(words[0]) == 5,
        high(words[3]) == 1,
        words[4] == 5,
        room >= 224,
    ensures
        request(words, room, rpc) == (Request::Unregister { cookie: words[7] }),
{
}

/// The registry can take what `request` lets through.
pub proof fn registration_is_bounded(words: Seq<u64>, room: int, rpc: bool)
    ensures
        request(words, room, rpc) matches Request::Register { cookie, list, offset, size } ==> {
            &&& cookie != 0
            &&& list % PAGE == 0
            &&& good_range(offset, size)
        },
{
}

} // verus!
