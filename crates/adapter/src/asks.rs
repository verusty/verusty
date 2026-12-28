//! What a message asks of a TA. Pure, as `message`: it sees only our private copy, and what is registered.
#[cfg(verus_only)]
use crate::config::*;
use crate::message::*;
use crate::outcome::Known;
#[cfg(verus_only)]
use crate::outcome::*;
use crate::registry::*;
use crate::smc::*;
use verusty_calls::calls::{Param, Request, PARAMS};
use vstd::prelude::*;

verus! {

pub const TEE_ERROR_SECURITY: u32 = 0xffff_000f;

pub ghost enum Asked {
    Answer { ret: u32 },
    Call { request: Request, pages: Seq<Seq<u64>> },
}

/// By FF-A a handle of all ones is NULL.
pub const NO_MEMORY: u64 = 0xffff_ffff_ffff_ffff;

/// By FF-A a buffer begins at the sum of 48 bits, the offset in the memory of the client, and 16 bits, where that begins in
/// its first page.
pub open spec fn split_offset(w: u64) -> int {
    w % 0x1_0000_0000_0000 + w / 0x1_0000_0000_0000
}

/// Parameter `i` of a message, from its four words. The error, if there is one.
pub open spec fn param_of(k: Known, w: Seq<u64>) -> Result<Param, u32> {
    let kind = w[0] % 0x100;
    let (input, output) = (kind % 2 == 1, kind / 2 % 2 == 1);
    if kind == 0 {
        Ok(Param::None)
    } else if kind < 4 {
        Ok(Param::Value { a: w[1], b: w[2], input, output })
    } else if kind < 8 && k.ffa && w[3] == NO_MEMORY {
        Ok(Param::Null { input, output })
    } else if kind < 8 {
        let at = if k.ffa { split_offset(w[1]) } else { w[1] as int };
        match named(k.all, w[3]) {
            // By FF-A the manager was asked before. Linux's driver names only what it has shared, so there was no room.
            None => Err(if k.ffa { TEE_ERROR_OUT_OF_MEMORY } else { TEE_ERROR_BAD_PARAMETERS }),
            Some(o) => {
                let m = k.all[o]->0;
                if at + w[2] > m.size {
                    Err(TEE_ERROR_SECURITY)
                } else {
                    Ok(Param::Memory { obj: o as usize, offset: (m.offset + at) as u64, size: w[2], input, output })
                }
            },
        }
    } else if !k.ffa && w[1] == 0 {
        // NULL, whatever the size says.
        Ok(Param::Null { input, output })
    } else {
        // An address without a registration. We offer no reserved memory, so the driver does not send this.
        Err(TEE_ERROR_BAD_PARAMETERS)
    }
}

/// The parameters of the TA begin at parameter `skip` of the message. Those that are not there are `None`.
pub open spec fn param_at(k: Known, w: Seq<u64>, skip: int, i: int) -> Result<Param, u32> {
    if skip + i < high(w[3]) { param_of(k, w.subrange(4 + 4 * (skip + i), 8 + 4 * (skip + i))) } else { Ok(Param::None) }
}

/// The first parameter that is wrong decides.
pub open spec fn wrong_param(k: Known, w: Seq<u64>, skip: int) -> Option<u32> {
    if param_at(k, w, skip, 0) is Err {
        Some(param_at(k, w, skip, 0)->Err_0)
    } else if param_at(k, w, skip, 1) is Err {
        Some(param_at(k, w, skip, 1)->Err_0)
    } else if param_at(k, w, skip, 2) is Err {
        Some(param_at(k, w, skip, 2)->Err_0)
    } else if param_at(k, w, skip, 3) is Err {
        Some(param_at(k, w, skip, 3)->Err_0)
    } else {
        None
    }
}

pub open spec fn params_of(k: Known, w: Seq<u64>, skip: int, p: [Param; PARAMS]) -> bool {
    forall|i: int| 0 <= i < PARAMS ==> #[trigger] p@[i] == param_at(k, w, skip, i)->Ok_0
}

pub open spec fn pages_of(k: Known, q: Request) -> Seq<Seq<u64>> {
    Seq::new(PARAMS as nat, |i: int| match q.param(i) {
        Param::Memory { obj, .. } => k.all[obj as int]->0.pages,
        _ => Seq::empty(),
    })
}

/// How many parameters at the start of a message are not for the TA.
pub open spec fn skipped(w: Seq<u64>) -> int {
    if low(w[0]) == CMD_OPEN_SESSION { 2 } else { 0 }
}

/// The number of parameters and their types make sense for the command.
pub open spec fn form_is_good(w: Seq<u64>) -> bool {
    let (cmd, n) = (low(w[0]), high(w[3]));
    if cmd == CMD_OPEN_SESSION {
        open_is_good(w, n)
    } else if cmd == CMD_INVOKE_COMMAND {
        n <= PARAMS && forall|i: int| 0 <= i < n ==> attr_is_valid(#[trigger] w[4 + 4 * i])
    } else {
        n == 0
    }
}

/// `w` is the copy of a message with one of these three commands, whose size was checked, see `message::request`.
pub open spec fn asks(k: Known, w: Seq<u64>, r: Asked) -> bool {
    let cmd = low(w[0]);
    let skip = skipped(w);
    if !form_is_good(w) {
        r == Asked::Answer { ret: TEE_ERROR_BAD_PARAMETERS }
    } else if wrong_param(k, w, skip) is Some {
        r == Asked::Answer { ret: wrong_param(k, w, skip)->0 }
    } else {
        r matches Asked::Call { request, pages } && pages == pages_of(k, request) && match request {
            Request::Open { uuid, params } => cmd == CMD_OPEN_SESSION && uuid@ == w.subrange(5, 7) && params_of(k, w, skip, params),
            Request::Invoke { session, command, params } => cmd == CMD_INVOKE_COMMAND && session == low(w[1]) && command == high(w[0]) && params_of(
                k, w, skip, params),
            Request::Close { session } => cmd == CMD_CLOSE_SESSION && session == low(w[1]),
        }
    }
}

/// The buffer lies in registered memory.
pub open spec fn param_is_inside(k: Known, p: Param) -> bool {
    p matches Param::Memory { obj, offset, size, .. } ==> obj < MEMORIES && (k.all[obj as int] matches Some(m) && offset + size
        <= m.pages.len() * PAGE)
}

/// `attr_is_valid` for the code.
fn is_valid_attr(attr: u64) -> (r: bool)
    ensures
        r == attr_is_valid(attr),
{
    let kind = attr % 0x100;
    kind <= 11 && kind != 4 && kind != 8 && (attr / 0x100) % 2 == 0
}

/// The types of parameters `from` to `n`.
fn are_valid_attrs(words: &[u64; COPY_WORDS], from: usize, n: usize) -> (r: bool)
    requires
        from <= n <= USED_PARAMS,
    ensures
        r == forall|i: int| from <= i < n ==> attr_is_valid(#[trigger] words@[4 + 4 * i]),
{
    let mut i = from;
    while i < n
        invariant
            from <= i <= n <= USED_PARAMS,
            forall|k: int| from <= k < i ==> attr_is_valid(#[trigger] words@[4 + 4 * k]),
        decreases n - i,
    {
        if !is_valid_attr(words[HEADER_WORDS + PARAM_WORDS * i]) {
            assert(!attr_is_valid(words@[4 + 4 * (i as int)]));
            return false;
        }
        i += 1;
    }
    true
}

fn is_good_form(words: &[u64; COPY_WORDS]) -> (r: bool)
    requires
        ({
            let cmd = low(words@[0]);
            cmd == CMD_OPEN_SESSION || cmd == CMD_INVOKE_COMMAND || cmd == CMD_CLOSE_SESSION
        }),
    ensures
        r == form_is_good(words@),
{
    let cmd = low_half(words[0]);
    let n = high_half(words[3]);
    if cmd == CMD_OPEN_SESSION {
        let login = words[11];
        let login_is_good = login <= 2 || login >= 4 && login <= 6 || login == 0x8000_0000;
        n >= 2 && n <= USED_PARAMS && words[4] == ATTR_SESSION && words[8] == ATTR_SESSION && login_is_good && are_valid_attrs(words, 2, n as usize)
    } else if cmd == CMD_INVOKE_COMMAND {
        n <= PARAMS as u32 && are_valid_attrs(words, 0, n as usize)
    } else {
        n == 0
    }
}

/// `param_at` for the code.
fn read_param(registry: &Registry, ffa: bool, k: Ghost<Known>, words: &[u64; COPY_WORDS], skip: usize, i: usize) -> (r: Result<Param, u32>)
    requires
        registry.wf(),
        k@.all == registry@,
        k@.ffa == ffa,
        k@.sound(),
        skip <= 2,
        i < PARAMS,
        high(words@[3]) <= skip + PARAMS,
        skip + i < high(words@[3]) ==> attr_is_valid(words@[4 + 4 * (skip + i)]),
    ensures
        r == param_at(k@, words@, skip as int, i as int),
        r matches Ok(p) ==> param_is_inside(k@, p),
{
    if skip + i >= high_half(words[3]) as usize {
        return Ok(Param::None);
    }
    let at = HEADER_WORDS + PARAM_WORDS * (skip + i);
    let ghost w = words@.subrange(at as int, at + 4);
    let (attr, a, b, c) = (words[at], words[at + 1], words[at + 2], words[at + 3]);
    assert(w[0] == attr && w[1] == a && w[2] == b && w[3] == c);
    let kind = attr % 0x100;
    let (input, output) = (kind % 2 == 1, kind / 2 % 2 == 1);
    if kind == 0 {
        return Ok(Param::None);
    }
    if kind < 4 {
        return Ok(Param::Value { a, b, input, output });
    }
    if kind >= 8 {
        return if !ffa && a == 0 { Ok(Param::Null { input, output }) } else { Err(TEE_ERROR_BAD_PARAMETERS) };
    }
    if ffa && c == NO_MEMORY {
        return Ok(Param::Null { input, output });
    }
    let a = if ffa { a % 0x1_0000_0000_0000 + a / 0x1_0000_0000_0000 } else { a };
    match registry.find(c) {
        None => {
            assert(forall|o: int| !has_cookie(k@.all, o, c));
            Err(if ffa { TEE_ERROR_OUT_OF_MEMORY } else { TEE_ERROR_BAD_PARAMETERS })
        },
        Some((obj, _)) => {
            proof {
                cookie_names_one(k@.all, obj as int, c);
            }
            let (_, offset, size) = registry.about(obj);
            if a > size || b > size - a {
                return Err(TEE_ERROR_SECURITY);
            }
            proof {
                let m = k@.all[obj as int]->0;
                assert(m.complete());
                assert(m.offset + m.size <= page_count(m.offset, m.size) * PAGE);
            }
            Ok(Param::Memory { obj, offset: offset + a, size: b, input, output })
        },
    }
}

/// `asks` for the code. `w` is the part of `words` that was copied.
pub fn read_asked(registry: &Registry, ffa: bool, k: Ghost<Known>, words: &[u64; COPY_WORDS], w: Ghost<Seq<u64>>) -> (r: Result<Request, u32>)
    requires
        registry.wf(),
        k@.all == registry@,
        k@.ffa == ffa,
        k@.sound(),
        ({
            let cmd = low(w@[0]);
            cmd == CMD_OPEN_SESSION || cmd == CMD_INVOKE_COMMAND || cmd == CMD_CLOSE_SESSION
        }),
        4 <= w@.len() <= COPY_WORDS,
        w@ == words@.take(w@.len() as int),
        high(w@[3]) <= USED_PARAMS ==> 4 + 4 * high(w@[3]) <= w@.len(),
    ensures
        match r {
            Ok(q) => asks(k@, w@, Asked::Call { request: q, pages: pages_of(k@, q) }) && form_is_good(w@) && forall|i: int|
                0 <= i < PARAMS ==> param_is_inside(k@, #[trigger] q.param(i)),
            Err(ret) => asks(k@, w@, Asked::Answer { ret }),
        },
{
    hide(param_of);
    proof {
        only_copied_words_ask(k@, words@, w@);
    }
    if !is_good_form(words) {
        return Err(TEE_ERROR_BAD_PARAMETERS);
    }
    let cmd = low_half(words[0]);
    let skip = if cmd == CMD_OPEN_SESSION { 2 } else { 0 };
    let p0 = match read_param(registry, ffa, k, words, skip, 0) {
        Ok(p) => p,
        Err(ret) => return Err(ret),
    };
    let p1 = match read_param(registry, ffa, k, words, skip, 1) {
        Ok(p) => p,
        Err(ret) => return Err(ret),
    };
    let p2 = match read_param(registry, ffa, k, words, skip, 2) {
        Ok(p) => p,
        Err(ret) => return Err(ret),
    };
    let p3 = match read_param(registry, ffa, k, words, skip, 3) {
        Ok(p) => p,
        Err(ret) => return Err(ret),
    };
    let params = [p0, p1, p2, p3];
    let q = if cmd == CMD_OPEN_SESSION {
        let uuid = [words[5], words[6]];
        assert(uuid@ =~= w@.subrange(5, 7));
        Request::Open { uuid, params }
    } else if cmd == CMD_INVOKE_COMMAND {
        Request::Invoke { session: low_half(words[1]), command: high_half(words[0]), params }
    } else {
        Request::Close { session: low_half(words[1]) }
    };
    Ok(q)
}

/// What was not copied changes nothing, whatever is left there from an older message.
proof fn only_copied_words_ask(k: Known, a: Seq<u64>, w: Seq<u64>)
    requires
        4 <= w.len() <= a.len(),
        w == a.take(w.len() as int),
        high(w[3]) <= USED_PARAMS ==> 4 + 4 * high(w[3]) <= w.len(),
    ensures
        form_is_good(a) == form_is_good(w),
        skipped(a) == skipped(w),
        form_is_good(w) ==> forall|i: int| 0 <= i < PARAMS ==> #[trigger] param_at(k, a, skipped(w), i) == param_at(k, w, skipped(w), i),
{
    let n = high(w[3]);
    assert(a[0] == w[0] && a[3] == w[3]);
    if n <= USED_PARAMS {
        assert forall|i: int| 0 <= i < n implies #[trigger] a[4 + 4 * i] == w[4 + 4 * i] by {}
        if low(w[0]) == CMD_OPEN_SESSION && 2 <= n {
            assert(a[4] == w[4] && a[8] == w[8] && a[11] == w[11]);
        }
        assert forall|i: int| form_is_good(w) && 0 <= i < PARAMS implies #[trigger] param_at(k, a, skipped(w), i) == param_at(k, w, skipped(w), i) by {
            let j = skipped(w) + i;
            if j < n {
                assert(a.subrange(4 + 4 * j, 8 + 4 * j) =~= w.subrange(4 + 4 * j, 8 + 4 * j));
            }
        }
    }
}

} // verus!
