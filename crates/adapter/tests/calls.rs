//! Whole calls on the host, with normal memory that is only an array. The proofs cover more, but they are
//! about the source. These run what the compiler made of it.
use verusty_adapter::config::*;
use verusty_adapter::machine::{Adapter, Glue};
use verusty_adapter::message::*;
use verusty_adapter::ram::{RamMap, Range};
use verusty_adapter::smc::*;
use verusty_adapter::window::{Window, ADDRESS, NON_SECURE, READ_ONLY, VALID};

const SECURE: Range = Range {
    start: 0x0e00_0000,
    end: 0x0f00_0000,
};
const RAM_START: u64 = 0x4000_0000;
const RAM_PAGES: usize = 40;
/// Any page will do: the fake memory has no secure side.
const LEAF_AT: u64 = 0x0e10_0000;
const OK: [u32; 4] = [RETURN_OK, 0, 0, 0];

type Page = [u64; PAGE_WORDS];

/// Normal memory, and Linux on another core.
struct Fake {
    memory: Vec<Page>,
    /// The entry that the hardware uses: the one that the last `sync` saw.
    remembered: u64,
    /// Page, offset and number of words.
    reads: Vec<(u64, usize, usize)>,
    writes: Vec<(u64, usize, usize)>,
    /// Runs after each read, with the number of the page, as if Linux wrote just then.
    after_read: fn(&mut Vec<Page>, usize),
}

impl Fake {
    fn new() -> Self {
        Fake {
            memory: vec![[0; PAGE_WORDS]; RAM_PAGES],
            remembered: 0,
            reads: vec![],
            writes: vec![],
            after_read: |_, _| {},
        }
    }

    fn entry(&mut self, window: &Window) -> u64 {
        let e = self.remembered;
        assert_eq!(e, window.leaf()[0]);
        assert!(e & VALID != 0 && e & NON_SECURE != 0);
        e
    }

    fn page(&mut self, address: u64) -> &mut Page {
        &mut self.memory[((address - RAM_START) / PAGE) as usize]
    }
}

impl Glue for Fake {
    fn sync(&mut self, window: &Window) {
        let e = window.leaf()[0];
        // Between two pages the hardware has to see that there is none.
        assert!(e & VALID == 0 || self.remembered & VALID == 0);
        self.remembered = e;
    }

    fn read(&mut self, window: &Window, offset: usize, words: usize, into: &mut Page) {
        let page = self.entry(window) & ADDRESS;
        self.reads.push((page, offset, words));
        into[..words].copy_from_slice(&self.page(page)[offset / 8..][..words]);
        (self.after_read)(&mut self.memory, ((page - RAM_START) / PAGE) as usize);
    }

    fn write(&mut self, window: &Window, offset: usize, words: usize, from: &Page) {
        let e = self.entry(window);
        assert_eq!(e & READ_ONLY, 0);
        self.writes.push((e & ADDRESS, offset, words));
        self.page(e & ADDRESS)[offset / 8..][..words].copy_from_slice(&from[..words]);
    }
}

struct Machine {
    adapter: Box<Adapter>,
    linux: Fake,
}

fn page(i: usize) -> u64 {
    RAM_START + i as u64 * PAGE
}

/// Where the tests put their message.
const MESSAGE: usize = 0;

impl Machine {
    fn new() -> Self {
        let mut map = RamMap::new(SECURE);
        assert!(map.add(RAM_START, RAM_PAGES as u64 * PAGE));
        let mut adapter = Box::new(Adapter::empty());
        assert!(adapter.start(map, LEAF_AT));
        Machine {
            adapter,
            linux: Fake::new(),
        }
    }

    /// One call. Whatever it was, no page may be left in the window.
    fn smc(&mut self, x: [u64; 8]) -> [u32; 4] {
        self.linux.reads.clear();
        self.linux.writes.clear();
        let r = self.adapter.call(1, x, &mut self.linux);
        assert_eq!(self.adapter.window().leaf(), &[0; PAGE_WORDS]);
        assert_eq!(self.linux.remembered, 0);
        r
    }

    fn call_at(&mut self, function: u32, address: u64) -> [u32; 4] {
        let (high, low) = (address >> 32, address & 0xffff_ffff);
        self.smc([function as u64, high, low, 0, 0, 0, 0, 0])
    }

    /// Sends a message, and returns `ret`.
    fn send(&mut self, message: &[u64]) -> u32 {
        self.linux.memory[MESSAGE] = [0x5555_5555_5555_5555; PAGE_WORDS];
        self.linux.memory[MESSAGE][..message.len()].copy_from_slice(message);
        assert_eq!(self.call_at(CALL_WITH_ARG, page(MESSAGE)), OK);
        let words = self.linux.memory[MESSAGE];
        assert_eq!(self.linux.writes, [(page(MESSAGE), 8, ANSWER_WORDS)]);
        assert_eq!(words[0], message[0]);
        assert_eq!(words[1] >> 32, message[1] >> 32);
        assert_eq!(words[2] as u32, message[2] as u32);
        assert_eq!(words[3], message[3] >> 32 << 32 | TEE_ORIGIN_TEE as u64);
        assert_eq!(words[4..message.len()], message[4..]);
        (words[2] >> 32) as u32
    }

    /// `list` is the address of the list and the offset.
    fn register(&mut self, cookie: u64, list: u64, size: u64) -> u32 {
        self.send(&message(
            CMD_REGISTER_SHM,
            &[[ATTR_PAGE_LIST, list, size, cookie]],
        ))
    }

    fn unregister(&mut self, cookie: u64) -> u32 {
        self.send(&message(
            CMD_UNREGISTER_SHM,
            &[[ATTR_RMEM_INPUT, 0, 0, cookie]],
        ))
    }
}

fn message(cmd: u32, params: &[[u64; 4]]) -> Vec<u64> {
    let mut m = vec![
        cmd as u64 | 0x77 << 32,
        0x1234 | 0x99 << 32,
        0x66,
        (params.len() as u64) << 32,
    ];
    m.extend(params.iter().flatten());
    m
}

fn open(params: &[[u64; 4]]) -> Vec<u64> {
    let mut all = vec![
        [
            ATTR_SESSION,
            0x5340_dede_88a6_1170,
            0xb813_df4d_3c7b_a9a5,
            0,
        ],
        [ATTR_SESSION, 0, 0, 0],
    ];
    all.extend(params);
    message(CMD_OPEN_SESSION, &all)
}

#[test]
fn nothing_is_known_before_start() {
    let mut adapter = Adapter::empty();
    let mut fake = Fake::new();
    for function in [CALL_WITH_ARG, RETURN_FROM_RPC, 0, u32::MAX] {
        let x = [function as u64, 0, RAM_START, 0, 0, 0, 0, 0];
        assert_eq!(
            adapter.call(0, x, &mut fake),
            [RETURN_UNKNOWN_FUNCTION, 0, 0, 0]
        );
    }
}

#[test]
fn starts_once_and_only_with_a_page() {
    let mut adapter = Adapter::empty();
    assert!(!adapter.start(RamMap::new(SECURE), LEAF_AT + 8));
    assert!(!adapter.start(RamMap::new(SECURE), 1 << 48));
    assert!(adapter.start(RamMap::new(SECURE), LEAF_AT));
    assert!(!adapter.start(RamMap::new(SECURE), LEAF_AT));
}

#[test]
fn fast_calls() {
    let ask = |function: u32, a1: u64| {
        fast_call([
            function as u64 | 0xdead_beef << 32,
            a1,
            u64::MAX,
            0,
            0,
            0,
            0,
            0,
        ])
    };
    assert_eq!(ask(CALLS_COUNT, 0), [13, 0, 0, 0]);
    assert_eq!(ask(CALLS_UID, 0), API_UID);
    assert_eq!(ask(CALLS_REVISION, 0), [2, 0, 0, 0]);
    assert_eq!(ask(GET_OS_UUID, 0), OS_UUID);
    assert_eq!(ask(GET_OS_REVISION, 0), [0, 1, 0, 0]);
    // The upper half of a register does not count.
    for a1 in [0, 1, 7 << 32] {
        assert_eq!(ask(EXCHANGE_CAPABILITIES, a1), [0, 0x44, 0, 4]);
    }
    for a1 in [2, 3, u64::MAX] {
        assert_eq!(ask(EXCHANGE_CAPABILITIES, a1)[0], RETURN_ENOTAVAIL);
    }
    assert_eq!(ask(DISABLE_SHM_CACHE, 0), [RETURN_ENOTAVAIL, 0, 0, 0]);
    assert_eq!(ask(ENABLE_SHM_CACHE, 0), OK);
    assert_eq!(ask(GET_THREAD_COUNT, 0), [0, 8, 0, 0]);
    for function in [
        0,
        0xb200_0002,
        0xb200_0007,
        0xb200_0010,
        CALL_WITH_ARG,
        u32::MAX,
    ] {
        assert_eq!(ask(function, 0), [RETURN_UNKNOWN_FUNCTION, 0, 0, 0]);
    }
}

#[test]
fn sessions_are_refused_in_good_form() {
    let mut m = Machine::new();
    assert_eq!(m.send(&open(&[])), TEE_ERROR_ITEM_NOT_FOUND);
    // No session has a number.
    assert_eq!(m.linux.memory[MESSAGE][1] as u32, 0);
    assert_eq!(m.linux.reads, [(page(MESSAGE), 0, COPY_WORDS)]);
    let good = [1, u64::MAX, u64::MAX, u64::MAX];
    assert_eq!(m.send(&open(&[good; 4])), TEE_ERROR_ITEM_NOT_FOUND);
    assert_eq!(m.send(&open(&[good; 5])), TEE_ERROR_BAD_PARAMETERS);
    for attr in [4, 8, 12, 0x101, 0xff, 0x1_01ff] {
        let params = [good, [attr, 0, 0, 0]];
        assert_eq!(m.send(&open(&params)), TEE_ERROR_BAD_PARAMETERS);
    }
    for (i, wrong) in [(4, 1), (8, 0x102), (11, 3), (11, 1 << 32), (11, u64::MAX)] {
        let mut bad = open(&[]);
        bad[i] = wrong;
        assert_eq!(m.send(&bad), TEE_ERROR_BAD_PARAMETERS);
    }
    assert_eq!(
        m.send(&message(CMD_OPEN_SESSION, &[])),
        TEE_ERROR_BAD_PARAMETERS
    );
    for (cmd, n, ret) in [
        (CMD_CLOSE_SESSION, 0, TEE_ERROR_ITEM_NOT_FOUND),
        (CMD_CLOSE_SESSION, 1, TEE_ERROR_BAD_PARAMETERS),
        (CMD_INVOKE_COMMAND, 0, TEE_ERROR_BAD_PARAMETERS),
        (CMD_INVOKE_COMMAND, 100, TEE_ERROR_BAD_PARAMETERS),
        (CMD_CANCEL, 0, TEE_ERROR_BAD_PARAMETERS),
    ] {
        assert_eq!(m.send(&message(cmd, &vec![[0; 4]; n])), ret);
        assert_eq!(m.linux.memory[MESSAGE][1] as u32, 0x1234);
    }
}

#[test]
fn bad_addresses_and_functions() {
    let mut m = Machine::new();
    let before = m.linux.memory.clone();
    for address in [
        0,
        SECURE.start,
        SECURE.end - PAGE,
        RAM_START - PAGE,
        RAM_START + 8,
        RAM_START + 1,
        page(RAM_PAGES),
        1 << 48,
        RAM_START + (1 << 48),
        u64::MAX,
        !0xfff,
    ] {
        for function in [CALL_WITH_ARG, CALL_WITH_RPC_ARG, CALL_WITH_REGD_ARG] {
            assert_eq!(m.call_at(function, address), [RETURN_EBADADDR, 0, 0, 0]);
        }
    }
    assert_eq!(m.call_at(RETURN_FROM_RPC, 0), [RETURN_ERESUME, 0, 0, 0]);
    for function in [
        0,
        0x3200_0000,
        0x3200_0005,
        0x3200_0014,
        CALLS_UID,
        u32::MAX,
    ] {
        assert_eq!(
            m.call_at(function, RAM_START),
            [RETURN_UNKNOWN_FUNCTION, 0, 0, 0]
        );
    }
    // A core that does not exist.
    let x = [CALL_WITH_ARG as u64, 0, RAM_START, 0, 0, 0, 0, 0];
    for core in [CORES, usize::MAX] {
        let r = m.adapter.call(core, x, &mut m.linux);
        assert_eq!(r, [RETURN_EBUSY, 0, 0, 0]);
    }
    assert!(m.linux.reads.is_empty() && m.linux.writes.is_empty() && m.linux.memory == before);
}

#[test]
fn malformed_headers() {
    let mut m = Machine::new();
    let mut try_one = |function, cmd: u64, n: u64| {
        m.linux.memory[MESSAGE] = [u64::MAX; PAGE_WORDS];
        m.linux.memory[MESSAGE][0] = cmd;
        m.linux.memory[MESSAGE][3] = n << 32;
        let before = m.linux.memory.clone();
        let r = m.call_at(function, page(MESSAGE));
        if r != OK {
            assert!(m.linux.writes.is_empty() && m.linux.memory == before);
        }
        r[0]
    };
    for n in [128, 129, 0x0800_0000, 0x7fff_ffff, 0xffff_ffff] {
        assert_eq!(try_one(CALL_WITH_ARG, 0, n), RETURN_EBADADDR);
    }
    assert_eq!(try_one(CALL_WITH_ARG, 1, 127), RETURN_OK);
    // The second message takes 160 bytes.
    assert_eq!(try_one(CALL_WITH_RPC_ARG, 1, 122), RETURN_OK);
    assert_eq!(try_one(CALL_WITH_RPC_ARG, 1, 123), RETURN_EBADADDR);
    for cmd in [6, 0x0f, 0xffff_ffff] {
        assert_eq!(try_one(CALL_WITH_ARG, cmd, 0), RETURN_EBADCMD);
    }
}

/// A list of `total` pages over the pages `nodes`, as the driver of Linux makes it. The pages repeat.
fn lay_list(m: &mut Machine, nodes: &[usize], total: usize) {
    for (n, node) in nodes.iter().enumerate() {
        for (i, word) in m.linux.memory[*node].iter_mut().enumerate() {
            // What lies after the last entry must not matter.
            let at = n * (PAGE_WORDS - 1) + i;
            *word = if at < total { page(20 + at % 20) } else { 3 };
        }
        m.linux.memory[*node][PAGE_WORDS - 1] = nodes.get(n + 1).map_or(5, |next| page(*next));
    }
}

#[test]
fn memory_is_registered_used_and_unregistered() {
    let mut m = Machine::new();
    lay_list(&mut m, &[1, 2, 3], 1200);
    let size = 1200 * PAGE - 0x100;
    assert_eq!(m.register(7, page(1) + 0x100, size), TEE_SUCCESS);
    let reads: Vec<u64> = m.linux.reads.iter().map(|r| r.0).collect();
    assert_eq!(reads, [page(MESSAGE), page(1), page(2), page(3)]);

    // A message at byte 0xf00 of this memory lies at the start of its second page.
    let send = |m: &mut Machine, cookie: u64, at: u64, words: &[u64]| {
        let place = 0x100 + at;
        let address = page(20 + (place / PAGE) as usize % 20);
        m.linux.page(address)[(place % PAGE / 8) as usize..][..words.len()].copy_from_slice(words);
        let r = m.smc([
            CALL_WITH_REGD_ARG as u64,
            cookie >> 32,
            cookie,
            at,
            0,
            0,
            0,
            0,
        ]);
        (
            r[0],
            m.linux.page(address)[(place % PAGE / 8) as usize + 2] >> 32,
        )
    };
    let not_found = TEE_ERROR_ITEM_NOT_FOUND as u64;
    assert_eq!(send(&mut m, 7, 0xf00, &open(&[])), (RETURN_OK, not_found));
    assert_eq!(m.linux.writes, [(page(21), 8, 3)]);
    let last = size - 0x200;
    assert_eq!(send(&mut m, 7, last, &open(&[])), (RETURN_OK, not_found));
    for at in [
        1,
        4,
        0xf04,
        0xee8,
        size - 8,
        size,
        size + 0x1000,
        0xffff_ffff,
    ] {
        let x = [CALL_WITH_REGD_ARG as u64, 0, 7, at, 0, 0, 0, 0];
        assert_eq!(m.smc(x), [RETURN_EBADADDR, 0, 0, 0], "offset {at:#x}");
        assert!(m.linux.reads.is_empty());
    }
    // Two parameters and the second message need 256 bytes, but only 0xf8 are left in the page.
    let x = [CALL_WITH_REGD_ARG as u64, 0, 7, 0xe08, 0, 0, 0, 0];
    m.linux.memory[20][0xf08 / 8..][..12].copy_from_slice(&open(&[]));
    assert_eq!(m.smc(x), [RETURN_EBADADDR, 0, 0, 0]);
    assert!(m.linux.writes.is_empty());

    // The memory of the message itself stays, since the answer goes there.
    let itself = message(CMD_UNREGISTER_SHM, &[[ATTR_RMEM_INPUT, 0, 0, 7]]);
    let bad = TEE_ERROR_BAD_PARAMETERS as u64;
    assert_eq!(send(&mut m, 7, 0xf00, &itself), (RETURN_OK, bad));
    // Nor can it be registered anew from there.
    let anew = message(CMD_REGISTER_SHM, &[[ATTR_PAGE_LIST, page(1), PAGE, 7]]);
    assert_eq!(send(&mut m, 7, 0xf00, &anew), (RETURN_OK, bad));
    assert_eq!(send(&mut m, 7, last, &open(&[])), (RETURN_OK, not_found));
    assert_eq!(m.unregister(8), TEE_ERROR_BAD_PARAMETERS);
    assert_eq!(m.unregister(7), TEE_SUCCESS);
    assert_eq!(m.unregister(7), TEE_ERROR_BAD_PARAMETERS);
    assert_eq!(send(&mut m, 7, 0xf00, &open(&[])).0, RETURN_EBADADDR);
}

/// A message in memory that ends inside of a page has to end there as well.
#[test]
fn a_message_ends_with_its_memory() {
    let mut m = Machine::new();
    lay_list(&mut m, &[1], 1);
    // Room for the header, two parameters, and the second message with four.
    let needed = 32 + 2 * 32 + 160;
    m.linux.memory[20][0x100 / 8..][..12].copy_from_slice(&open(&[]));
    let x = [CALL_WITH_REGD_ARG as u64, 0, 7, 0x80, 0, 0, 0, 0];
    for (size, r) in [
        (0x80 + needed, RETURN_OK),
        (0x80 + needed - 1, RETURN_EBADADDR),
        (0x80 + needed - 8, RETURN_EBADADDR),
        (0x80 + 32, RETURN_EBADADDR),
        (0x80 + 31, RETURN_EBADADDR),
        (0x80, RETURN_EBADADDR),
        (0x7f, RETURN_EBADADDR),
    ] {
        assert_eq!(m.register(7, page(1) + 0x80, size), TEE_SUCCESS);
        assert_eq!(m.smc(x), [r, 0, 0, 0], "{size:#x}");
        assert_eq!(m.linux.writes.len(), (r == RETURN_OK) as usize);
    }
}

/// After a kexec the new kernel can choose a cookie of the old one, which has unregistered nothing.
#[test]
fn a_cookie_in_use_gets_the_new_memory() {
    let mut m = Machine::new();
    lay_list(&mut m, &[1], 256);
    for cookie in 1..=64 {
        assert_eq!(m.register(cookie, page(1), 256 * PAGE), TEE_SUCCESS);
    }
    let x = |cookie: u64| [CALL_WITH_REGD_ARG as u64, 0, cookie, 0, 0, 0, 0, 0];
    m.linux.memory[25][..12].copy_from_slice(&open(&[]));
    m.linux.memory[20][..12].copy_from_slice(&open(&[]));
    // All entries and the whole pool are in use, but the old one makes room.
    m.linux.memory[2][0] = page(25);
    assert_eq!(m.register(9, page(2), PAGE), TEE_SUCCESS);
    assert_eq!(m.smc(x(9)), OK);
    assert_eq!(m.linux.writes, [(page(25), 8, 3)]);
    assert_eq!(m.smc(x(8)), OK);
    assert_eq!(m.linux.writes, [(page(20), 8, 3)]);
    // It is there once.
    assert_eq!(m.unregister(9), TEE_SUCCESS);
    assert_eq!(m.unregister(9), TEE_ERROR_BAD_PARAMETERS);
    // If the new one fails, the old one is gone as well. The others stay.
    assert_eq!(m.register(8, SECURE.start, PAGE), TEE_ERROR_BAD_PARAMETERS);
    assert_eq!(m.smc(x(8)), [RETURN_EBADADDR, 0, 0, 0]);
    let too_much = 1024 * PAGE;
    assert_eq!(m.register(7, page(1), too_much), TEE_ERROR_OUT_OF_MEMORY);
    assert_eq!(m.smc(x(7)), [RETURN_EBADADDR, 0, 0, 0]);
    // But not by a message that is wrong in itself.
    assert_eq!(m.register(6, page(1), 0), TEE_ERROR_BAD_PARAMETERS);
    assert_eq!(m.register(6, page(1), 65 << 20), TEE_ERROR_OUT_OF_MEMORY);
    for cookie in (1..=64).filter(|c| ![7, 8, 9].contains(c)) {
        assert_eq!(m.unregister(cookie), TEE_SUCCESS);
    }
}

#[test]
fn malformed_registrations() {
    let mut m = Machine::new();
    lay_list(&mut m, &[1, 2], 600);
    let list = page(1);
    let bad = TEE_ERROR_BAD_PARAMETERS;
    assert_eq!(m.register(0, list, PAGE), bad);
    assert_eq!(m.register(1, list, 0), bad);
    for size in [u64::MAX, u64::MAX - PAGE + 1, 1 << 63, (64 << 20) + 1] {
        assert_eq!(m.register(1, list, size), TEE_ERROR_OUT_OF_MEMORY);
        assert_eq!(m.register(1, list + 0xfff, size), TEE_ERROR_OUT_OF_MEMORY);
    }
    for wrong in [0, SECURE.start, page(RAM_PAGES), !0xfff, RAM_START - PAGE] {
        assert_eq!(m.register(1, wrong, PAGE), bad);
        // In the list, as its last page that counts, and as the address of its second page.
        for (n, i) in [(1, 0), (1, 510), (2, 88), (1, 511)] {
            let good = m.linux.memory[n][i];
            m.linux.memory[n][i] = wrong;
            assert_eq!(
                m.register(1, list, 600 * PAGE),
                bad,
                "{wrong:#x} at {n}, {i}"
            );
            m.linux.memory[n][i] = good;
        }
    }
    m.linux.memory[1][3] += 8;
    assert_eq!(m.register(1, list, 600 * PAGE), bad);
    m.linux.memory[1][3] -= 8;
    for attr in [0xa, 0x209, 0x20b, 0x30a, 0x1_020a, 0] {
        let param = [attr, list, PAGE, 1];
        assert_eq!(m.send(&message(CMD_REGISTER_SHM, &[param])), bad);
    }
    let param = [ATTR_PAGE_LIST, list, PAGE, 1];
    assert_eq!(m.send(&message(CMD_REGISTER_SHM, &[])), bad);
    assert_eq!(m.send(&message(CMD_REGISTER_SHM, &[param; 2])), bad);
    assert_eq!(m.send(&message(CMD_UNREGISTER_SHM, &[])), bad);
    // None of these has left anything, or taken room for good.
    assert_eq!(m.unregister(1), bad);
    assert_eq!(m.register(1, list, 600 * PAGE), TEE_SUCCESS);
}

/// The size ends the list, not its content.
#[test]
fn a_list_in_a_circle_ends() {
    let mut m = Machine::new();
    lay_list(&mut m, &[1], 511);
    m.linux.memory[1][511] = page(1);
    assert_eq!(m.register(1, page(1), 64 << 20), TEE_SUCCESS);
    assert_eq!(m.linux.reads.len(), 1 + 33);
    // The pool is full now.
    assert_eq!(m.register(2, page(1), 1), TEE_ERROR_OUT_OF_MEMORY);
    assert_eq!(m.unregister(1), TEE_SUCCESS);
    assert_eq!(m.register(2, page(1), 1), TEE_SUCCESS);
}

#[test]
fn entries_run_out_and_come_back() {
    let mut m = Machine::new();
    lay_list(&mut m, &[1], 256);
    let size = 256 * PAGE;
    for cookie in 1..=64 {
        assert_eq!(m.register(cookie, page(1), size), TEE_SUCCESS);
    }
    assert_eq!(m.register(65, page(1), PAGE), TEE_ERROR_OUT_OF_MEMORY);
    assert_eq!(m.unregister(9), TEE_SUCCESS);
    // One entry is free, but the hole in the pool has only 256 pages.
    assert_eq!(m.register(65, page(1), size + 1), TEE_ERROR_OUT_OF_MEMORY);
    assert_eq!(m.register(65, page(1), size), TEE_SUCCESS);
    for cookie in (1..=65).filter(|c| *c != 9) {
        assert_eq!(m.unregister(cookie), TEE_SUCCESS);
    }
}

/// Linux writes over each page right after we have read it.
#[test]
fn a_message_that_changes_counts_as_it_was_read() {
    let mut m = Machine::new();
    lay_list(&mut m, &[1, 2], 600);
    m.linux.after_read = |memory, i| memory[i] = [u64::MAX; PAGE_WORDS];
    let words = message(
        CMD_REGISTER_SHM,
        &[[ATTR_PAGE_LIST, page(1), 600 * PAGE, 5]],
    );
    m.linux.memory[MESSAGE][..words.len()].copy_from_slice(&words);
    assert_eq!(m.call_at(CALL_WITH_ARG, page(MESSAGE)), OK);
    let answer = m.linux.memory[MESSAGE];
    assert_eq!(answer[1], words[1]);
    assert_eq!(answer[2], words[2] & 0xffff_ffff);
    assert_eq!(answer[3], 1 << 32 | TEE_ORIGIN_TEE as u64);
    m.linux.after_read = |_, _| {};
    assert_eq!(m.unregister(5), TEE_SUCCESS);
}

/// A few hundred thousand calls that are almost right, while memory changes under them.
#[test]
fn random_calls() {
    let mut m = Machine::new();
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut random = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    m.linux.after_read = |memory, _| {
        let i = memory[RAM_PAGES - 1][0] as usize;
        memory[i % 8][i / 8 % 40] ^= (i as u64) << (i % 50);
    };
    let mut results = std::collections::BTreeMap::new();
    for _ in 0..300_000 {
        let some = [
            0,
            1,
            2,
            6,
            8,
            0x101,
            0x20a,
            5,
            PAGE,
            page(1),
            page(2) + 8,
            page(random() as usize % RAM_PAGES),
            SECURE.start,
            600 * PAGE,
            random(),
            u64::MAX,
        ];
        let mut pick = || some[random() as usize % some.len()];
        for w in &mut m.linux.memory[MESSAGE][..COPY_WORDS] {
            *w = pick();
        }
        m.linux.memory[RAM_PAGES - 1][0] = pick();
        let cmd = pick() % 7;
        m.linux.memory[MESSAGE][0] = cmd;
        m.linux.memory[MESSAGE][3] = (pick() % 8) << 32;
        if pick() < 5 {
            // Nearly a good registration.
            let good = message(
                CMD_REGISTER_SHM,
                &[[ATTR_PAGE_LIST, page(1), 600 * PAGE, 1 + pick() % 3]],
            );
            m.linux.memory[MESSAGE][..8].copy_from_slice(&good);
            lay_list(&mut m, &[1, 2], 600);
        }
        let function =
            [CALL_WITH_ARG, CALL_WITH_RPC_ARG, CALL_WITH_REGD_ARG][random() as usize % 3];
        let x = match function {
            CALL_WITH_REGD_ARG => [
                function as u64,
                0,
                1 + random() % 3,
                (random() % 5000) & !7,
                0,
                0,
                0,
                0,
            ],
            _ => [
                function as u64,
                0,
                page(random() as usize % 2 * MESSAGE),
                0,
                0,
                0,
                0,
                0,
            ],
        };
        let before = m.linux.writes.len();
        let r = m.smc(x);
        assert!(before <= 1 && m.linux.writes.len() == (r == OK) as usize);
        assert_eq!(r[1..], [0; 3]);
        let ret = m.linux.writes.first().copied().map(|w| {
            let (at, offset) = (w.0, w.1 / 8);
            (m.linux.page(at)[offset + 1] >> 32) as u32
        });
        *results.entry((function, r[0], ret)).or_insert(0) += 1;
    }
    // Else the numbers above are chosen badly.
    let all: Vec<_> = results.keys().map(|k| (k.1, k.2)).collect();
    for expected in [
        (RETURN_EBADADDR, None),
        (RETURN_EBADCMD, None),
        (RETURN_OK, Some(TEE_SUCCESS)),
        (RETURN_OK, Some(TEE_ERROR_BAD_PARAMETERS)),
        (RETURN_OK, Some(TEE_ERROR_OUT_OF_MEMORY)),
        (RETURN_OK, Some(TEE_ERROR_ITEM_NOT_FOUND)),
    ] {
        assert!(
            all.contains(&expected),
            "{expected:?} never came: {results:?}"
        );
    }
}
