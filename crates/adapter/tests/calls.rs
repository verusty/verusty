//! Whole calls on the host, with normal memory that is only an array. The proofs cover more, but they are
//! about the source. These run what the compiler made of it.
mod common;
use common::*;
use verusty_adapter::config::*;
use verusty_adapter::message::*;
use verusty_adapter::ram::RamMap;
use verusty_adapter::smc::*;
use verusty_adapter::step::Next;

/// Nobody has a TA with this one.
const NO_TA: [u64; 2] = [0x5340_dede_88a6_1170, 0xb813_df4d_3c7b_a9a6];

fn open(params: &[[u64; 4]]) -> Vec<u64> {
    open_of(NO_TA, params)
}

#[test]
fn nothing_is_known_before_start() {
    let mut m = Machine::off();
    for function in [CALL_WITH_ARG, RETURN_FROM_RPC, 0, u32::MAX] {
        let x = [function as u64, 0, RAM_START, 0, 0, 0, 0, 0];
        assert_eq!(m.smc(x), [RETURN_UNKNOWN_FUNCTION, 0, 0, 0]);
    }
}

#[test]
fn starts_once_and_only_with_a_page() {
    for bad in [LEAF_AT + 8, 1 << 48] {
        let mut m = Machine::off();
        assert!(!start(&mut m.adapter, bad, &mut m.pool));
        assert!(start(&mut m.adapter, LEAF_AT, &mut m.pool));
        assert!(!start(&mut m.adapter, LEAF_AT, &mut m.pool));
    }
    // Tables, pool or programs in the wrong place. This is for good, and Linux finds nobody.
    let image = (0x0e50_0000, 0x0e51_0000);
    for (tables, pool, kernel, image) in [
        (TABLES_AT + 8, POOL_AT, 3, image),
        (TABLES_AT, TABLES_AT, 3, image),
        (TABLES_AT, 0, 3, image),
        (TABLES_AT, POOL_AT, 1, image),
        (TABLES_AT, POOL_AT, 3, (image.0 + PAGE, image.1)),
    ] {
        let mut m = Machine::off();
        let map = RamMap::new(SECURE);
        assert!(!m.adapter.start_all(
            false,
            map,
            LEAF_AT,
            BUILT_IN,
            tables,
            pool,
            kernel,
            image,
            &mut m.pool
        ));
        assert!(!start(&mut m.adapter, LEAF_AT, &mut m.pool));
        let x = at(CALL_WITH_ARG, RAM_START);
        assert_eq!(m.smc(x), [RETURN_UNKNOWN_FUNCTION, 0, 0, 0]);
    }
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
        assert_eq!(ask(EXCHANGE_CAPABILITIES, a1), [0, 0x54, 0, 4]);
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
fn opens_and_others_are_refused_in_good_form() {
    let mut m = Machine::new();
    assert_eq!(m.send(&open(&[])), TEE_ERROR_ITEM_NOT_FOUND);
    // No session has a number.
    assert_eq!(m.linux.memory[MESSAGE][1] as u32, 0);
    assert_eq!(m.linux.reads, [(page(MESSAGE), 0, COPY_WORDS)]);
    // The whole message goes back.
    assert_eq!(m.linux.writes, [(page(MESSAGE), 8, 11)]);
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
        assert!(matches!(
            m.enter(core, x),
            Next::Return([RETURN_EBUSY, 0, 0, 0])
        ));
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

#[test]
fn memory_is_registered_used_and_unregistered() {
    let mut m = Machine::new();
    m.lay_list(&[1, 2, 3], 1200);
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
    assert_eq!(m.linux.writes, [(page(21), 8, 11)]);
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
    m.lay_list(&[1], 1);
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
    m.lay_list(&[1], 256);
    for cookie in 1..=256 {
        // 216 larger ones take all that these can have, 40 single pages the rest of the entries.
        let pages = match cookie {
            1..=215 => 76,
            216 => 44,
            _ => 1,
        };
        assert_eq!(m.register(cookie, page(1), pages * PAGE), TEE_SUCCESS);
    }
    assert_eq!(m.register(257, page(1), PAGE), TEE_ERROR_OUT_OF_MEMORY);
    let x = |cookie: u64| [CALL_WITH_REGD_ARG as u64, 0, cookie, 0, 0, 0, 0, 0];
    m.linux.memory[25][..12].copy_from_slice(&open(&[]));
    m.linux.memory[20][..12].copy_from_slice(&open(&[]));
    // All entries are in use, but the old one makes room.
    m.linux.memory[2][0] = page(25);
    assert_eq!(m.register(9, page(2), PAGE), TEE_SUCCESS);
    assert_eq!(m.smc(x(9)), OK);
    assert_eq!(m.linux.writes, [(page(25), 8, 11)]);
    assert_eq!(m.smc(x(8)), OK);
    assert_eq!(m.linux.writes, [(page(20), 8, 11)]);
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
    for cookie in (1..=256).filter(|c| ![7, 8, 9].contains(c)) {
        assert_eq!(m.unregister(cookie), TEE_SUCCESS);
    }
}

#[test]
fn malformed_registrations() {
    let mut m = Machine::new();
    m.lay_list(&[1, 2], 600);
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
    m.lay_list(&[1], 511);
    m.linux.memory[1][511] = page(1);
    assert_eq!(m.register(1, page(1), 64 << 20), TEE_SUCCESS);
    assert_eq!(m.linux.reads.len(), 1 + 33);
    // Now there is room for single pages only.
    let more = PAGE + 1;
    assert_eq!(m.register(2, page(1), more), TEE_ERROR_OUT_OF_MEMORY);
    assert_eq!(m.register(3, page(1), PAGE), TEE_SUCCESS);
    assert_eq!(m.unregister(1), TEE_SUCCESS);
    assert_eq!(m.register(2, page(1), more), TEE_SUCCESS);
}

#[test]
fn pages_run_out_and_come_back() {
    let mut m = Machine::new();
    m.lay_list(&[1], 257);
    let size = 256 * PAGE;
    for cookie in 1..=64 {
        assert_eq!(m.register(cookie, page(1), size), TEE_SUCCESS);
    }
    assert_eq!(m.register(65, page(1), 2 * PAGE), TEE_ERROR_OUT_OF_MEMORY);
    // These are kept for single pages.
    for cookie in 101..=140 {
        assert_eq!(m.register(cookie, page(1), PAGE), TEE_SUCCESS);
    }
    assert_eq!(m.register(65, page(1), PAGE), TEE_ERROR_OUT_OF_MEMORY);
    assert_eq!(m.unregister(9), TEE_SUCCESS);
    // The hole has only 256 pages.
    assert_eq!(m.register(65, page(1), size + 1), TEE_ERROR_OUT_OF_MEMORY);
    assert_eq!(m.register(65, page(1), size), TEE_SUCCESS);
    for cookie in (1..=65).filter(|c| *c != 9).chain(101..=140) {
        assert_eq!(m.unregister(cookie), TEE_SUCCESS);
    }
}

/// Clients with larger buffers never take the last 40 entries, in which Linux's driver can register its messages.
#[test]
fn entries_run_out_and_come_back() {
    let mut m = Machine::new();
    m.lay_list(&[1], 2);
    let long = PAGE + 1;
    for cookie in 1..=216 {
        assert_eq!(m.register(cookie, page(1), long), TEE_SUCCESS);
    }
    assert_eq!(m.register(217, page(1), long), TEE_ERROR_OUT_OF_MEMORY);
    for cookie in 217..=256 {
        assert_eq!(m.register(cookie, page(1), PAGE), TEE_SUCCESS);
    }
    assert_eq!(m.register(257, page(1), PAGE), TEE_ERROR_OUT_OF_MEMORY);
    // The entry of a single page is for one of these again, and that of a larger one for both.
    assert_eq!(m.unregister(217), TEE_SUCCESS);
    assert_eq!(m.register(257, page(1), long), TEE_ERROR_OUT_OF_MEMORY);
    assert_eq!(m.register(257, page(1), PAGE), TEE_SUCCESS);
    assert_eq!(m.unregister(216), TEE_SUCCESS);
    assert_eq!(m.register(216, page(1), long), TEE_SUCCESS);
    for cookie in (1..=257).filter(|c| *c != 217) {
        assert_eq!(m.unregister(cookie), TEE_SUCCESS);
    }
}

/// Linux writes over each page right after we have read it.
#[test]
fn a_message_that_changes_counts_as_it_was_read() {
    let mut m = Machine::new();
    m.lay_list(&[1, 2], 600);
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
            m.lay_list(&[1, 2], 600);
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
