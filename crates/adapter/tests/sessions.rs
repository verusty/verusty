//! Calls to the TA, on several cores, with a TA that does whatever the test says. What a call has to answer is written
//! down here once more, from docs/TA.md and docs/ADAPTER.md.
mod common;
use common::*;
use verusty_adapter::config::*;
use verusty_adapter::message::*;
use verusty_adapter::smc::*;
use verusty_adapter::step::*;
use verusty_adapter::window::NON_SECURE;
use verusty_calls::calls::*;
use verusty_space::spaces::{SERVICE, TA};
use verusty_space::user::*;

const SVC: Trap = Trap::Synchronous { esr: 0x15 << 26 };
const FAULT: Trap = Trap::Synchronous { esr: 0x24 << 26 };
const GARBAGE: u64 = 0x5555_5555_5555_5555;

fn value(way: u64, a: u64, b: u64) -> [u64; 4] {
    [way, a, b, 0xc0c0]
}

/// `size` bytes from byte `offset` of the memory with this cookie.
fn buffer(way: u64, offset: u64, size: u64, cookie: u64) -> [u64; 4] {
    [4 + way, offset, size, cookie]
}

fn invoke(session: u32, command: u32, params: &[[u64; 4]]) -> Vec<u64> {
    let mut m = message(CMD_INVOKE_COMMAND, params);
    m[0] = CMD_INVOKE_COMMAND as u64 | (command as u64) << 32;
    m[1] = m[1] >> 32 << 32 | session as u64;
    m
}

fn close(session: u32) -> Vec<u64> {
    let mut m = message(CMD_CLOSE_SESSION, &[]);
    m[1] = m[1] >> 32 << 32 | session as u64;
    m
}

/// The registers with which a program ends its entry. `word` is for the session, `out` two words for each parameter.
fn finish(ret: u32, word: u64, out: &[[u64; 2]]) -> Frame {
    let mut f = frame_of(0x7a7a_7a7a_7a7a_7a7a);
    f.x[0] = ret as u64 | 0x1234_5678 << 32;
    for (i, pair) in out.iter().enumerate() {
        // docs/TA.md says where, this test does not depend on it.
        f.x[1 + 2 * i] = pair[0];
        f.x[2 + 2 * i] = pair[1];
        f.x[10 + 2 * i] = pair[0];
        f.x[11 + 2 * i] = pair[1];
    }
    f.x[8] = FINISH;
    f.x[9] = word;
    f
}

fn bits(f: &Frame) -> Vec<u64> {
    let mut all = f.x.to_vec();
    all.extend([f.sp, f.pc, f.pstate, f.thread, f.fpcr, f.fpsr, f.unused]);
    all.extend(f.v);
    all
}

fn returned(next: Next) -> [u32; 4] {
    match next {
        Next::Return(r) => r,
        Next::User { .. } => panic!("the TA runs"),
    }
}

/// Asks for a stop with this code, and returns the ticket.
fn stopped(next: Next, code: u32) -> u32 {
    let r = returned(next);
    assert_eq!(r[..3], [code, 0, 0]);
    r[3]
}

/// Checks the root of a run: `space` numbers its ASID and its tables.
fn runs(next: Next, space: usize) {
    match next {
        Next::User { ttbr } => assert_eq!(ttbr >> 48, space as u64 + 1),
        Next::Return(r) => panic!("returned {r:x?}"),
    }
}

/// Each core has a message in a page of its own.
fn slot(core: usize) -> usize {
    10 + core % 30
}

fn put(m: &mut Machine, core: usize, words: &[u64]) {
    m.linux.memory[slot(core)] = [GARBAGE; PAGE_WORDS];
    m.linux.memory[slot(core)][..words.len()].copy_from_slice(words);
}

fn call(m: &mut Machine, core: usize, words: &[u64]) -> Next {
    put(m, core, words);
    m.enter(core, at(CALL_WITH_RPC_ARG, page(slot(core))))
}

fn resume(m: &mut Machine, core: usize, ticket: u32) -> Next {
    // What Linux leaves in the other registers does not count.
    m.enter(
        core,
        [
            RETURN_FROM_RPC as u64 | 0xff << 32,
            1,
            2,
            ticket as u64 | 0xee << 32,
            4,
            5,
            6,
            7,
        ],
    )
}

struct Answered {
    ret: u32,
    origin: u32,
    session: u32,
    words: Page,
}

/// Reads the answer in the page of `core`, whose message was `sent`. Only what an answer may change has changed.
fn answered(m: &Machine, core: usize, next: Next, sent: &[u64]) -> Answered {
    assert_eq!(returned(next), OK);
    assert_eq!(m.linux.writes, [(page(slot(core)), 8, sent.len() - 1)]);
    let words = m.linux.memory[slot(core)];
    assert_eq!(words[0], sent[0]);
    assert_eq!(words[1] >> 32, sent[1] >> 32);
    assert_eq!(words[2] as u32, sent[2] as u32);
    assert_eq!(words[3] >> 32, sent[3] >> 32);
    for i in (4..sent.len()).step_by(4) {
        assert_eq!((words[i], words[i + 3]), (sent[i], sent[i + 3]));
        let kind = sent[i] % 0x100;
        if i < 12 && sent[0] as u32 == CMD_OPEN_SESSION || kind & 2 == 0 {
            assert_eq!(words[i..i + 4], sent[i..i + 4]);
        } else if kind >= 4 {
            assert_eq!(words[i + 1], sent[i + 1]);
        }
    }
    Answered {
        ret: (words[2] >> 32) as u32,
        origin: words[3] as u32,
        session: words[1] as u32,
        words,
    }
}

/// Opens a session whose word is `word`. The TA agrees to all.
fn open_session(m: &mut Machine, core: usize, word: u64) -> u32 {
    let sent = open_of(UUID, &[]);
    let mut next = call(m, core, &sent);
    while m.frames[core].x[0] != ENTER_OPEN {
        runs(next, TA);
        assert_eq!(m.frames[core].x[0], ENTER_CREATE);
        next = m.trap(core, SVC, finish(SUCCESS, 0, &[]));
    }
    runs(next, TA);
    let next = m.trap(core, SVC, finish(SUCCESS, word, &[]));
    let a = answered(m, core, next, &sent);
    assert_eq!((a.ret, a.origin), (SUCCESS, ORIGIN_TA));
    a.session
}

fn close_session(m: &mut Machine, core: usize, session: u32) -> u32 {
    let sent = close(session);
    let mut next = call(m, core, &sent);
    while let Next::User { .. } = next {
        next = m.trap(core, SVC, finish(SUCCESS, 0, &[]));
    }
    answered(m, core, next, &sent).ret
}

/// The words of the message of an RPC, after a message with `sent` words.
fn asked(m: &Machine, core: usize, sent: usize) -> (bool, u64) {
    assert_eq!(m.linux.writes, [(page(slot(core)), sent * 8, 8)]);
    let w = &m.linux.memory[slot(core)][sent..sent + 8];
    assert_eq!(
        (w[0], w[1], w[2], w[3], w[4], w[7]),
        (4, 0, 0, 1 << 32, 1, 0)
    );
    assert!(w[5] < 2);
    (w[5] == 1, w[6])
}

/// The page of Linux at address `va` of the TA, and if the TA may write there.
fn linux_page(m: &Machine, va: u64) -> Option<(u64, bool)> {
    let tables = m.adapter.spaces_at();
    let at = |entry: u64| ((entry & 0xffff_ffff_f000) - TABLES_AT) / PAGE;
    let root = tables[0][(va >> 30 & 511) as usize];
    let middle = tables[at(root) as usize][(va >> 21 & 511) as usize];
    if middle & 1 == 0 {
        return None;
    }
    let leaf = tables[at(middle) as usize][(va >> 12 & 511) as usize];
    (leaf & 1 != 0 && leaf & NON_SECURE != 0)
        .then_some((leaf & 0xffff_ffff_f000, leaf & 1 << 7 == 0))
}

fn place(i: u64) -> u64 {
    0x4020_0000 + i * 0x20_0000
}

fn shared_pages(m: &Machine) -> usize {
    let all = (0..4 * 512u64).filter(|i| linux_page(m, place(0) + i * PAGE).is_some());
    all.count()
}

#[test]
fn a_session_from_open_to_close() {
    let mut m = Machine::new();
    let sent = open_of(
        UUID,
        &[value(1, 5, 6), value(2, 7, 8), value(3, 9, 10), [0; 4]],
    );
    runs(call(&mut m, 3, &sent), TA);
    assert_eq!(m.linux.reads, [(page(slot(3)), 0, COPY_WORDS)]);
    assert_eq!(m.frames[3].x[..3], [ENTER_CREATE, 0, 0]);
    // Created. Then the session is opened with the parameters.
    runs(m.trap(3, SVC, finish(SUCCESS, 1, &[])), TA);
    let x = [ENTER_OPEN, 0, 0, 0x321, 5, 6, 7, 8, 9, 10, 0, 0];
    assert_eq!(m.frames[3].x[..12], x);
    let next = m.trap(3, SVC, finish(SUCCESS, 0xabcd, &[[1, 2], [3, 4], [5, 6]]));
    let a = answered(&m, 3, next, &sent);
    assert_eq!((a.ret, a.origin), (SUCCESS, ORIGIN_TA));
    // The input stays, the outputs change.
    assert_eq!(a.words[17..19], [3, 4]);
    assert_eq!(a.words[21..23], [5, 6]);
    let session = a.session;
    assert_ne!(session, 0);

    // Invoke, on another core. The TA gets its word back, and may fail.
    let sent = invoke(session, 0x99, &[value(3, 1, 2)]);
    runs(call(&mut m, 0, &sent), TA);
    assert_eq!(m.frames[0].x[..6], [ENTER_INVOKE, 0xabcd, 0x99, 3, 1, 2]);
    let next = m.trap(0, SVC, finish(0xffff_0010, 0xabcd, &[[30, 40]]));
    let a = answered(&m, 0, next, &sent);
    assert_eq!(
        (a.ret, a.origin, a.session),
        (0xffff_0010, ORIGIN_TA, session)
    );
    assert_eq!(a.words[5..7], [30, 40]);

    // The last close ends the TA. The handle is worth nothing after that.
    let sent = close(session);
    runs(call(&mut m, 1, &sent), TA);
    assert_eq!(m.frames[1].x[..2], [ENTER_CLOSE, 0xabcd]);
    runs(m.trap(1, SVC, finish(0xffff_0000, 0, &[])), TA);
    assert_eq!(m.frames[1].x[0], ENTER_DESTROY);
    let next = m.trap(1, SVC, finish(0xffff_0000, 0, &[]));
    // A TA cannot refuse a close.
    assert_eq!(answered(&m, 1, next, &sent).ret, SUCCESS);
    assert_eq!(close_session(&mut m, 1, session), ITEM_NOT_FOUND);
    for h in [0, session, session + 0x100, u32::MAX] {
        let sent = invoke(h, 0, &[]);
        let next = call(&mut m, 1, &sent);
        assert_eq!(answered(&m, 1, next, &sent).ret, BAD_PARAMETERS);
    }
}

#[test]
fn a_ta_can_refuse_a_session_and_itself() {
    let mut m = Machine::new();
    let sent = open_of(UUID, &[]);
    runs(call(&mut m, 0, &sent), TA);
    let next = m.trap(0, SVC, finish(0xffff_1234, 0, &[]));
    let a = answered(&m, 0, next, &sent);
    assert_eq!((a.ret, a.origin, a.session), (0xffff_1234, ORIGIN_TA, 0));
    runs(call(&mut m, 0, &sent), TA);
    runs(m.trap(0, SVC, finish(SUCCESS, 0, &[])), TA);
    runs(m.trap(0, SVC, finish(0xffff_4321, 0, &[])), TA);
    assert_eq!(m.frames[0].x[0], ENTER_DESTROY);
    let next = m.trap(0, SVC, finish(SUCCESS, 0, &[]));
    let a = answered(&m, 0, next, &sent);
    assert_eq!((a.ret, a.origin, a.session), (0xffff_4321, ORIGIN_TA, 0));
}

#[test]
fn an_interrupt_and_a_resume_on_another_core() {
    let mut m = Machine::new();
    let session = open_session(&mut m, 0, 1);
    let sent = invoke(session, 1, &[]);
    runs(call(&mut m, 0, &sent), TA);
    let mut f = frame_of(0);
    for (i, w) in f.x.iter_mut().chain(&mut f.v).enumerate() {
        *w = 0x1000 + i as u64;
    }
    (f.sp, f.pc, f.pstate, f.thread) = (0x4000_8000, 0x4000_1230, 0x8000_0000, 77);
    let mut old = vec![];
    for core in [5, 0, 31, 7] {
        let before = m.linux.memory.clone();
        let from = if old.is_empty() {
            0
        } else {
            [5, 0, 31][old.len() - 1]
        };
        let ticket = stopped(m.trap(from, Trap::Foreign, f), RETURN_RPC_FOREIGN_INTR);
        // Nothing was written, and other messages are served meanwhile.
        assert!(m.linux.writes.is_empty() && m.linux.memory == before);
        assert_eq!(m.register(3, SECURE.start, PAGE), BAD_PARAMETERS);
        for wrong in old
            .iter()
            .copied()
            .chain([ticket + 0x100, ticket ^ 1, u32::MAX])
        {
            assert_eq!(
                returned(resume(&mut m, core, wrong)),
                [RETURN_ERESUME, 0, 0, 0]
            );
        }
        runs(resume(&mut m, core, ticket), TA);
        assert_eq!(bits(&m.frames[core]), bits(&f));
        // The ticket is used up, also for the core that has the call now.
        assert_eq!(
            returned(resume(&mut m, 9, ticket)),
            [RETURN_ERESUME, 0, 0, 0]
        );
        assert_eq!(
            returned(resume(&mut m, core, ticket)),
            [RETURN_EBUSY, 0, 0, 0]
        );
        assert_eq!(returned(call(&mut m, core, &sent)), [RETURN_EBUSY, 0, 0, 0]);
        old.push(ticket);
    }
    put(&mut m, 0, &sent);
    let next = m.trap(7, SVC, finish(SUCCESS, 1, &[]));
    assert_eq!(answered(&m, 0, next, &sent).ret, SUCCESS);
}

/// Once Linux has the ticket, it may write over its message. The answer goes to the same place, from our copy.
#[test]
fn a_message_that_changes_during_the_call() {
    let mut m = Machine::new();
    let session = open_session(&mut m, 0, 1);
    let sent = invoke(session, 1, &[value(1, 10, 11), value(2, 12, 13)]);
    runs(call(&mut m, 0, &sent), TA);
    let ticket = stopped(
        m.trap(0, Trap::Foreign, frame_of(1)),
        RETURN_RPC_FOREIGN_INTR,
    );
    m.linux.memory[slot(0)] = [u64::MAX; PAGE_WORDS];
    runs(resume(&mut m, 2, ticket), TA);
    let next = m.trap(2, SVC, finish(SUCCESS, 1, &[[1, 1], [2, 3]]));
    assert_eq!(returned(next), OK);
    let words = m.linux.memory[slot(0)];
    assert_eq!(words[0], u64::MAX);
    assert_eq!(words[1], sent[1]);
    assert_eq!(words[2], sent[2]);
    assert_eq!(words[3], sent[3] | ORIGIN_TA as u64);
    assert_eq!(words[4..8], sent[4..8]);
    assert_eq!(words[8..12], [2, 2, 3, 0xc0c0]);
    assert!(words[12..].iter().all(|w| *w == u64::MAX));
}

#[test]
fn who_finds_the_ta_occupied_waits_and_is_woken() {
    let mut m = Machine::new();
    let session = open_session(&mut m, 0, 1);
    let sent = invoke(session, 1, &[value(1, 0, 0)]);
    runs(call(&mut m, 0, &sent), TA);
    let ticket0 = stopped(
        m.trap(0, Trap::Foreign, frame_of(1)),
        RETURN_RPC_FOREIGN_INTR,
    );
    let mut waiting = vec![];
    for core in [1, 2] {
        let ticket = stopped(call(&mut m, core, &sent), RETURN_RPC_CMD);
        let (send, key) = asked(&m, core, sent.len());
        assert!(!send);
        waiting.push((core, ticket, key));
    }
    assert_ne!(waiting[0].2, waiting[1].2);
    // Too early, as if Linux had not waited: it asks again, and with a new ticket.
    let again = stopped(resume(&mut m, 4, waiting[0].1), RETURN_RPC_CMD);
    assert_eq!(asked(&m, 1, sent.len()), (false, waiting[0].2));
    assert_eq!(
        returned(resume(&mut m, 4, waiting[0].1)),
        [RETURN_ERESUME, 0, 0, 0]
    );
    waiting[0].1 = again;

    // The end of the first call wakes both, and only then it answers.
    runs(resume(&mut m, 3, ticket0), TA);
    let mut next = m.trap(3, SVC, finish(SUCCESS, 1, &[]));
    let mut woken = vec![];
    while returned_code(&next) == RETURN_RPC_CMD {
        let ticket = stopped(next, RETURN_RPC_CMD);
        let (send, key) = asked(&m, 0, sent.len());
        assert!(send);
        woken.push(key);
        next = resume(&mut m, 3, ticket);
    }
    assert_eq!(answered(&m, 0, next, &sent).ret, SUCCESS);
    woken.sort();
    let mut keys = vec![waiting[0].2, waiting[1].2];
    keys.sort();
    assert_eq!(woken, keys);
    for (core, ticket, _) in waiting {
        runs(resume(&mut m, core, ticket), TA);
        assert_eq!(m.frames[core].x[0], ENTER_INVOKE);
        let next = m.trap(core, SVC, finish(SUCCESS, 1, &[]));
        assert_eq!(answered(&m, core, next, &sent).ret, SUCCESS);
    }
}

fn returned_code(next: &Next) -> u32 {
    match next {
        Next::Return(r) => r[0],
        Next::User { .. } => panic!("the TA runs"),
    }
}

#[test]
fn a_crash_tells_one_code() {
    for (trap, number) in [
        (FAULT, FINISH),
        (SVC, PANIC),
        (Trap::Synchronous { esr: 0 }, LOG),
    ] {
        let mut m = Machine::new();
        let session = open_session(&mut m, 0, 0x5ec2e7);
        let sent = invoke(session, 1, &[value(3, 1, 2), value(2, 3, 4)]);
        runs(call(&mut m, 0, &sent), TA);
        let mut f = frame_of(0x5ec2e7);
        f.x[8] = number;
        let next = m.trap(0, trap, f);
        let a = answered(&m, 0, next, &sent);
        assert_eq!((a.ret, a.origin), (TARGET_DEAD, ORIGIN_TEE));
        // Not a word of the TA.
        assert_eq!(a.words[4..12], sent[4..12]);
        // The old session is dead, a new one works, and both can be closed.
        let next = call(&mut m, 0, &sent);
        assert_eq!(answered(&m, 0, next, &sent).ret, TARGET_DEAD);
        let new = open_session(&mut m, 1, 2);
        assert_ne!(new, session);
        let next = call(&mut m, 0, &sent);
        assert_eq!(answered(&m, 0, next, &sent).ret, TARGET_DEAD);
        assert_eq!(close_session(&mut m, 0, session), SUCCESS);
        assert_eq!(close_session(&mut m, 0, session), ITEM_NOT_FOUND);
        assert_eq!(close_session(&mut m, 0, new), SUCCESS);
    }
}

#[test]
fn buffers_are_shown_during_the_call_and_not_longer() {
    let mut m = Machine::new();
    let session = open_session(&mut m, 0, 1);
    m.lay_list(&[1, 2], 600);
    assert_eq!(m.register(7, page(1) + 0x100, 590 * PAGE), SUCCESS);
    assert_eq!(shared_pages(&m), 0);
    // From byte 0x100 + 0xf80 = 0x1080: two pages, read only. Then an output, NULL, and a size without a buffer.
    let sent = invoke(
        session,
        1,
        &[
            buffer(1, 0xf80, 0x1000, 7),
            buffer(3, 0x3f00, 8, 7),
            [0xa, 0, 0x4000, 0],
            buffer(2, 590 * PAGE, 0, 7),
        ],
    );
    runs(call(&mut m, 0, &sent), TA);
    let x = m.frames[0].x;
    assert_eq!(x[3], 0x6675);
    assert_eq!(x[4..8], [place(0) + 0x80, 0x1000, place(1), 8]);
    assert_eq!((x[8], x[9], x[11]), (0, 0, 0));
    assert_eq!(linux_page(&m, place(0)), Some((page(21), false)));
    assert_eq!(linux_page(&m, place(0) + PAGE), Some((page(22), false)));
    assert_eq!(linux_page(&m, place(1)), Some((page(24), true)));
    assert_eq!(shared_pages(&m), 3);
    let ticket = stopped(
        m.trap(0, Trap::Foreign, frame_of(1)),
        RETURN_RPC_FOREIGN_INTR,
    );

    // Meanwhile this memory stays, whoever asks.
    assert_eq!(m.unregister(7), TEE_ERROR_BUSY);
    assert_eq!(m.register(7, page(1), PAGE), TEE_ERROR_BUSY);
    assert_eq!(m.register(8, page(1), PAGE), SUCCESS);
    assert_eq!(m.unregister(8), SUCCESS);
    assert_eq!(shared_pages(&m), 3);

    runs(resume(&mut m, 1, ticket), TA);
    // The TA wants more room than there is: only the size goes back.
    let next = m.trap(
        1,
        SVC,
        finish(0xffff_0010, 1, &[[1, 2], [3, 0x99], [5, 0x77]]),
    );
    let a = answered(&m, 0, next, &sent);
    assert_eq!(a.ret, 0xffff_0010);
    assert_eq!(a.words[4..8], sent[4..8]);
    assert_eq!(a.words[8..12], [7, 0x3f00, 0x99, 7]);
    assert_eq!(a.words[12..15], [0xa, 0, 0x77]);
    assert_eq!(shared_pages(&m), 0);
    assert_eq!(m.unregister(7), SUCCESS);
}

#[test]
fn wrong_parameters_do_not_reach_the_ta() {
    let mut m = Machine::new();
    let session = open_session(&mut m, 0, 1);
    m.lay_list(&[1, 2], 600);
    assert_eq!(m.register(7, page(1) + 0x100, 600 * PAGE - 0x100), SUCCESS);
    let size = 600 * PAGE - 0x100;
    let good = value(3, 0, 0);
    for (param, ret) in [
        (buffer(1, 0, 8, 8), BAD_PARAMETERS),
        (buffer(1, 0, size + 1, 7), 0xffff_000f),
        (buffer(1, size, 1, 7), 0xffff_000f),
        (buffer(1, size + 1, 0, 7), 0xffff_000f),
        (buffer(3, u64::MAX, 1, 7), 0xffff_000f),
        (buffer(3, 1, u64::MAX, 7), 0xffff_000f),
        (buffer(3, 1 << 63, 1 << 63, 7), 0xffff_000f),
        // An address that is none of ours.
        ([9, page(4), 8, 0], BAD_PARAMETERS),
        ([4, 0, 0, 0], BAD_PARAMETERS),
        ([0x101, 0, 0, 0], BAD_PARAMETERS),
        // The TA has room for 2 MB of each buffer.
        (buffer(1, 0, 513 * PAGE, 7), OUT_OF_MEMORY),
        (buffer(1, 0, 512 * PAGE, 7), OUT_OF_MEMORY),
    ] {
        for sent in [
            invoke(session, 0, &[good, good, good, param]),
            invoke(session, 0, &[param, buffer(1, 0, 8, 8)]),
            open_of(UUID, &[good, param]),
        ] {
            let next = call(&mut m, 0, &sent);
            // The first one that is wrong decides, and the size of the buffer comes last.
            let expected = if ret == OUT_OF_MEMORY && sent[4] == param[0] && sent.len() == 12 {
                BAD_PARAMETERS
            } else {
                ret
            };
            let returned = returned(next);
            assert_eq!(returned, OK, "{param:x?}");
            let words = m.linux.memory[slot(0)];
            assert_eq!(
                (words[2] >> 32, words[3] as u32),
                (expected as u64, ORIGIN_TEE),
                "{param:x?}"
            );
            assert_eq!(words[4..sent.len()], sent[4..]);
        }
    }
    let sent = invoke(session, 0, &[good; 5]);
    call(&mut m, 0, &sent);
    assert_eq!(m.linux.memory[slot(0)][2] >> 32, BAD_PARAMETERS as u64);
    // None of these holds the memory.
    assert_eq!(m.unregister(7), SUCCESS);
    assert_eq!(close_session(&mut m, 0, session), SUCCESS);
}

/// `CALL_WITH_ARG` has no room for the message of an RPC, so such a call could not wait.
#[test]
fn a_call_without_room_for_an_rpc_stays_out() {
    let mut m = Machine::new();
    assert_eq!(m.send(&open_of(UUID, &[])), NOT_SUPPORTED);
    let session = open_session(&mut m, 0, 1);
    assert_eq!(m.send(&invoke(session, 0, &[])), NOT_SUPPORTED);
    assert_eq!(m.send(&close(session)), NOT_SUPPORTED);
    // But for what the TA need not hear.
    assert_eq!(m.send(&invoke(session + 1, 0, &[])), BAD_PARAMETERS);
    assert_eq!(m.send(&close(session + 1)), ITEM_NOT_FOUND);
    assert_eq!(close_session(&mut m, 0, session), SUCCESS);
}

/// The message lies in registered memory, as Linux's driver does it, and also names this memory as a buffer.
#[test]
fn a_message_in_the_memory_that_it_names() {
    let mut m = Machine::new();
    let session = open_session(&mut m, 0, 1);
    m.lay_list(&[1], 4);
    assert_eq!(m.register(7, page(1), 4 * PAGE), SUCCESS);
    let sent = invoke(session, 5, &[buffer(3, 0, 4 * PAGE, 7), buffer(1, 8, 8, 7)]);
    m.linux.memory[21][64..][..sent.len()].copy_from_slice(&sent);
    let x = [CALL_WITH_REGD_ARG as u64, 0, 7, PAGE + 512, 0, 0, 0, 0];
    runs(m.enter(2, x), TA);
    assert_eq!(linux_page(&m, place(0) + PAGE), Some((page(21), true)));
    // Three uses by one call are one.
    let ticket = stopped(
        m.trap(2, Trap::Foreign, frame_of(1)),
        RETURN_RPC_FOREIGN_INTR,
    );
    assert_eq!(m.unregister(7), TEE_ERROR_BUSY);
    // Another message in the same memory still says that this is its own.
    let other = message(CMD_UNREGISTER_SHM, &[[ATTR_RMEM_INPUT, 0, 0, 7]]);
    m.linux.memory[22][..other.len()].copy_from_slice(&other);
    assert_eq!(
        m.smc([CALL_WITH_REGD_ARG as u64, 0, 7, 2 * PAGE, 0, 0, 0, 0]),
        OK
    );
    assert_eq!(m.linux.memory[22][2] >> 32, BAD_PARAMETERS as u64);
    runs(resume(&mut m, 2, ticket), TA);
    assert_eq!(returned(m.trap(2, SVC, finish(SUCCESS, 0, &[[0, 9]]))), OK);
    assert_eq!(m.linux.writes, [(page(21), 520, sent.len() - 1)]);
    assert_eq!(m.linux.memory[21][64 + 4..][..4], [7, 0, 9, 7]);
    assert_eq!(m.unregister(7), SUCCESS);
}

#[test]
fn all_threads_in_use() {
    let mut m = Machine::new();
    let session = open_session(&mut m, 0, 1);
    let sent = invoke(session, 1, &[]);
    runs(call(&mut m, 0, &sent), TA);
    let first = stopped(
        m.trap(0, Trap::Foreign, frame_of(1)),
        RETURN_RPC_FOREIGN_INTR,
    );
    let mut tickets = vec![];
    for core in 1..THREADS {
        tickets.push(stopped(call(&mut m, core, &sent), RETURN_RPC_CMD));
    }
    // Also for messages that need no TA.
    let next = call(
        &mut m,
        9,
        &message(CMD_UNREGISTER_SHM, &[[ATTR_RMEM_INPUT, 0, 0, 1]]),
    );
    assert_eq!(returned(next), [RETURN_ETHREAD_LIMIT, 0, 0, 0]);
    assert!(m.linux.reads.is_empty() && m.linux.writes.is_empty());
    runs(resume(&mut m, 0, first), TA);
    let mut next = m.trap(0, SVC, finish(SUCCESS, 1, &[]));
    for _ in 1..THREADS {
        let ticket = stopped(next, RETURN_RPC_CMD);
        next = resume(&mut m, 0, ticket);
    }
    assert_eq!(answered(&m, 0, next, &sent).ret, SUCCESS);
    for (i, ticket) in tickets.into_iter().enumerate() {
        runs(resume(&mut m, 9, ticket), TA);
        let next = m.trap(9, SVC, finish(SUCCESS, 1, &[]));
        assert_eq!(answered(&m, i + 1, next, &sent).ret, SUCCESS);
    }
}

/// The service, its frame and that of the TA, with an interrupt in the middle.
#[test]
fn the_service_runs_in_its_own_space() {
    let mut m = Machine::new();
    let session = open_session(&mut m, 0, 1);
    let sent = invoke(session, 1, &[]);
    runs(call(&mut m, 0, &sent), TA);
    let mut f = frame_of(0);
    (f.x[8], f.x[0], f.sp) = (CALL_SERVICE, 42, 0x4000_9000);
    runs(m.trap(0, SVC, f), SERVICE);
    assert_eq!(m.frames[0].x[..2], [ENTER_SERVE, 42]);
    let g = frame_of(0x33);
    let ticket = stopped(m.trap(0, Trap::Foreign, g), RETURN_RPC_FOREIGN_INTR);
    runs(resume(&mut m, 1, ticket), SERVICE);
    assert_eq!(bits(&m.frames[1])[..32], bits(&g)[..32]);
    let mut end = finish(43, 0, &[]);
    end.x[0] = 43;
    end.x[4] = 0;
    runs(m.trap(1, SVC, end), TA);
    assert_eq!(m.frames[1].x[..2], [SUCCESS as u64, 43]);
    assert_eq!(m.frames[1].sp, 0x4000_9000);
    let next = m.trap(1, SVC, finish(SUCCESS, 1, &[]));
    assert_eq!(answered(&m, 0, next, &sent).ret, SUCCESS);
}

/// A call as Linux knows it.
struct Away {
    ticket: u32,
    /// The page of its message.
    slot: usize,
}

/// Anything in any order on six cores: messages that are nearly right, tickets that are old or invented, a TA whose
/// registers are garbage, and memory that changes all the time.
#[test]
fn random_steps() {
    const USED: usize = 6;
    for seed in 1..=4u64 {
        let mut m = Machine::new();
        let mut r = Random(0x9e37_79b9_7f4a_7c15 ^ seed << 40);
        m.lay_list(&[1], 30);
        m.linux.after_read = |memory, i| memory[i][3 + i % 30] ^= (i as u64) << (i % 50);
        // Which message the thread on this core has, if it is at S-EL0.
        let mut running: Vec<Option<usize>> = vec![None; USED];
        let mut away: Vec<Away> = vec![];
        let mut old: Vec<u32> = vec![0, u32::MAX];
        let mut sessions: Vec<u32> = vec![0];
        let mut results = std::collections::BTreeMap::new();
        for step in 0..50_000 {
            let core = r.below(USED);
            let before = m.linux.memory.clone();
            let (next, slot) = if let Some(slot) = running[core] {
                if r.below(20) == 0 {
                    // Linux cannot call from here. If it could, it would learn nothing.
                    let x = [
                        at(CALL_WITH_RPC_ARG, page(0)),
                        [RETURN_FROM_RPC as u64, 0, 0, r.next(), 0, 0, 0, 0],
                    ];
                    let next = m.enter(core, x[r.below(2)]);
                    assert_eq!(returned(next), [RETURN_EBUSY, 0, 0, 0]);
                    continue;
                }
                let mut f = frame_of(r.next());
                f.pstate = r.next();
                for x in &mut f.x {
                    *x = match r.below(4) {
                        0 => r.next(),
                        1 => 0,
                        2 => place(r.below(4) as u64) + r.below(0x3000) as u64,
                        _ => 0x4000_0000 + r.below(0xa000) as u64,
                    };
                }
                f.x[8] = r.below(6) as u64;
                if r.below(2) == 0 {
                    f.x[0] = 0;
                }
                let trap = match r.below(10) {
                    0..=2 => Trap::Foreign,
                    3 => Trap::Synchronous { esr: r.next() },
                    _ => SVC,
                };
                (m.trap(core, trap, f), slot)
            } else if r.below(2) == 0 && !away.is_empty() {
                let i = r.below(away.len());
                let next = resume(&mut m, core, away[i].ticket);
                let a = away.swap_remove(i);
                old.push(a.ticket);
                (next, a.slot)
            } else if r.below(10) == 0 {
                let ticket = if r.below(2) == 0 {
                    old[r.below(old.len())]
                } else {
                    r.next() as u32
                };
                if away.iter().any(|a| a.ticket == ticket) {
                    continue;
                }
                assert_eq!(
                    returned(resume(&mut m, core, ticket)),
                    [RETURN_ERESUME, 0, 0, 0]
                );
                continue;
            } else {
                // A page that no call uses.
                let free = (2..18)
                    .find(|p| !away.iter().any(|a| a.slot == *p) && !running.contains(&Some(*p)));
                let slot = free.unwrap();
                let session = sessions[r.below(sessions.len())];
                let mut params = vec![];
                for _ in 0..r.below(5) {
                    params.push(match r.below(4) {
                        0 => value(1 + r.below(3) as u64, r.next(), 1),
                        1 => [r.below(16) as u64, 0, 9, 1],
                        _ => buffer(
                            1 + r.below(3) as u64,
                            r.below(0x7000) as u64,
                            r.below(0x3000) as u64,
                            1 + r.below(3) as u64,
                        ),
                    });
                }
                let words = match r.below(8) {
                    0 | 1 => open_of(UUID, &params),
                    2 | 3 => invoke(session, r.next() as u32, &params),
                    4 => close(session),
                    5 | 6 => message(
                        CMD_REGISTER_SHM,
                        &[[ATTR_PAGE_LIST, page(1), 30 * PAGE, 1 + r.below(3) as u64]],
                    ),
                    _ => message(
                        CMD_UNREGISTER_SHM,
                        &[[ATTR_RMEM_INPUT, 0, 0, 1 + r.below(3) as u64]],
                    ),
                };
                m.linux.memory[slot] = [step; PAGE_WORDS];
                m.linux.memory[slot][..words.len()].copy_from_slice(&words);
                m.lay_list(&[1], 30);
                let function = if r.below(12) == 0 {
                    CALL_WITH_ARG
                } else {
                    CALL_WITH_RPC_ARG
                };
                (m.enter(core, at(function, page(slot))), slot)
            };
            running[core] = None;
            // Only its own message was written.
            for (p, _, _) in &m.linux.writes {
                assert_eq!(*p, page(slot));
            }
            let kind = match next {
                Next::User { ttbr } => {
                    assert!([1, 2].contains(&(ttbr >> 48)));
                    assert_eq!(m.frames[core].pstate & !USER_BITS, 0);
                    running[core] = Some(slot);
                    1
                }
                Next::Return([RETURN_RPC_FOREIGN_INTR, 0, 0, ticket]) => {
                    assert!(m.linux.writes.is_empty());
                    assert!(!away.iter().any(|a| a.ticket == ticket) && !old.contains(&ticket));
                    away.push(Away { ticket, slot });
                    2
                }
                Next::Return([RETURN_RPC_CMD, 0, 0, ticket]) => {
                    assert_eq!((m.linux.writes.len(), m.linux.writes[0].2), (1, 8));
                    assert!(!away.iter().any(|a| a.ticket == ticket) && !old.contains(&ticket));
                    away.push(Away { ticket, slot });
                    3
                }
                Next::Return(OK) => {
                    assert_eq!((m.linux.writes.len(), m.linux.writes[0].1), (1, 8));
                    let words = m.linux.memory[slot];
                    if words[0] as u32 == CMD_OPEN_SESSION && words[2] >> 32 == 0 {
                        sessions.push(words[1] as u32);
                    }
                    0x1_0000_0000 | words[2] >> 32
                }
                Next::Return([code, 0, 0, 0]) => {
                    assert!(m.linux.writes.is_empty());
                    assert!([RETURN_ETHREAD_LIMIT, RETURN_EBADADDR, RETURN_EBADCMD].contains(&code));
                    code as u64
                }
                Next::Return(r) => panic!("{r:x?}"),
            };
            for (i, p) in before.iter().enumerate() {
                assert!(i == slot || i < 18 || *p == m.linux.memory[i], "page {i}");
            }
            assert!(running.iter().flatten().count() <= 1);
            *results.entry(kind).or_insert(0) += 1;
        }
        for seen in [
            1,
            2,
            3,
            1 << 32,
            1 << 32 | TARGET_DEAD as u64,
            1 << 32 | TEE_ERROR_BUSY as u64,
        ] {
            assert!(
                results.contains_key(&seen),
                "{seen:#x} never came: {results:x?}"
            );
        }

        // In the end all calls can be brought to an end, nothing is held, and the TA works.
        for (core, slot) in running.iter_mut().enumerate() {
            if slot.is_some() {
                let mut next = m.trap(core, SVC, finish(SUCCESS, 1, &[]));
                while let Next::User { .. } = next {
                    next = m.trap(core, SVC, finish(SUCCESS, 1, &[]));
                }
                drain(&mut m, next, &mut away);
            }
        }
        for _ in 0..200 {
            let Some(a) = (!away.is_empty()).then(|| away.remove(0)) else {
                break;
            };
            let mut next = resume(&mut m, 0, a.ticket);
            while let Next::User { .. } = next {
                next = m.trap(0, SVC, finish(SUCCESS, 1, &[]));
            }
            drain(&mut m, next, &mut away);
        }
        assert!(away.is_empty());
        for cookie in 1..=3 {
            m.unregister(cookie);
            assert_eq!(m.unregister(cookie), BAD_PARAMETERS);
        }
        assert_eq!(shared_pages(&m), 0);
    }
}

fn drain(m: &mut Machine, next: Next, away: &mut Vec<Away>) {
    let r = returned(next);
    if r[0] != RETURN_OK {
        assert!(r[0] == RETURN_RPC_CMD || r[0] == RETURN_RPC_FOREIGN_INTR);
        assert!(m.linux.writes.len() <= 1);
        away.push(Away {
            ticket: r[3],
            slot: 0,
        });
    }
}
