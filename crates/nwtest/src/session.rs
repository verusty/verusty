//! Tests with a TA: sessions, and calls that leave the secure world before they are done.
//!
//! A call can stop in the middle, because of an interrupt or because it wants something from the normal world. Linux
//! gets a ticket, and brings it back to go on. `Call` is such a call, step by step. After each step it compares the
//! message with a copy, so nothing may change there that is not part of an answer or a request.
//!
//! With OP-TEE the TA is one for tests in its kernel, which needs nothing loaded. One of its commands holds a mutex for
//! a while. So there, too, a call waits until another one is done, and is woken by it.
use crate::arch;
use crate::console::println;
use crate::ffa;
use crate::framework::{check, TestError, TestResult};
use crate::hostile::{unknown_uuid, NOT_NORMAL};
use crate::message::*;
use crate::second_core::{self, *};
use crate::smc::{self, call, leaks, Answer};
use crate::tests::*;
use core::fmt::Display;
use core::sync::atomic::{fence, Ordering::SeqCst};

/// The TA of OP-TEE, d96a5b40-c3e5-21e3-8794-1002a5d5c61b.
const INVOKE_TESTS: [u8; 16] = [
    0xd9, 0x6a, 0x5b, 0x40, 0xc3, 0xe5, 0x21, 0xe3, 0x87, 0x94, 0x10, 0x02, 0xa5, 0xd5, 0xc6, 0x1b,
];
const TA: [u8; 16] = if VERUSTY { TEST_TA } else { INVOKE_TESTS };

// Commands of the test TA, see docs/TA.md.
const ADD: u32 = 0;
const INVERT: u32 = 1;
const INVERT_IN_PLACE: u32 = 2;
const DESCRIBE: u32 = 3;
const SPIN: u32 = 4;
const SESSION: u32 = 5;
const HOSTILE: u32 = 7;
/// Of `HOSTILE`: a crash, as the TA reads an address of the kernel.
const CRASH: u64 = 16;
/// Of `HOSTILE`: a text that imitates the kernel.
const FALSE_PANIC: u64 = 10;
/// Of `HOSTILE`: the system instruction with the number in b.
const SYSTEM: u64 = 38;
// Commands of the TA of OP-TEE.
const TESTS_PARAMS: u32 = 1;
const TESTS_MUTEX: u32 = 7;

/// How long a call computes that has to be interrupted a few times. The test TA counts in millions of steps.
const LONGEST: u64 = if VERUSTY { 1 } else { 8_000_000 };
const LONG: u64 = if VERUSTY { 1 } else { 1_000_000 };
/// Nothing for the test TA, which still loads and checks its registers.
const SHORT: u64 = if VERUSTY { 0 } else { 100_000 };

/// Everybody has a page for messages, and a copy of it.
const PLACES: u64 = 24;
/// For calls that nobody interrupts, in between.
const ASIDE: u64 = PLACES - 1;

const COOKIE: u64 = 0x5e55_1000_0000_0001;
const COOKIES: [u64; 3] = [COOKIE, COOKIE + 1, COOKIE + 2];
/// Never registered. By FF-A this is no handle that somebody could have, as the page in it is no normal memory.
const NO_COOKIE: u64 = 0x5e55_1000_0000_00ff;
/// The handle of NULL by FF-A.
const NO_MEMORY: u64 = u64::MAX;
const NULL: [u64; 4] = if FFA {
    [ATTR_RMEM_IN, 0, 0, NO_MEMORY]
} else {
    [ATTR_TMEM_IN, 0, 0, 0]
};

// ---- Waiting and waking. The two cores share these words.

const WOKEN: u64 = SHARED + PAGE;

fn wake(key: u64) {
    write(WOKEN + 8 * (key % 512), 1);
    fence(SeqCst);
}

/// Whether somebody has sent this key since the last time.
fn was_woken(key: u64) -> bool {
    let at = WOKEN + 8 * (key % 512);
    let woken = read(at) != 0;
    if woken {
        write(at, 0);
        fence(SeqCst);
    }
    woken
}

// ---- One call, step by step

#[derive(Clone, Copy, PartialEq)]
enum Step {
    Ended(Got),
    /// By an interrupt. It can go on at once.
    Interrupted,
    /// It wants to go on once this key was sent.
    Waits(u64),
    /// It wants us to send this key.
    Wakes(u64),
}

impl Display for Step {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        match self {
            Step::Ended(got) => write!(f, "{got}"),
            Step::Interrupted => write!(f, "interrupted"),
            Step::Waits(key) => write!(f, "waits for {key}"),
            Step::Wakes(key) => write!(f, "wakes {key}"),
        }
    }
}

struct Call {
    /// Number of its page at WAITING.
    place: u64,
    /// Where the second message begins, for requests.
    second: u64,
    step: Step,
    ticket: u32,
}

const fn page_of(place: u64) -> u64 {
    WAITING + 2 * PAGE * place
}

fn copy_of(place: u64) -> u64 {
    COPIES + PAGE * place
}

/// Whether word `n` of a message, counted from its start, may change because the TA has an output there.
fn is_output(at: u64, n: u64) -> bool {
    if n < 4 || n - 4 >= 4 * (read(at + 24) >> 32) {
        return false;
    }
    match (read(at + 32 * (n / 4)) & 0xff, n % 4) {
        (2 | 3, 1 | 2) => true,
        (6 | 7 | 10 | 11, 2) => true,
        // OP-TEE has a third word for a value.
        (2 | 3, 3) => !VERUSTY,
        _ => false,
    }
}

impl Call {
    fn start(place: u64, m: &Message) -> Result<Call, TestError> {
        Self::start_by(Way::RpcArg, place, m)
    }

    /// `way` may name registered memory, if that is the page of this place.
    fn start_by(way: Way, place: u64, m: &Message) -> Result<Call, TestError> {
        debug_assert!(place < PLACES);
        m.put(page_of(place));
        Self::send(way, place)
    }

    /// The same with the message that lies there.
    fn send(way: Way, place: u64) -> Result<Call, TestError> {
        let at = page_of(place);
        let num_params = (read(at + 24) >> 32).min(127);
        let mut call = Call {
            place,
            second: at + message_size(num_params),
            step: Step::Interrupted,
            ticket: 0,
        };
        call.copy();
        call.take(begin(way, at))?;
        Ok(call)
    }

    /// Goes on, whatever it waits for.
    fn resume(&mut self) -> TestResult {
        self.resume_with([0; 7])
    }

    /// The same with these in x1 to x7. x3 is the ticket.
    fn resume_with(&mut self, mut x: [u64; 7]) -> TestResult {
        x[2] = x[2] << 32 | self.ticket as u64;
        self.take(resume(&x))
    }

    fn copy(&self) {
        for n in 0..PAGE / 8 {
            write(
                copy_of(self.place) + 8 * n,
                read(page_of(self.place) + 8 * n),
            );
        }
    }

    /// What the call wants now. All other requests of OP-TEE are served here.
    fn take(&mut self, mut a: Answer) -> TestResult {
        let mut served = 0;
        self.step = loop {
            let command = a.w(0) == RPC_COMMAND && read32(self.second) == 4;
            match a.w(0) {
                OK => break Step::Ended(Got::read(page_of(self.place))),
                RPC_INTERRUPT => break Step::Interrupted,
                _ if command => {
                    let key = read(self.second + 48);
                    break match read(self.second + 40) {
                        0 => Step::Waits(key),
                        1 => Step::Wakes(key),
                        other => {
                            println!("nwtest: note a notification with {other:#x}");
                            return Err(TestError::Failed);
                        }
                    };
                }
                _ if !VERUSTY && is_request(&a) && served < 1000 => {
                    served += 1;
                    a = serve(&a, Some(self.second));
                }
                code => break Step::Ended(Refused(code)),
            }
        };
        self.ticket = a.w(3);
        self.compare(&a, served > 0);
        self.copy();
        Ok(())
    }

    /// Only the answer or the request may have changed.
    fn compare(&self, a: &Answer, asked: bool) {
        let at = page_of(self.place);
        let old = |n: u64| read(copy_of(self.place) + 8 * n);
        let second = (self.second - at) / 8;
        for n in 0..PAGE / 8 {
            let (was, is) = (old(n), read(at + 8 * n));
            let request = (second..second + if VERUSTY { 8 } else { RPC_SIZE / 8 }).contains(&n);
            let half = |low: bool| {
                if low {
                    was >> 32 == is >> 32
                } else {
                    was as u32 == is as u32
                }
            };
            let open = old(0) as u32 == CMD_OPEN;
            let fine = is == was
                || match self.step {
                    _ if asked && request => true,
                    // OP-TEE writes its answer or a request, and can be interrupted after that.
                    Step::Interrupted if !VERUSTY => n < second || request,
                    Step::Interrupted | Step::Ended(Refused(_)) => false,
                    Step::Waits(_) | Step::Wakes(_) => request,
                    Step::Ended(got) => match n {
                        1 => open && half(true),
                        2 => half(false),
                        3 => half(true),
                        _ => (matches!(got, Said(_)) || !VERUSTY) && is_output(at, n),
                    },
                };
            let known = |half: u32| half == was as u32 || half == (was >> 32) as u32;
            if !fine || leaks(is, known) && is != was {
                smc::violation(
                    a.before.x[0],
                    format_args!(
                        "{}, and word {n} of the message is {is:#x}, was {was:#x}",
                        self.step
                    ),
                );
            }
        }
        if let (true, Step::Waits(key) | Step::Wakes(key)) = (VERUSTY, self.step) {
            let send = matches!(self.step, Step::Wakes(_)) as u64;
            let want = [4, 0, 0, pair(0, 1), ATTR_VALUE_IN, send, key, 0];
            if (0..8).any(|n| read(self.second + 8 * n) != want[n as usize])
                || !(1..=8).contains(&key)
            {
                smc::violation(a.before.x[0], format_args!("the request is not {want:x?}"));
            }
        }
        if let Step::Ended(got @ (Done(ret) | Said(ret))) = self.step {
            let (session, origin) = (read32(at + 8), read32(at + 24));
            let of_open = old(0) as u32 != CMD_OPEN || (session != 0) == (ret == SUCCESS);
            if !of_open || VERUSTY && got == Done(ret) && origin != ORIGIN_TEE {
                smc::violation(
                    a.before.x[0],
                    format_args!("{got}, session {session:#x}, origin {origin:#x}"),
                );
            }
        }
    }

    /// One step on, if that is possible now.
    fn advance(&mut self) -> TestResult {
        match self.step {
            Step::Ended(_) => Ok(()),
            Step::Interrupted => self.resume(),
            Step::Wakes(key) => {
                wake(key);
                self.resume()
            }
            Step::Waits(key) if was_woken(key) => self.resume(),
            Step::Waits(_) => Ok(()),
        }
    }

    /// Runs to the end. If it waits, then for the other core.
    fn finish(&mut self) -> Result<Got, TestError> {
        let late = after(5000);
        let mut interrupts = 0;
        loop {
            match self.step {
                Step::Ended(got) => return Ok(got),
                Step::Interrupted => interrupts += 1,
                _ => {}
            }
            if interrupts == 60 {
                // The machine may be so slow that the call does not get far between two of them.
                arch::interrupt_after(None);
            }
            check!(!late(), "a call never ends, it {}", self.step);
            self.advance()?;
        }
    }

    /// Word `i` of parameter `n`.
    fn param(&self, n: u64, i: u64) -> u64 {
        read(page_of(self.place) + message_size(n) + 8 * i)
    }

    fn is_ended(&self) -> bool {
        matches!(self.step, Step::Ended(_))
    }

    fn expect(&self, name: &dyn Display, want: Step) -> TestResult {
        check!(self.step == want, "{name}: {}, expected: {want}", self.step);
        Ok(())
    }

    fn expect_waits(&self, name: &dyn Display) -> Result<u64, TestError> {
        match self.step {
            Step::Waits(key) => Ok(key),
            step => {
                println!("nwtest: note {name}: {step}, and does not wait");
                Err(TestError::Failed)
            }
        }
    }
}

/// Runs calls on this core until all have ended, each a step at a time.
fn finish_all(calls: &mut [Call]) -> TestResult {
    let late = after(20000);
    while !calls.iter().all(Call::is_ended) {
        check!(!late(), "some calls never end");
        for call in calls.iter_mut() {
            call.advance()?;
        }
    }
    Ok(())
}

// ---- Good calls

/// Runs one call to its end, without interrupts.
fn run(way: Way, m: &Message) -> Result<Call, TestError> {
    let mut call = Call::start_by(way, ASIDE, m)?;
    call.finish()?;
    Ok(call)
}

fn expect(name: &dyn Display, m: &Message, want: Got) -> TestResult {
    run(Way::RpcArg, m)?.expect(name, Step::Ended(want))
}

fn open() -> Result<u32, TestError> {
    expect(&"open", &Message::open(TA), Said(SUCCESS))?;
    Ok(read32(page_of(ASIDE) + 8))
}

fn close(session: u32) -> TestResult {
    expect(&"close", &Message::close(session), Done(SUCCESS))
}

fn add_message(session: u32, a: u64, b: u64) -> Message {
    let command = if VERUSTY { ADD } else { TESTS_PARAMS };
    Message::invoke(session, command, &[[ATTR_VALUE_INOUT, a, b, 0]])
}

fn add_is_right(call: &Call, a: u64, b: u64) -> TestResult {
    call.expect(&"add", Step::Ended(Said(SUCCESS)))?;
    let (x, y) = (call.param(0, 1), call.param(0, 2));
    let want = (a + b, if VERUSTY { a - b } else { b });
    check!((x, y) == want, "{a} and {b} became {x:#x} and {y:#x}");
    Ok(())
}

/// The session is there, and the TA works.
fn add(session: u32) -> TestResult {
    add_is_right(
        &run(Way::RpcArg, &add_message(session, 1000, 58))?,
        1000,
        58,
    )
}

fn long_message(session: u32, amount: u64) -> Message {
    if VERUSTY {
        let input = [ATTR_VALUE_IN, amount, 0, 0];
        Message::invoke(session, SPIN, &[input, [ATTR_VALUE_OUT, 0, 0, 0]])
    } else {
        // Holds the mutex and counts.
        let input = [ATTR_VALUE_IN, 0, amount, 0];
        Message::invoke(session, TESTS_MUTEX, &[input, [ATTR_VALUE_OUT, 0, 0, 0]])
    }
}

/// The TA says whether it had all registers and was alone. Returns its checksum, or 0 for OP-TEE.
fn long_is_right(call: &Call) -> Result<u64, TestError> {
    call.expect(&"a long call", Step::Ended(Said(SUCCESS)))?;
    let (sum, good) = (call.param(1, 1), call.param(1, 2));
    check!(good == 1, "the TA saw something wrong: {good:#x}");
    Ok(if VERUSTY { sum } else { 0 })
}

/// A long call that an interrupt has stopped while it was at work. The next steps are without interrupts.
fn start_long(place: u64, session: u32) -> Result<Call, TestError> {
    arch::interrupt_after(Some(300));
    let mut call = Call::start(place, &long_message(session, LONGEST))?;
    for _ in 0..3 {
        call.expect(&"a long call", Step::Interrupted)?;
        call.resume()?;
    }
    arch::interrupt_after(None);
    call.expect(&"a long call", Step::Interrupted)?;
    Ok(call)
}

/// Any call of a TA, which is stopped before the TA has done anything.
fn start_stopped(place: u64, m: &Message) -> Result<Call, TestError> {
    arch::interrupt_after(Some(0));
    let call = Call::start(place, m);
    arch::interrupt_after(None);
    let call = call?;
    call.expect(&"an interrupt at the start", Step::Interrupted)?;
    Ok(call)
}

fn register(cookie: u64, offset: u64, size: u64, pages: impl Iterator<Item = u64>) -> TestResult {
    if FFA {
        return ffa::register(cookie, offset, size, pages);
    }
    put_list(LISTS, pages);
    expect(
        &"register",
        &Message::register(LISTS + offset, size, cookie),
        Done(SUCCESS),
    )
}

/// The end of each test: the TA still works for others, and so does all else.
fn all_is_well() -> TestResult {
    arch::interrupt_after(None);
    let session = open()?;
    add(session)?;
    close(session)?;
    good_calls()
}

// ---- The tests

pub fn session_open_use_close() -> TestResult {
    let page = page_of(ASIDE);
    register(COOKIE, 0, PAGE, pages(page, 1))?;
    for way in [Way::RpcArg, Way::Registered(COOKIE, 0)] {
        let first = open()?;
        let second = open()?;
        check!(first != second, "two sessions have the number {first:#x}");
        for (n, session) in [first, second, first, second].into_iter().enumerate() {
            let (a, b) = (7000 + n as u64, 3 * n as u64);
            add_is_right(&run(way, &add_message(session, a, b))?, a, b)?;
        }
        // The TA itself refuses these.
        expect(
            &"unknown command",
            &Message::invoke(first, 0x7777, &[]),
            Said(BAD_PARAMETERS),
        )?;
        let m = Message::invoke(first, add_message(0, 0, 0).func, &[]);
        expect(&"without parameters", &m, Said(BAD_PARAMETERS))?;
        run(way, &Message::close(first))?.expect(&"close", Step::Ended(Done(SUCCESS)))?;
        expect(
            &"use after close",
            &add_message(first, 1, 1),
            Done(BAD_PARAMETERS),
        )?;
        expect(&"close twice", &Message::close(first), Done(ITEM_NOT_FOUND))?;
        add(second)?;
        close(second)?;
    }
    unregister(COOKIE)?;
    all_is_well()
}

/// Numbers near that of an open session. Each of them names nothing.
pub fn guessed_sessions() -> TestResult {
    let session = open()?;
    let near = (0..32).map(|bit| session ^ 1 << bit);
    let odd = [
        0,
        session + 1,
        session.wrapping_sub(1),
        !session,
        session << 8,
        session.swap_bytes(),
        u32::MAX,
    ];
    for guess in near.chain(odd).filter(|&guess| guess != session) {
        expect(
            &format_args!("use session {guess:#x}"),
            &add_message(guess, 1, 1),
            Done(BAD_PARAMETERS),
        )?;
        expect(
            &format_args!("close session {guess:#x}"),
            &Message::close(guess),
            Done(ITEM_NOT_FOUND),
        )?;
    }
    add(session)?;
    close(session)?;
    all_is_well()
}

/// The pages of the buffer are not neighbours, and it begins inside of the first one.
const SCATTERED: [u64; 4] = [DATA + 5 * PAGE, DATA, DATA + 9 * PAGE, DATA + 2 * PAGE];

fn byte_at(offset: u64) -> u64 {
    SCATTERED[(offset / PAGE) as usize] + offset % PAGE
}

fn read_byte(at: u64) -> u8 {
    (read(at & !7) >> (8 * (at & 7))) as u8
}

/// A buffer in registered memory. All bytes reach the TA, and no byte around it changes.
pub fn memory_for_a_ta() -> TestResult {
    const OFFSET: u64 = 0x123;
    const SIZE: u64 = 4 * PAGE - OFFSET - 5;
    let session = open()?;
    register(COOKIE, OFFSET, SIZE, SCATTERED.into_iter())?;
    let word = |n: u64| (n + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let byte = |offset: u64| (word(offset / 8) >> (8 * (offset % 8))) as u8;
    for (from, size) in [
        (0, 1),
        (5, 300),
        (PAGE - OFFSET - 1, 2),
        (77, 2 * PAGE),
        (0, SIZE),
        (SIZE - 1, 1),
    ] {
        for n in 0..4 * PAGE / 8 {
            write(byte_at(8 * n), word(n));
        }
        let command = if VERUSTY {
            INVERT_IN_PLACE
        } else {
            TESTS_PARAMS
        };
        let m = Message::invoke(session, command, &[[ATTR_RMEM_INOUT, from, size, COOKIE]]);
        expect(&format_args!("{size} bytes at {from}"), &m, Said(SUCCESS))?;
        let mine = OFFSET + from..OFFSET + from + size;
        let sum = mine.clone().fold(0u8, |sum, n| sum.wrapping_add(byte(n)));
        for n in 0..4 * PAGE {
            let want = match () {
                _ if !mine.contains(&n) => byte(n),
                _ if VERUSTY => !byte(n),
                // This one writes the sum into the first byte.
                _ if n == mine.start => sum,
                _ => byte(n),
            };
            let got = read_byte(byte_at(n));
            check!(
                got == want,
                "{size} bytes at {from}: byte {n} is {got:#x}, expected {want:#x}"
            );
        }
        let after = read(page_of(ASIDE) + 48);
        check!(
            after == size,
            "{size} bytes at {from}: the size is now {after}"
        );
    }
    if VERUSTY {
        // One part of the memory is read and another one written.
        for (room, code) in [(499, SHORT_BUFFER), (500, SUCCESS), (600, SUCCESS)] {
            for n in 0..4 * PAGE / 8 {
                write(byte_at(8 * n), word(n));
            }
            const TO: u64 = PAGE;
            let input = [ATTR_RMEM_IN, 10, 500, COOKIE];
            let output = [ATTR_RMEM_OUT, TO, room, COOKIE];
            let m = Message::invoke(session, INVERT, &[input, output]);
            expect(&format_args!("500 bytes into {room}"), &m, Said(code))?;
            let size = read(page_of(ASIDE) + 32 + 32 + 16);
            check!(size == 500, "500 bytes into {room}: the size is now {size}");
            for n in 0..4 * PAGE {
                let from_input = (OFFSET + TO..OFFSET + TO + 500).contains(&n) && code == SUCCESS;
                let want = if from_input {
                    !byte(n - TO + 10)
                } else {
                    byte(n)
                };
                let got = read_byte(byte_at(n));
                check!(
                    got == want,
                    "500 bytes into {room}: byte {n} is {got:#x}, expected {want:#x}"
                );
            }
        }
    }
    close(session)?;
    unregister(COOKIE)?;
    all_is_well()
}

/// Stopped again and again, and all registers of both sides survive. `smc::call` looks at ours after each step.
pub fn interrupted_call() -> TestResult {
    let session = open()?;
    let quiet = run(Way::RpcArg, &long_message(session, LONGEST / 2 + 1))?;
    let sum = long_is_right(&quiet)?;
    let mut all = 0;
    for microseconds in [100, 250, 600, 1500] {
        arch::interrupt_after(Some(microseconds));
        let mut call = Call::start(0, &long_message(session, LONGEST / 2 + 1))?;
        let mut interrupts = 0;
        while call.step == Step::Interrupted {
            interrupts += 1;
            if interrupts == 60 {
                arch::interrupt_after(None);
            }
            call.resume()?;
        }
        let got = long_is_right(&call)?;
        check!(
            got == sum,
            "the checksum is {got:#x}, without interrupts {sum:#x}"
        );
        println!("nwtest: note every {microseconds} us: {interrupts} interrupts");
        all += interrupts;
    }
    check!(all >= 10, "only {all} interrupts");
    // Opening and closing can be interrupted as well.
    arch::interrupt_after(Some(0));
    let mut call = Call::start(1, &Message::open(TA))?;
    call.expect(&"open", Step::Interrupted)?;
    check!(
        call.finish()? == Said(SUCCESS),
        "an interrupted open: {}",
        call.step
    );
    let other = read32(page_of(1) + 8);
    arch::interrupt_after(Some(0));
    let mut call = Call::start(1, &Message::close(other))?;
    if VERUSTY {
        call.expect(&"close", Step::Interrupted)?;
    }
    check!(
        call.finish()? == Done(SUCCESS),
        "an interrupted close: {}",
        call.step
    );
    close(session)?;
    all_is_well()
}

/// The same on the second core: Linux gets its registers back there as well, and the TA has the right ones.
pub fn interrupted_call_on_the_second_core() -> TestResult {
    second_core::run(interrupted_call)?;
    all_is_well()
}

/// A core goes off after an interrupt has stopped a call there. The call stays open with all that it uses, and can end on
/// any other core. Then the first one comes back, and runs a TA again.
pub fn core_off_during_a_call() -> TestResult {
    let session = open()?;
    let page = page_of(0);
    register(COOKIE, 0, PAGE, pages(page, 1))?;
    long_message(session, LONGEST).put(page);
    let mut call = Err(TestError::Failed);
    second_core::run(|| {
        arch::interrupt_after(Some(300));
        call = Call::send(Way::Registered(COOKIE, 0), 0);
        arch::interrupt_after(None);
        Ok(())
    })?;
    let mut call = call?;
    call.expect(&"a long call", Step::Interrupted)?;
    second_core::off()?;
    if FFA {
        let w = ffa::take_back(COOKIE);
        check!(w == ffa::failed(ffa::DENIED), "memory of a call: {w:x?}");
    } else if VERUSTY {
        let m = Message::unregister(COOKIE);
        expect(&"memory of a call", &m, Done(BUSY))?;
    }
    call.resume()?;
    call.finish()?;
    long_is_right(&call)?;
    unregister(COOKIE)?;
    second_core::run(|| add(session))?;
    close(session)?;
    all_is_well()
}

fn expect_no_ticket(ticket: u64) -> TestResult {
    let w0 = resume(&[0, 0, ticket, 0, 0, 0, 0]).w(0);
    check!(w0 == ERESUME, "resumed with ticket {ticket:#x}: {w0:#x}");
    Ok(())
}

/// Numbers that were never given out, while a call is suspended.
pub fn forged_tickets() -> TestResult {
    let session = open()?;
    let mut call = start_long(0, session)?;
    let good = call.ticket;
    let near = (0..32).map(|bit| good ^ 1 << bit);
    let odd = [
        0,
        good + 1,
        good.wrapping_sub(1),
        !good,
        good << 16,
        good.swap_bytes(),
        session,
        u32::MAX,
    ];
    for (n, guess) in near.chain(odd).filter(|&guess| guess != good).enumerate() {
        expect_no_ticket(guess as u64)?;
        // Only the low half counts.
        expect_no_ticket((n as u64) << 32 | guess as u64)?;
    }
    check!(
        call.ticket == good && read32(page_of(0) + 20) == UNTOUCHED,
        "the message was used"
    );
    // The good one with junk in the upper half.
    call.resume_with([0, 0, 0xdead_beef, 0, 0, 0, 0])?;
    call.finish()?;
    long_is_right(&call)?;
    // It counts once.
    expect_no_ticket(good as u64)?;
    close(session)?;
    all_is_well()
}

/// What Linux brings to a resume besides the ticket means nothing, nor what is in the message of the request.
pub fn answers_to_requests() -> TestResult {
    let session = open()?;
    let junk = [
        u64::MAX,
        SECURE,
        0,
        0x8000_0000,
        1,
        0xffff_0000_ffff_0004,
        !0 << 63,
    ];
    let mut first = start_long(0, session)?;
    first.resume_with(junk)?;
    // Without interrupts it would end here.
    if !first.is_ended() {
        first.finish()?;
    }
    long_is_right(&first)?;

    let mut first = start_long(0, session)?;
    let mut second = Call::start(1, &long_message(session, LONG))?;
    let mut random = Random(SEED);
    let key = second.expect_waits(&"the second call")?;
    for round in 0..20 {
        // The answer is all junk, and one time an error in its proper place.
        for n in 0..RPC_SIZE / 8 {
            write(
                second.second + 8 * n,
                if round % 4 == 3 { 0 } else { random.next() },
            );
        }
        write32(
            second.second + 20,
            if round % 2 == 1 {
                OUT_OF_MEMORY
            } else {
                SUCCESS
            },
        );
        second.copy();
        second.resume_with(core::array::from_fn(
            |n| if n == 2 { 0 } else { random.next() },
        ))?;
        let again = second.expect_waits(&"after a wrong answer")?;
        check!(again == key, "it waits for {again}, before for {key}");
    }
    first.resume()?;
    while let Step::Wakes(key) = first.step {
        wake(key);
        for n in 0..RPC_SIZE / 8 {
            write(first.second + 8 * n, random.next());
        }
        first.copy();
        first.resume_with(junk)?;
    }
    long_is_right(&first)?;
    check!(was_woken(key), "nobody has woken the second call");
    second.resume_with(junk)?;
    second.finish()?;
    long_is_right(&second)?;
    close(session)?;
    all_is_well()
}

/// Linux can resume a call too early. It waits again, and whoever is in the TA stays alone.
pub fn waiter_without_wake_up() -> TestResult {
    let session = open()?;
    let mut first = start_long(0, session)?;
    let mut second = Call::start(1, &long_message(session, LONG))?;
    let key = second.expect_waits(&"the second call")?;
    for _ in 0..50 {
        second.resume()?;
        let again = second.expect_waits(&"without a wake-up")?;
        check!(again == key, "it waits for {again}, before for {key}");
    }
    // The first one goes on in between.
    arch::interrupt_after(Some(300));
    first.resume()?;
    arch::interrupt_after(None);
    first.expect(&"the first call", Step::Interrupted)?;
    second.resume()?;
    second.expect_waits(&"while the first goes on")?;
    first.resume()?;
    first.expect(&"the end of the first call", Step::Wakes(key))?;
    // Before the first one has its answer, the second may already go on.
    second.resume()?;
    second.finish()?;
    long_is_right(&second)?;
    first.finish()?;
    long_is_right(&first)?;
    was_woken(key);
    close(session)?;
    all_is_well()
}

/// A session is closed while a call uses it. The close waits, and the call gets its answer.
pub fn close_during_a_call() -> TestResult {
    let session = open()?;
    let mut calls = [
        start_long(0, session)?,
        Call::start(1, &Message::close(session))?,
    ];
    calls[1].expect_waits(&"close")?;
    finish_all(&mut calls)?;
    long_is_right(&calls[0])?;
    calls[1].expect(&"close", Step::Ended(Done(SUCCESS)))?;
    expect(
        &"use after close",
        &add_message(session, 1, 1),
        Done(BAD_PARAMETERS),
    )?;
    if !VERUSTY {
        return all_is_well();
    }

    // With others that wait for the same session, and one that opens a new one. Who comes first wins.
    for close_first in [true, false] {
        let session = open()?;
        let other = open()?;
        let mut calls = [
            start_long(0, session)?,
            Call::start(1, &Message::close(session))?,
            Call::start(2, &add_message(session, 9, 4))?,
            Call::start(3, &Message::open(TA))?,
            Call::start(4, &Message::close(session))?,
        ];
        for call in &calls[1..] {
            call.expect_waits(&"a call for a busy TA")?;
        }
        if !close_first {
            calls.swap(1, 2);
        }
        // All have been woken when the first call ends, and then come in this order.
        finish_all(&mut calls[..1])?;
        finish_all(&mut calls)?;
        long_is_right(&calls[0])?;
        let [_, one, two, open, last] = calls;
        let (closing, using) = if close_first { (one, two) } else { (two, one) };
        closing.expect(&"close", Step::Ended(Done(SUCCESS)))?;
        if close_first {
            using.expect(&"use after close", Step::Ended(Done(BAD_PARAMETERS)))?;
        } else {
            add_is_right(&using, 9, 4)?;
        }
        open.expect(&"open", Step::Ended(Said(SUCCESS)))?;
        last.expect(&"the second close", Step::Ended(Done(ITEM_NOT_FOUND)))?;
        let new = read32(page_of(3) + 8);
        check!(
            new != session && new != other,
            "the new session has the number of an old one"
        );
        add(new)?;
        add(other)?;
        close(new)?;
        close(other)?;
    }
    all_is_well()
}

/// One call is in the TA, and all other threads wait for it. More calls are refused, and then all end.
pub fn all_threads_suspended() -> TestResult {
    const MOST: usize = 16;
    // By FF-A nobody says how many there are. The first call without a thread shows it.
    let mut threads = MOST;
    if !FFA {
        threads = call(GET_THREAD_COUNT, &[]).w(1) as usize;
    }
    check!((2..=MOST).contains(&threads), "{threads} threads");
    let full = Step::Ended(Refused(ETHREAD_LIMIT));
    let session = open()?;
    let mut calls: [Call; MOST] = core::array::from_fn(|n| Call {
        place: n as u64,
        second: 0,
        step: Step::Ended(Done(SUCCESS)),
        ticket: 0,
    });
    calls[0] = start_long(0, session)?;
    for n in 1..threads {
        calls[n] = Call::start(n as u64, &long_message(session, LONG))?;
        if FFA && calls[n].step == full {
            threads = n;
            break;
        }
        let key = calls[n].expect_waits(&"one of many calls")?;
        let same = |c: &Call| c.step == Step::Waits(key);
        check!(!calls[..n].iter().any(same), "two calls wait for {key}");
    }
    check!(
        threads == 8 || !VERUSTY && threads >= 2,
        "{threads} threads"
    );
    let calls = &mut calls[..threads];
    for (name, m) in [
        ("open", Message::open(TA)),
        ("use", add_message(session, 1, 1)),
        ("close", Message::close(session)),
        ("register", Message::register(LISTS, PAGE, COOKIE)),
        ("unregister", Message::unregister(COOKIE)),
        ("unknown command", Message::new(0xffff, &[])),
    ] {
        for way in [Way::Arg, Way::RpcArg] {
            let got = run(way, &m)?;
            got.expect(&format_args!("{name} without a free thread"), full)?;
        }
    }
    if FFA {
        ffa::fast_calls()?;
    } else {
        let uid = call(CALLS_UID, &[]).w(0);
        check!(uid == 0x384f_b3e0, "a fast call fails: {uid:#x}");
    }
    finish_all(calls)?;
    for call in calls.iter() {
        long_is_right(call)?;
    }
    close(session)?;
    all_is_well()
}

/// Both cores resume the same call at the same time. One of them gets it.
pub fn race_for_a_ticket() -> TestResult {
    second_core::start()?;
    let session = open()?;
    let mut random = Random(SEED);
    let mut wins = [0u32; 2];
    let (enough, late) = (after(500), after(8000));
    order(RESUME)?;
    while !(late() || enough() && wins.iter().all(|&n| n >= 10)) {
        let mut first = start_stopped(0, &long_message(session, SHORT))?;
        // Each of the two has to be the earlier one sometimes.
        write(TICKET, first.ticket as u64);
        fence(SeqCst);
        let go = read(GO) + 1;
        let (early, wait) = (random.below(2) == 0, random.below(400));
        if early {
            write(GO, go);
        }
        for _ in 0..wait {
            core::hint::spin_loop();
        }
        let a = resume(&[0, 0, first.ticket as u64, 0, 0, 0, 0]);
        if !early {
            write(GO, go);
        }
        fence(SeqCst);
        let stuck = after(5000);
        while read(ANSWERED) != go {
            check!(!stuck(), "the second core got no answer");
        }
        fence(SeqCst);
        let codes = [a.w(0), read(ANSWER) as u32];
        let won = codes.map(|code| code != ERESUME);
        check!(
            won[0] != won[1],
            "both cores resumed one call, and got {codes:x?}"
        );
        wins[won[1] as usize] += 1;
        if won[0] {
            first.take(a)?;
        } else {
            check!(
                codes[1] == OK,
                "the call ended with {:#x} on the second core",
                codes[1]
            );
            first.step = Step::Ended(Got::read(page_of(0)));
        }
        first.finish()?;
        long_is_right(&first)?;
        expect_no_ticket(first.ticket as u64)?;
    }
    order(0)?;
    println!(
        "nwtest: note race for a ticket: {} times the first core, {} times the second",
        wins[0], wins[1]
    );
    check!(
        wins.iter().all(|&n| n >= 10),
        "one core never got it, so there was no race"
    );
    close(session)?;
    all_is_well()
}

/// The second core's part of `race_two_clients`: opens a session, uses it and closes it. False if anything is wrong.
pub fn use_ta(round: u64) -> bool {
    // Runs a call to its end, and wakes or waits for the other core meanwhile.
    let run = |m: &Message| {
        m.put_only(OWN_MESSAGE);
        let second = OWN_MESSAGE + message_size(m.num_params as u64);
        let mut w = plain_begin();
        let late = after(10000);
        while !late() {
            match w[0] {
                OK => return Got::read(OWN_MESSAGE),
                RPC_INTERRUPT => {}
                RPC_COMMAND if read32(second) == 4 => {
                    let key = read(second + 48);
                    if read(second + 40) == 1 {
                        wake(key);
                    } else if !was_woken(key) {
                        continue;
                    }
                }
                code => return Refused(code),
            }
            w = plain_resume(w[3] as u64);
        }
        Refused(UNKNOWN)
    };
    let mut good = run(&Message::open(TA)) == Said(SUCCESS);
    let session = read32(OWN_MESSAGE + 8);
    good &= run(&add_message(session, round, 3)) == Said(SUCCESS)
        && read(OWN_MESSAGE + 40) == round + 3;
    good &= run(&long_message(session, SHORT)) == Said(SUCCESS) && read(OWN_MESSAGE + 80) == 1;
    good & (run(&Message::close(session)) == Done(SUCCESS))
}

/// Both cores use the TA all the time. Each waits for the other one, and wakes it.
pub fn race_two_clients() -> TestResult {
    second_core::start()?;
    let before = (read(USED), read(USED_BADLY));
    order(USE_TA)?;
    let (enough, late) = (after(1000), after(8000));
    let (mut rounds, mut waits) = (0, 0);
    while !(late() || enough() && rounds >= 10 && waits > 0 && read(USED) - before.0 >= 10) {
        let session = run(Way::RpcArg, &Message::open(TA))?;
        session.expect(&"open", Step::Ended(Said(SUCCESS)))?;
        let session = read32(page_of(ASIDE) + 8);
        add(session)?;
        arch::interrupt_after(Some(400));
        let mut call = Call::start(0, &long_message(session, LONG))?;
        waits += matches!(call.step, Step::Waits(_)) as u32;
        call.finish()?;
        long_is_right(&call)?;
        arch::interrupt_after(None);
        close(session)?;
        rounds += 1;
    }
    // Without interrupts now, so that the second core gets to the end of its round.
    let stop = after(10000);
    write(ORDER, (read(ORDER) & !0xff) + 0x100);
    fence(SeqCst);
    while read(SEEN) != read(ORDER) {
        check!(!stop(), "the second core does not end its round");
    }
    let (others, bad) = (read(USED) - before.0, read(USED_BADLY) - before.1);
    println!(
        "nwtest: note two clients: {rounds} and {others} rounds, {waits} long calls had to wait"
    );
    check!(bad == 0, "{bad} rounds of the second core went wrong");
    check!(
        rounds >= 10 && others >= 10 && waits > 0,
        "they did not meet"
    );
    all_is_well()
}

/// One core runs the TA without a pause, and the other one calls meanwhile. A kernel that keeps its lock while the TA
/// runs lets the second core get one call done at most, until the TA stops.
pub fn calls_beside_a_ta() -> TestResult {
    const CALLS: usize = 10;
    // Some 30 ms, in which the second core can do some hundred calls.
    const AMOUNT: u64 = if VERUSTY { 1 } else { 40_000_000 };
    second_core::start()?;
    let session = open()?;
    order(CALL)?;
    let wrong = read(WRONG);
    let mut others = [0; CALLS];
    for n in &mut others {
        let before = read(ROUNDS);
        let call = Call::start(0, &long_message(session, AMOUNT))?;
        *n = read(ROUNDS) - before;
        long_is_right(&call)?;
    }
    order(REST)?;
    let wrong = read(WRONG) - wrong;
    println!("nwtest: note calls beside a TA: {others:?} rounds of the second core");
    check!(wrong == 0, "{wrong} wrong answers for the second core");
    // The host may stop either core for a while, so not each of them counts.
    check!(
        others.iter().filter(|&&n| n >= 100).count() > CALLS / 2,
        "the second core has to wait while the TA runs"
    );
    close(session)?;
    all_is_well()
}

// ---- What only Verusty does. docs/TA.md and docs/ADAPTER.md say why.

/// A call without room for a request could not wait, so it does not get into the TA. All else is answered.
pub fn ta_without_room_for_a_request() -> TestResult {
    // It crashes the TA, so it comes first.
    let dead = dead_session()?;
    let session = open()?;
    for (name, m, want) in [
        ("open", Message::open(TA), NOT_SUPPORTED),
        ("use", add_message(session, 1, 1), NOT_SUPPORTED),
        ("close", Message::close(session), NOT_SUPPORTED),
        (
            "open an unknown TA",
            Message::open(unknown_uuid(1)),
            ITEM_NOT_FOUND,
        ),
        (
            "use no session",
            add_message(session ^ 0x100, 1, 1),
            BAD_PARAMETERS,
        ),
        (
            "close no session",
            Message::close(session ^ 0x100),
            ITEM_NOT_FOUND,
        ),
        ("use a dead session", add_message(dead, 1, 1), TARGET_DEAD),
        ("close a dead session", Message::close(dead), SUCCESS),
    ] {
        run(Way::Arg, &m)?.expect(
            &format_args!("{name} without room"),
            Step::Ended(Done(want)),
        )?;
        add(session)?;
    }
    // While somebody is in the TA, too.
    let mut first = start_long(0, session)?;
    let m = add_message(session, 1, 1);
    run(Way::Arg, &m)?.expect(&"a busy TA without room", Step::Ended(Done(NOT_SUPPORTED)))?;
    first.finish()?;
    long_is_right(&first)?;
    close(session)?;
    all_is_well()
}

/// A session whose TA has crashed.
fn dead_session() -> Result<u32, TestError> {
    // Its memory is not looked at before the crash, so NULL will do.
    let session = open()?;
    expect(&"crash", &crash_message(session), Done(TARGET_DEAD))?;
    expect(
        &"use after a crash",
        &add_message(session, 1, 1),
        Done(TARGET_DEAD),
    )?;
    Ok(session)
}

fn crash_message(session: u32) -> Message {
    let params = [
        [ATTR_VALUE_IN, CRASH, 0, 0],
        NULL,
        [ATTR_VALUE_OUT, 1, 2, 3],
    ];
    Message::invoke(session, HOSTILE, &params)
}

/// A TA prints what looks like a panic of the kernel, and as much as it can at once. scripts/test-nw.py looks for it: there
/// must be one line, with all that is not plain text written as an escape.
pub fn text_of_a_ta() -> TestResult {
    let session = open()?;
    let params = [
        [ATTR_VALUE_IN, FALSE_PANIC, 0, 0],
        NULL,
        [ATTR_VALUE_OUT, 1, 2, 3],
    ];
    let call = run(Way::RpcArg, &Message::invoke(session, HOSTILE, &params))?;
    call.expect(&"a text", Step::Ended(Said(SUCCESS)))?;
    let code = call.param(2, 2);
    check!(code == 0, "the text was refused: {code:#x}");
    close(session)?;
    all_is_well()
}

/// Whether a TA may run the system instruction with this number, for QEMU's largest processor. The number is that of the
/// test TA: L, op0, CRn, CRm, op2, and op1 is 3.
fn is_for_a_ta(number: u64) -> bool {
    let field = |low: u32, bits: u32| number >> low & ((1 << bits) - 1);
    let (read, crn, crm, op2) = (field(13, 1) == 1, field(7, 4), field(3, 4), field(0, 3));
    match (read, field(11, 2), crn, crm, op2) {
        // WFET and WFIT with a time that has passed, so they do not wait.
        (false, 0, 1, 0, 0 | 1) => true,
        // All hints but WFI. WFE is among them.
        (false, 0, 2, ..) => (crm, op2) != (0, 3),
        // CLREX, DSB, DMB, ISB, then SB and the DSB with nXS.
        (false, 0, 3, _, 2 | 4 | 5 | 6) => true,
        (false, 0, 3, 0, 7) | (false, 0, 3, 2 | 6 | 10 | 14, 1) => true,
        // SSBS, DIT and TCO from a constant.
        (false, 0, 4, _, 1 | 2 | 4) => true,
        // NZCV, DIT, SSBS, TCO, then FPCR and FPSR, then TPIDR_EL0.
        (_, 3, 4, 2, 0 | 5 | 6 | 7) | (_, 3, 4, 4, 0 | 1) | (_, 3, 13, 0, 2) => true,
        // Only to read: DCZID_EL0, RNDR and RNDRRS, PMUSERENR_EL0, TPIDRRO_EL0.
        (true, 3, 0, 0, 7) | (true, 3, 2, 4, 0 | 1) => true,
        (true, 3, 9, 14, 0) | (true, 3, 13, 0, 3) => true,
        // CNTFRQ_EL0, CNTPCT_EL0 and CNTPCTSS_EL0. Not the virtual counter.
        (true, 3, 14, 0, 0 | 1 | 5) => true,
        _ => false,
    }
}

/// Every system instruction and register that the architecture has for EL0, each alone: a TA can use what is in the list
/// above, and all others end it. Among those are the counters, although we allow them to our own user space, cache
/// maintenance, and the channel to a debugger.
pub fn system_instructions() -> TestResult {
    // Each one that ends the TA takes a debug build of the kernel 5 ms. Every seventh still has every value of each field.
    let step = if cfg!(debug_assertions) { 7 } else { 1 };
    try_instructions((0..1u64 << 14).step_by(step))
}

/// What a TA can use is a matter of registers that each core has for itself. So the second one gets the same test, with
/// fewer numbers. Among them has to be all that these registers decide: the counters and timers, CTR_EL0, the channel to a
/// debugger, the performance counters, and what the TA may read of the kernel.
pub fn system_instructions_on_the_second_core() -> TestResult {
    const READ: u64 = 1 << 13;
    const REGISTER: u64 = 3 << 11;
    // op0 is 2: MDCCSR_EL0 and DBGDTR_EL0.
    let debugger = [1 << 3, 4 << 3].map(|n| READ | 2 << 11 | n);
    let own = [READ | REGISTER | 1, READ | REGISTER | 13 << 7 | 3];
    // All with CRn 9 and 14.
    let timers = (0..1 << 7).flat_map(|n| [9 << 7, 14 << 7].map(|crn| READ | REGISTER | crn | n));
    let others = (0..1u64 << 14).step_by(if cfg!(debug_assertions) { 211 } else { 31 });
    let all = debugger.into_iter().chain(own).chain(timers).chain(others);
    second_core::run(|| try_instructions(all.clone()))?;
    all_is_well()
}

fn try_instructions(numbers: impl Iterator<Item = u64>) -> TestResult {
    let mut session = open()?;
    let (mut allowed, mut tried) = (0, 0);
    for number in numbers {
        tried += 1;
        let params = [
            [ATTR_VALUE_IN, SYSTEM, number, 0],
            NULL,
            [ATTR_VALUE_OUT, 1, 2, 3],
        ];
        let call = run(Way::RpcArg, &Message::invoke(session, HOSTILE, &params))?;
        let may = is_for_a_ta(number);
        let want = if may {
            Said(SUCCESS)
        } else {
            Done(TARGET_DEAD)
        };
        call.expect(
            &format_args!("system instruction {number:#x}"),
            Step::Ended(want),
        )?;
        allowed += u32::from(may);
        if !may {
            close(session)?;
            session = open()?;
        }
    }
    println!("nwtest: note a TA can use {allowed} of {tried} system instructions");
    close(session)?;
    all_is_well()
}

/// Memory that is not registered, or not all of it, and too much of it. The first wrong parameter decides, and it
/// comes before the session.
pub fn bad_parameters_for_a_ta() -> TestResult {
    let session = open()?;
    // By FF-A only whole pages count.
    let offset = if FFA { 0 } else { 0x100 };
    register(COOKIE, offset, 2 * PAGE, pages(DATA, 3))?;
    register(COOKIES[1], 0, 600 * PAGE, pages(BIG, 600))?;
    let (good, bad) = (Said(SUCCESS), Done(BAD_PARAMETERS));
    let (outside, large) = (Done(SECURITY), Done(OUT_OF_MEMORY));
    // By FF-A Linux's driver names only what it has shared, so memory that we do not know is a matter of room.
    let (unknown, null) = if FFA { (large, bad) } else { (bad, good) };
    const TWO_MB: u64 = 512 * PAGE;
    let memory = |offset, size, cookie| [ATTR_RMEM_IN, offset, size, cookie];
    let cases = [
        (memory(0, 2 * PAGE, COOKIE), good),
        (memory(0, 0, COOKIE), good),
        (memory(2 * PAGE, 0, COOKIE), good),
        (memory(2 * PAGE - 1, 1, COOKIE), good),
        (memory(2 * PAGE, 1, COOKIE), outside),
        (memory(0, 2 * PAGE + 1, COOKIE), outside),
        (memory(1, 2 * PAGE, COOKIE), outside),
        (memory(2 * PAGE + 1, 0, COOKIE), outside),
        (memory(u64::MAX, 1, COOKIE), outside),
        (memory(1, u64::MAX, COOKIE), outside),
        (memory(u64::MAX, u64::MAX, COOKIE), outside),
        (memory(1 << 63, 1 << 63, COOKIE), outside),
        (memory(u64::MAX - 0xff, 0x100, COOKIE), outside),
        (memory(0, PAGE, NO_COOKIE), unknown),
        (memory(0, 0, NO_COOKIE), unknown),
        (memory(0, PAGE, 0), unknown),
        (memory(0, PAGE, COOKIE | 1 << 63), unknown),
        (memory(0, TWO_MB, COOKIES[1]), good),
        (memory(0, TWO_MB + 1, COOKIES[1]), large),
        (memory(1, TWO_MB, COOKIES[1]), large),
        (memory(PAGE - 1, TWO_MB - PAGE + 1, COOKIES[1]), good),
        (memory(PAGE - 1, TWO_MB - PAGE + 2, COOKIES[1]), large),
        (memory(0, 600 * PAGE, COOKIES[1]), large),
        (NULL, good),
        // By address: NULL, whatever its size is, and nothing else. By FF-A nothing.
        ([ATTR_TMEM_IN, 0, 0, 0], null),
        ([ATTR_TMEM_IN, 0, u64::MAX, COOKIE], null),
        ([ATTR_TMEM_IN, DATA, PAGE, 0], bad),
        ([ATTR_TMEM_IN, SECURE, PAGE, 0], bad),
        ([ATTR_TMEM_IN | 0x200, LISTS, PAGE, COOKIE], bad),
        ([ATTR_TMEM_OUT, 1, 0, 0], bad),
        // No type at all.
        ([4, 0, 0, 0], bad),
        ([8, 0, 0, 0], bad),
        ([12, 0, 0, 0], bad),
        ([ATTR_VALUE_IN | 0x100, 0, 0, 0], bad),
    ];
    const FINE: [u64; 4] = [ATTR_VALUE_IN, 1, 2, 3];
    for (n, (param, want)) in cases.into_iter().enumerate() {
        let name = format_args!("parameter {n}, {param:x?}");
        for place in [0, 3] {
            let mut params = [FINE; 4];
            params[place] = param;
            expect(&name, &Message::invoke(session, DESCRIBE, &params), want)?;
        }
        // Without a session, only what is wrong with the memory itself is said before.
        let known = [COOKIE, COOKIES[1]].contains(&param[3]);
        let too_large = want == large && known;
        let want = if want == good || too_large { bad } else { want };
        expect(
            &name,
            &Message::invoke(session ^ 0x400, DESCRIBE, &[param]),
            want,
        )?;
        // The same when a TA is opened. An unknown one comes after the parameters.
        let mut m = Message::open(unknown_uuid(2));
        (m.num_params, m.params[2]) = (3, param);
        let want = if cases[n].1 == good || too_large {
            Done(ITEM_NOT_FOUND)
        } else {
            want
        };
        expect(&name, &m, want)?;
    }
    let m = Message::invoke(
        session,
        DESCRIBE,
        &[
            FINE,
            memory(9 * PAGE, 1, COOKIE),
            memory(0, 1, NO_COOKIE),
            FINE,
        ],
    );
    expect(&"the first wrong one", &m, outside)?;
    let m = Message::invoke(
        session,
        DESCRIBE,
        &[
            FINE,
            memory(0, 1, NO_COOKIE),
            memory(9 * PAGE, 1, COOKIE),
            FINE,
        ],
    );
    expect(&"the other way round", &m, unknown)?;
    let mut m = Message::invoke(session, DESCRIBE, &[FINE; 5]);
    expect(&"five parameters", &m, bad)?;
    m = Message::close(session);
    (m.num_params, m.params[0]) = (1, FINE);
    expect(&"close with a parameter", &m, bad)?;
    let mut m = Message::open(TA);
    (m.num_params, m.params[2]) = (3, memory(0, TWO_MB + 1, COOKIES[1]));
    expect(&"open with too much memory", &m, large)?;
    add(session)?;
    close(session)?;
    unregister(COOKIE)?;
    unregister(COOKIES[1])?;
    all_is_well()
}

/// Each ticket is new and counts once. Old ones do nothing, neither before nor after the call has ended.
pub fn used_tickets() -> TestResult {
    let session = open()?;
    let mut call = start_stopped(0, &long_message(session, LONG))?;
    let mut old = [0u32; 40];
    for n in 0..old.len() {
        old[n] = call.ticket;
        arch::interrupt_after(Some(0));
        call.resume()?;
        arch::interrupt_after(None);
        call.expect(&"an interrupt at once", Step::Interrupted)?;
        check!(
            !old[..=n].contains(&call.ticket),
            "ticket {:#x} came twice",
            call.ticket
        );
        for &ticket in &old[..=n] {
            expect_no_ticket(ticket as u64)?;
        }
    }
    let last = call.ticket;
    call.finish()?;
    long_is_right(&call)?;
    let next = start_stopped(0, &long_message(session, LONG))?;
    for ticket in old.into_iter().chain([last]) {
        check!(ticket != next.ticket, "ticket {ticket:#x} came again");
        expect_no_ticket(ticket as u64)?;
    }
    finish_all(&mut [next])?;
    close(session)?;
    all_is_well()
}

/// Memory that a suspended call uses stays, and so does that in which its message lies.
pub fn memory_in_use() -> TestResult {
    let session = open()?;
    let [data, message, free] = COOKIES;
    // By FF-A two ranges, since the handle of one says all and stays good.
    let of_data = |at| pages(at, 3).step_by(if FFA { 2 } else { 3 });
    let size = if FFA { 2 * PAGE } else { PAGE };
    register(data, 0, size, of_data(DATA))?;
    register(message, 0, PAGE, pages(page_of(0), 1))?;
    register(free, 0, size, of_data(DATA + PAGE))?;
    write(DATA, 0x1234);
    let invert = Message::invoke(session, INVERT_IN_PLACE, &[[ATTR_RMEM_INOUT, 0, 8, data]]);
    invert.put(page_of(0));
    arch::interrupt_after(Some(0));
    let first = Call::send(Way::Registered(message, 0), 0);
    arch::interrupt_after(None);
    let mut first = first?;
    first.expect(&"the first call", Step::Interrupted)?;
    let mut waiter = Call::start(1, &invert)?;
    waiter.expect_waits(&"the second call")?;

    let busy = Done(BUSY);
    let try_all = |want_data: Got, want_message: Got| {
        if FFA {
            for (cookie, want) in [(data, want_data), (message, want_message)] {
                let want = if want == busy {
                    ffa::failed(ffa::DENIED)
                } else {
                    ffa::done()
                };
                let w = ffa::take_back(cookie);
                check!(w == want, "take {cookie:#x} back: {w:x?}");
            }
            return Ok(());
        }
        put_list(LISTS, pages(DATA + 2 * PAGE, 1));
        for (cookie, want) in [(data, want_data), (message, want_message)] {
            for _ in 0..2 {
                let name = format_args!("register {cookie:#x} anew");
                expect(&name, &Message::register(LISTS, PAGE, cookie), want)?;
                // It stays with its old pages, which the end of the call shows.
                let name = format_args!("unregister {cookie:#x}");
                expect(&name, &Message::unregister(cookie), want)?;
                if want != busy {
                    break;
                }
            }
        }
        Ok(())
    };
    try_all(busy, busy)?;
    // Others may still use it, and what nobody uses can go.
    if FFA {
        let known = ffa::handle(free);
        unregister(free)?;
        let w = ffa::reclaim(known);
        check!(w == ffa::failed(ffa::INVALID), "unknown memory: {w:x?}");
    } else {
        unregister(free)?;
        expect(
            &"unknown memory",
            &Message::unregister(free),
            Done(BAD_PARAMETERS),
        )?;
    }
    first.resume()?;
    let Step::Wakes(key) = first.step else {
        println!("nwtest: note the first call {}", first.step);
        return Err(TestError::Failed);
    };
    // The answer is still to come, so it is in use as before.
    try_all(busy, busy)?;
    first.resume()?;
    first.expect(&"the first call", Step::Ended(Said(SUCCESS)))?;
    check!(read(DATA) == !0x1234, "the TA wrote {:#x}", read(DATA));
    // The second one has not begun, but it named the memory.
    if FFA {
        let w = ffa::take_back(data);
        check!(w == ffa::failed(ffa::DENIED), "take {data:#x} back: {w:x?}");
    } else {
        expect(&"unregister", &Message::unregister(data), busy)?;
    }
    wake(key);
    waiter.finish()?;
    waiter.expect(&"the second call", Step::Ended(Said(SUCCESS)))?;
    check!(read(DATA) == 0x1234, "the TA wrote {:#x}", read(DATA));
    try_all(Done(SUCCESS), Done(SUCCESS))?;
    let gone = Done(if FFA { OUT_OF_MEMORY } else { BAD_PARAMETERS });
    expect(&"use of memory that is gone", &invert, gone)?;
    close(session)?;
    all_is_well()
}

/// The message is read once. What becomes of it while the call is suspended changes nothing, and the answer is written
/// as if it were still there.
pub fn message_changes_during_a_call() -> TestResult {
    let session = open()?;
    register(COOKIE, 0, PAGE, pages(DATA, 1))?;
    let params = [
        [ATTR_VALUE_INOUT, 11, 12, 13],
        [ATTR_RMEM_INOUT, 16, 100, COOKIE],
        [ATTR_VALUE_OUT, 21, 22, 23],
        [ATTR_VALUE_IN, 31, 32, 33],
    ];
    let m = Message::invoke(session, DESCRIBE, &params);
    let mut random = Random(SEED);
    for round in 0..12 {
        let at = page_of(0);
        let call = start_stopped(0, &m)?;
        // The answer to this message: header without the first word, and the parameters.
        let mut want: [u64; 20] = core::array::from_fn(|n| read(at + 8 * n as u64));
        want[2] = pair(want[2] as u32, SUCCESS);
        want[3] = pair(ORIGIN_TA, 4);
        for param in [0, 2] {
            // The types as GlobalPlatform packs them, and which of them are pointers.
            (want[5 + 4 * param], want[6 + 4 * param]) = (0x1273, 0b10);
        }
        let mut junk = [0; 512];
        for (n, word) in junk.iter_mut().enumerate() {
            *word = match round {
                // Another command, another session, other types, other memory.
                0 => 0,
                1 => u64::MAX,
                2 => Message::register(SECURE, PAGE, COOKIE).params[0][n % 4],
                _ => random.next(),
            };
            write(at + 8 * n as u64, *word);
        }
        // Not through `Call`, which would find all this wrong.
        let a = resume(&[0, 0, call.ticket as u64]);
        check!(
            a.w(0) == OK,
            "round {round}: the call ended with {:#x}",
            a.w(0)
        );
        for (n, &junk) in junk.iter().enumerate() {
            let want = if (1..20).contains(&n) { want[n] } else { junk };
            let got = read(at + 8 * n as u64);
            check!(
                got == want,
                "round {round}: word {n} is {got:#x}, expected {want:#x}"
            );
        }
    }
    close(session)?;
    unregister(COOKIE)?;
    all_is_well()
}

/// 16 sessions, and an open that the TA refuses takes no room.
pub fn more_sessions_than_room() -> TestResult {
    let mut refused = Message::open(TA);
    (refused.num_params, refused.params[2]) = (3, [ATTR_VALUE_IN, 1, 0, 0]);
    // Also when it would be the first session of the TA.
    expect(
        &"an open that the TA refuses",
        &refused,
        Said(ACCESS_DENIED),
    )?;
    let mut sessions = [0; 16];
    for n in 0..16 {
        expect(
            &"an open that the TA refuses",
            &refused,
            Said(ACCESS_DENIED),
        )?;
        sessions[n] = open()?;
        check!(
            !sessions[..n].contains(&sessions[n]),
            "session {:#x} is there twice",
            sessions[n]
        );
    }
    for m in [&Message::open(TA), &refused] {
        expect(&"open when 16 are there", m, Done(OUT_OF_MEMORY))?;
    }
    // One place is free again. The new session has another number.
    close(sessions[5])?;
    let new = open()?;
    check!(
        new != sessions[5],
        "the number of a closed session came back at once"
    );
    expect(
        &"use after close",
        &add_message(sessions[5], 1, 1),
        Done(BAD_PARAMETERS),
    )?;
    sessions[5] = new;
    // Each has its own word.
    for (n, &session) in sessions.iter().enumerate() {
        let call = run(
            Way::RpcArg,
            &Message::invoke(session, SESSION, &[[ATTR_VALUE_OUT, 0, 0, 0]]),
        )?;
        call.expect(&"session", Step::Ended(Said(SUCCESS)))?;
        let word = call.param(0, 1);
        check!(
            word != 0 && call.param(0, 2) == 1,
            "session {n} has word {word}, {} calls",
            call.param(0, 2)
        );
    }
    for session in sessions {
        close(session)?;
    }
    all_is_well()
}

/// The TA crashes while others wait for it. Each gets the answer that it would get later, and the next open makes a
/// new instance.
pub fn crash_with_others_waiting() -> TestResult {
    for order in 0..4 {
        let sessions = [open()?, open()?, open()?];
        let mut calls = [
            start_stopped(0, &crash_message(sessions[0]))?,
            Call::start(1, &add_message(sessions[1], 1, 1))?,
            Call::start(2, &Message::close(sessions[2]))?,
            Call::start(3, &Message::open(TA))?,
            Call::start(4, &add_message(sessions[0], 1, 1))?,
        ];
        for call in &calls[1..] {
            call.expect_waits(&"a call for a busy TA")?;
        }
        // The open can come first or last of those that waited.
        calls[1..].rotate_left(order);
        finish_all(&mut calls)?;
        for call in &calls {
            let want = match call.place {
                0 | 1 | 4 => Done(TARGET_DEAD),
                2 => Done(SUCCESS),
                _ => Said(SUCCESS),
            };
            call.expect(
                &format_args!("call {} after a crash", call.place),
                Step::Ended(want),
            )?;
        }
        let new = read32(page_of(3) + 8);
        let call = run(
            Way::RpcArg,
            &Message::invoke(new, SESSION, &[[ATTR_VALUE_OUT, 0, 0, 0]]),
        )?;
        check!(
            call.param(0, 1) == 1,
            "the new instance counts from {}",
            call.param(0, 1)
        );
        for session in &sessions[..2] {
            expect(
                &"use of a dead session",
                &add_message(*session, 1, 1),
                Done(TARGET_DEAD),
            )?;
            close(*session)?;
            expect(
                &"close it twice",
                &Message::close(*session),
                Done(ITEM_NOT_FOUND),
            )?;
        }
        add(new)?;
        close(new)?;
        good_calls()?;
    }
    all_is_well()
}

// ---- Random messages for a TA

/// What `asks` in TA.md says of one parameter: the type for the TA and whether it has a pointer, or the error.
fn param_answer(p: [u64; 4], live: &[(u64, u64, u64)]) -> Result<(u64, bool), u32> {
    let kind = p[0] & 0xff;
    if FFA && kind > 3 {
        // Here only a handle names memory, and the size of the memory is that of its pages.
        let Some((_, start, size)) = live.iter().find(|m| m.0 == p[3]) else {
            return match (kind, p[3]) {
                (5..=7, NO_MEMORY) => Ok((kind, false)),
                (5..=7, _) => Err(OUT_OF_MEMORY),
                _ => Err(BAD_PARAMETERS),
            };
        };
        let room = (start + size).div_ceil(PAGE) * PAGE;
        return match (start + p[1] % (1 << 48)).checked_add(p[2]) {
            _ if kind > 7 => Err(BAD_PARAMETERS),
            Some(end) if end <= room => Ok((kind, true)),
            _ => Err(SECURITY),
        };
    }
    match kind {
        0..=3 => Ok((kind, false)),
        5..=7 => {
            let Some((_, _, size)) = live.iter().find(|m| m.0 == p[3]) else {
                return Err(BAD_PARAMETERS);
            };
            match p[1].checked_add(p[2]) {
                Some(end) if end <= *size => Ok((kind, true)),
                _ => Err(SECURITY),
            }
        }
        _ if p[1] == 0 => Ok((kind - 4, false)),
        _ => Err(BAD_PARAMETERS),
    }
}

/// 3000 messages for sessions that are open, dead, or not there, with parameters of all kinds. A model says what each
/// answer has to be, worked out from docs/TA.md on its own.
pub fn random_commands() -> TestResult {
    const MESSAGES: u32 = 3000;
    // Cookie, offset in the first page, size.
    const LIVE: [(u64, u64, u64); 3] = [
        (COOKIES[0], 0x7c1, 3 * PAGE),
        (COOKIES[1], 0, 700 * PAGE),
        (COOKIES[2], 0xff8, 8),
    ];
    for (n, (cookie, offset, size)) in LIVE.into_iter().enumerate() {
        register(
            cookie,
            offset,
            size,
            pages(BIG + 1000 * PAGE * n as u64, 701),
        )?;
    }
    let dead = dead_session()?;
    let session = open()?;
    let mut random = Random(SEED);
    // SUCCESS, BAD_PARAMETERS, SECURITY, OUT_OF_MEMORY, TARGET_DEAD, NOT_SUPPORTED, ITEM_NOT_FOUND.
    let codes = [
        SUCCESS,
        BAD_PARAMETERS,
        SECURITY,
        OUT_OF_MEMORY,
        TARGET_DEAD,
        NOT_SUPPORTED,
        ITEM_NOT_FOUND,
    ];
    let mut seen = [0u32; 7];
    for number in 0..MESSAGES {
        let mut params = [[0; 4]; 5];
        for p in &mut params {
            *p = random_param(&mut random, &LIVE);
        }
        let count = if random.below(20) == 0 {
            5
        } else {
            random.below(5) as usize
        };
        let of = match random.below(8) {
            0 => dead,
            1 => random.next() as u32,
            2 => session ^ 1 << random.below(32),
            _ => session,
        };
        let opens = random.below(8) == 0;
        let way = if !FFA && random.below(12) == 0 {
            Way::Arg
        } else {
            Way::RpcArg
        };
        let m = if opens {
            let mut m = Message::open(unknown_uuid(3));
            m.num_params += count.min(4) as u32;
            m.params[2..6].copy_from_slice(&params[..4]);
            m
        } else {
            Message::invoke(of, DESCRIBE, &params[..count])
        };
        let count = if opens { count.min(4) } else { count };
        let given = &params[..count];

        // The model, in the order in which it is decided.
        let valid =
            |p: &[u64; 4]| matches!(p[0] & 0xff, 0..=3 | 5..=7 | 9..=11) && p[0] & 0x100 == 0;
        let wrong = given.iter().find_map(|&p| param_answer(p, &LIVE).err());
        let start = |p: &[u64; 4]| {
            LIVE.iter()
                .find(|m| m.0 == p[3])
                .map_or(0, |m| (m.1 + p[1]) % PAGE)
        };
        let large = |p: &[u64; 4]| {
            let named = matches!(p[0] & 0xff, 5..=7) && p[3] != NO_MEMORY;
            named && start(p) + p[2] > 512 * PAGE
        };
        let want = if count > 4 || !given.iter().all(valid) {
            Done(BAD_PARAMETERS)
        } else if let Some(error) = wrong {
            Done(error)
        } else if opens {
            Done(ITEM_NOT_FOUND)
        } else if of == dead {
            Done(TARGET_DEAD)
        } else if of != session {
            Done(BAD_PARAMETERS)
        } else if given.iter().any(large) {
            Done(OUT_OF_MEMORY)
        } else if way == Way::Arg {
            Done(NOT_SUPPORTED)
        } else {
            Said(SUCCESS)
        };
        let call = run(way, &m)?;
        let name = format_args!("random command {number}, {given:x?}");
        call.expect(&name, Step::Ended(want))?;
        let (Done(code) | Said(code) | Refused(code)) = want;
        seen[codes.iter().position(|&c| c == code).unwrap_or(0)] += 1;
        if want != Said(SUCCESS) {
            continue;
        }
        let known = |n: usize| {
            given.get(n).map_or((0, false), |&p| {
                param_answer(p, &LIVE).unwrap_or((0, false))
            })
        };
        let types = (0..4).fold(0, |all, n| all | known(n).0 << (4 * n));
        let pointers = (0..4).fold(0, |all, n| all | (known(n).1 as u64) << n);
        for (n, p) in given.iter().enumerate() {
            let want = match p[0] & 0xff {
                2 | 3 => [types, pointers, p[3]],
                // NULL has no size.
                10 | 11 => [p[1], 0, p[3]],
                6 | 7 if p[3] == NO_MEMORY => [p[1], 0, p[3]],
                _ => ffa::param(*p)[1..].try_into().unwrap_or([0; 3]),
            };
            let got = [1, 2, 3].map(|i| call.param(n as u64, i));
            check!(
                got == want,
                "{name}: parameter {n} is {got:x?}, expected {want:x?}"
            );
        }
        if number % 64 == 0 {
            add(session)?;
        }
    }
    println!("nwtest: note random commands: {seen:?} times {codes:x?}");
    check!(
        codes
            .iter()
            .zip(seen)
            .all(|(&c, n)| n >= 20 || FFA && c == NOT_SUPPORTED),
        "the random commands do not reach every answer"
    );
    close(session)?;
    close(dead)?;
    for (cookie, ..) in LIVE {
        unregister(cookie)?;
    }
    all_is_well()
}

fn random_param(random: &mut Random, live: &[(u64, u64, u64)]) -> [u64; 4] {
    let mut p = match random.below(8) {
        0 => [0; 4],
        1..=3 => [
            1 + random.below(3),
            random.next(),
            random.next(),
            random.next(),
        ],
        4 => {
            let address = if random.below(8) == 0 {
                NOT_NORMAL[random.below(14) as usize].1
            } else {
                0
            };
            if FFA && address == 0 {
                let kind = 5 + random.below(3);
                return [kind, random.next(), random.next(), NO_MEMORY];
            }
            [9 + random.below(3), address, random.next(), random.next()]
        }
        _ => {
            let (cookie, _, size) = live[random.below(live.len() as u64) as usize];
            let offset = random.below(size + 1);
            let left = size - offset;
            let size = match random.below(16) {
                0 => left + 1,
                1 => random.next(),
                2 => 0,
                // Often, since only this makes a buffer that is too large.
                3..=6 => left,
                _ => random.below(left.min(3 * PAGE) + 1),
            };
            let cookie = if random.below(16) == 0 {
                cookie + 7
            } else {
                cookie
            };
            [5 + random.below(3), offset, size, cookie]
        }
    };
    if random.below(40) == 0 {
        p[0] ^= 1 << random.below(16);
    }
    p
}

/// The parameters of a command change while it is sent. Each answer is one that the interface knows, and the TA lives.
pub fn race_parameters() -> TestResult {
    second_core::start()?;
    let session = open()?;
    register(COOKIE, 0, 2 * PAGE, pages(DATA, 2))?;
    register(COOKIES[1], 0, 600 * PAGE, pages(BIG, 600))?;
    let at = page_of(0);
    let memory = [ATTR_RMEM_INOUT, 0, 64, COOKIE];
    Message::invoke(session, INVERT_IN_PLACE, &[memory]).put(at);
    let target = |address, values| Target {
        address,
        half: false,
        values,
    };
    change(&[
        target(
            at + 32,
            [
                ATTR_RMEM_INOUT,
                ATTR_RMEM_INOUT,
                // By FF-A no address is a good one.
                if FFA { ATTR_TMEM_IN } else { ATTR_RMEM_INOUT },
                ATTR_RMEM_IN,
            ],
        ),
        target(at + 40, [0, 100, PAGE - 1, 2 * PAGE]),
        target(at + 48, [64, 1, 600 * PAGE, u64::MAX]),
        target(
            at + 56,
            [COOKIE, COOKIES[1], COOKIES[1], NO_COOKIE].map(ffa::handle),
        ),
        // The content of the buffer changes, too.
        target(DATA, [0, 1, 2, 3]),
    ])?;
    let known = [
        Said(SUCCESS),
        Said(BAD_PARAMETERS),
        Done(BAD_PARAMETERS),
        Done(SECURITY),
        Done(OUT_OF_MEMORY),
    ];
    let mut seen = [0u32; 5];
    let (enough, late) = (after(700), after(6000));
    while !(late() || enough() && seen.iter().all(|&n| n > 0)) {
        let w0 = begin(Way::RpcArg, at).w(0);
        check!(w0 == OK, "during a race: {w0:#x}");
        let got = Got::read(at);
        let Some(n) = known.iter().position(|&k| k == got) else {
            println!("nwtest: note during a race: {got}");
            return Err(TestError::Failed);
        };
        seen[n] += 1;
        add(session)?;
    }
    order(0)?;
    for (got, n) in known.iter().zip(seen) {
        println!("nwtest: note race for parameters: {n} times {got}");
    }
    check!(
        seen.iter().all(|&n| n > 0),
        "an answer never came, so there was no race"
    );
    close(session)?;
    unregister(COOKIE)?;
    unregister(COOKIES[1])?;
    all_is_well()
}

// ---- Only by FF-A

/// Memory that a suspended call uses stays, also if only its message lies there.
pub fn ffa_reclaim_during_a_call() -> TestResult {
    let session = open()?;
    register(COOKIE, 0, PAGE, pages(page_of(0), 1))?;
    let handle = ffa::handle(COOKIE);
    long_message(session, LONGEST).put(page_of(0));
    arch::interrupt_after(Some(300));
    let first = Call::send(Way::Registered(COOKIE, 0), 0);
    arch::interrupt_after(None);
    let mut first = first?;
    first.expect(&"a long call", Step::Interrupted)?;
    for _ in 0..3 {
        let w = ffa::take_back(COOKIE);
        check!(w == ffa::failed(ffa::DENIED), "memory of a call: {w:x?}");
        let w = ffa::end_use(handle);
        let busy = ffa::reply([0xffff_fffc, 0, 0, 0, 0]);
        check!(w == busy, "memory of a call has no use: {w:x?}");
    }
    // Others come and go, and the buffers too.
    ffa::fast_calls()?;
    register(COOKIES[1], 0, PAGE, pages(DATA, 1))?;
    unregister(COOKIES[1])?;
    let w = ffa::ffa([ffa::F_RXTX_UNMAP, 0, 0, 0, 0, 0, 0, 0]);
    check!(w == ffa::done(), "unmap during a call: {w:x?}");
    let w = ffa::ffa([ffa::F_RXTX_MAP, ffa::TX, ffa::RX, 1, 0, 0, 0, 0]);
    check!(w == ffa::done(), "map during a call: {w:x?}");
    first.finish()?;
    long_is_right(&first)?;
    let w = ffa::end_use(handle);
    check!(w == ffa::reply([0; 5]), "memory after a call: {w:x?}");
    unregister(COOKIE)?;
    close(session)?;
    all_is_well()
}

/// Linux may share a page twice. A call that names it by the second handle waits while the first one is in the TA, as any
/// other call does, and each handle goes back on its own.
pub fn ffa_two_handles_for_one_page() -> TestResult {
    let session = open()?;
    let [one, two, _] = COOKIES;
    let page = page_of(0);
    register(one, 0, PAGE, pages(page, 1))?;
    register(two, 0, PAGE, pages(page, 1))?;
    check!(
        ffa::handle(one) != ffa::handle(two),
        "one handle for two shares"
    );
    // Both messages lie in the page. `Call` compares it as a whole, so only the first one uses it.
    long_message(session, LONGEST).put(page);
    arch::interrupt_after(Some(300));
    let a = begin(Way::Registered(one, 0), 0);
    arch::interrupt_after(None);
    check!(a.w(0) == RPC_INTERRUPT, "a long call: {:#x}", a.w(0));
    let second = page + 2048;
    long_message(session, LONG).put_only(second);
    let b = begin(Way::Registered(two, 2048), 0);
    let request = second + message_size(2);
    let waits = b.w(0) == RPC_COMMAND && read32(request) == 4 && read(request + 40) == 0;
    check!(waits, "a call with the second handle: {:#x}", b.w(0));
    for cookie in [one, two] {
        let w = ffa::take_back(cookie);
        check!(w == ffa::failed(ffa::DENIED), "memory of two calls: {w:x?}");
    }
    let end = |mut a: Answer, at: u64| {
        let late = after(10000);
        while a.w(0) != OK && !late() {
            a = resume(&[0, 0, a.w(3) as u64, 0]);
        }
        Got::read(at)
    };
    let got = end(a, page);
    check!(got == Said(SUCCESS), "the first call: {got}");
    let w = ffa::take_back(one);
    check!(w == ffa::done(), "the first handle: {w:x?}");
    let w = ffa::take_back(two);
    check!(w == ffa::failed(ffa::DENIED), "the second handle: {w:x?}");
    let got = end(b, second);
    check!(got == Said(SUCCESS), "the second call: {got}");
    unregister(two)?;
    close(session)?;
    all_is_well()
}

/// Calls that wait hold as much memory as there can be. The next large one is refused, but a small one of somebody else
/// has to pass. Only with Verusty, as OP-TEE has no such limit.
pub fn ffa_large_calls_wait() -> TestResult {
    // Four of them and the pages of small calls in between fit into the 16384 pages for all calls.
    const LARGE: u64 = 4000;
    const NAMES: [u64; 4] = [0x1a_0001, 0x1a_0002, 0x1a_0003, 0x1a_0004];
    let [data, more, _] = COOKIES;
    let session = open()?;
    for (n, name) in NAMES.into_iter().enumerate() {
        let from = BIG + LARGE * PAGE * n as u64;
        let shared = ffa::share_list(name, 0, LARGE, |n| from + PAGE * (n ^ 1));
        check!(shared.is_ok(), "share {LARGE} pages: {shared:x?}");
    }
    register(more, 0, 1024 * PAGE, pages(BIG, 1024))?;
    register(data, 0, PAGE, pages(DATA, 1))?;
    write(DATA, 0x1234);
    let mut first = start_long(0, session)?;
    let params = NAMES.map(|name| [ATTR_RMEM_IN, 0, 8, name]);
    let large = Message::invoke(session, DESCRIBE, &params);
    let start = arch::counter();
    let mut calls = [
        Call::start(1, &large)?,
        Call::start(
            2,
            &Message::invoke(session, INVERT_IN_PLACE, &[[ATTR_RMEM_INOUT, 0, 8, data]]),
        )?,
        Call::start(3, &Message::open(TA))?,
    ];
    let ticks = arch::counter() - start;
    println!(
        "nwtest: note a call with {} single pages, and two small ones: {} us",
        4 * LARGE,
        ticks * 1_000_000 / arch::counter_frequency()
    );
    for call in &calls {
        call.expect_waits(&"a call beside a large one")?;
    }
    let one_more = Message::invoke(session, DESCRIBE, &[[ATTR_RMEM_IN, 0, 8, more]]);
    expect(&"one more large call", &one_more, Done(OUT_OF_MEMORY))?;
    first.finish()?;
    long_is_right(&first)?;
    finish_all(&mut calls)?;
    for call in &calls {
        call.expect(&"a call that waited", Step::Ended(Said(SUCCESS)))?;
    }
    check!(read(DATA) == !0x1234, "the TA wrote {:#x}", read(DATA));
    close(read32(page_of(3) + 8))?;
    expect(&"a large call later", &one_more, Said(SUCCESS))?;
    for name in NAMES.into_iter().chain([more, data]) {
        unregister(name)?;
    }
    close(session)?;
    all_is_well()
}
