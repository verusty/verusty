//! A second core, which changes a message while the first one is in the call, or calls as well.
//!
//! The two talk through words in normal memory that no Rust object covers. Each word has one writer,
//! apart from those that the race is about. The MMU is off on both, so there are no caches to care for.
use crate::arch;
use crate::console::println;
use crate::ffa;
use crate::framework::{check, TestError, TestResult};
use crate::message::*;
use crate::smc::{self, leaks};
use crate::tests::*;
use core::sync::atomic::{fence, AtomicBool, Ordering::SeqCst};
use smccc::{psci, Smc};

/// The least time for each race.
const MILLISECONDS: u64 = 700;
/// The most, if an answer that has to come is still missing. The host may be busy.
const AT_MOST: u64 = 4000;

/// What the second core has to do. Written by the first core.
pub const ORDER: u64 = SHARED;
/// The order that the second core has seen last, one that it follows from then on.
pub const SEEN: u64 = SHARED + 8;
/// Rounds of the second core.
pub const ROUNDS: u64 = SHARED + 16;
/// Wrong answers that it got.
pub const WRONG: u64 = SHARED + 24;
/// Number of targets, then five words for each: address with the width in bit 0, and four values.
const TARGETS: u64 = SHARED + 32;

pub const REST: u64 = 0;
const CHANGE: u64 = 1;
pub const CALL: u64 = 2;
/// Resume the call whose ticket is at TICKET, whenever the word at GO has changed.
pub const RESUME: u64 = 3;
/// Use a TA, see `session::use_ta`.
pub const USE_TA: u64 = 4;

/// The FF-A call at X, whenever the word at GO has changed. The answer goes to X as well.
const ASK: u64 = 5;
const X: u64 = SHARED + 0x880;

/// Run what JOB leads to, whenever the word at GO has changed, see `run`.
const RUN: u64 = 6;
const JOB: u64 = SHARED + 0x8c0;
/// Switch itself off, see `off`.
const OFF: u64 = 7;

/// The first core counts here, and the second one says at ANSWERED which of these it has done.
pub const GO: u64 = SHARED + 0x800;
pub const TICKET: u64 = SHARED + 0x808;
pub const ANSWERED: u64 = SHARED + 0x810;
/// w0 to w3 of that call.
pub const ANSWER: u64 = SHARED + 0x818;
/// How often the second core has used the TA, and how often that went wrong.
pub const USED: u64 = SHARED + 0x840;
pub const USED_BADLY: u64 = SHARED + 0x848;

const COOKIES: [u64; 2] = [0xace_0001, 0xace_0002];
pub const OWN_MESSAGE: u64 = 0x5060_0000;

/// A place that changes all the time.
pub struct Target {
    pub address: u64,
    /// Only the 32 bits at the address. The other half is the answer or has its own target.
    pub half: bool,
    pub values: [u64; 4],
}

/// Entered from `arch::second_entry` with a stack of its own.
pub extern "C" fn second_main() -> ! {
    arch::enable_vectors();
    let mut random = Random(SEED ^ 0x2222);
    let mut rounds = 0;
    let mut wrong = 0;
    loop {
        let order = read(ORDER);
        fence(SeqCst);
        write(SEEN, order);
        // The high bits only make each order a new one.
        match order & 0xff {
            CHANGE => {
                for n in 0..read(TARGETS) {
                    let target = TARGETS + 8 + 40 * n;
                    let address = read(target);
                    let value = read(target + 8 + 8 * random.below(4));
                    if address & 1 == 1 {
                        write32(address - 1, value as u32);
                    } else {
                        write(address, value);
                    }
                }
            }
            CALL => {
                wrong += calls_of_second_core(rounds);
                write(WRONG, wrong);
            }
            RESUME => {
                let go = read(GO);
                if go != read(ANSWERED) {
                    fence(SeqCst);
                    let w = plain_resume(read(TICKET));
                    for (n, w) in w.into_iter().enumerate() {
                        write(ANSWER + 8 * n as u64, w as u64);
                    }
                    fence(SeqCst);
                    write(ANSWERED, go);
                }
            }
            ASK => {
                let go = read(GO);
                if go != read(ANSWERED) {
                    fence(SeqCst);
                    let w = ffa::plain(core::array::from_fn(|n| read(X + 8 * n as u64)));
                    for (n, w) in w.into_iter().enumerate() {
                        write(X + 8 * n as u64, w);
                    }
                    fence(SeqCst);
                    write(ANSWERED, go);
                }
            }
            RUN => {
                let go = read(GO);
                if go != read(ANSWERED) {
                    fence(SeqCst);
                    // SAFETY: `run` has put it there, and does not go on, or touch it, before the answer.
                    unsafe { (*(read(JOB) as *mut Job))() };
                    fence(SeqCst);
                    write(ANSWERED, go);
                }
            }
            OFF => {
                let result = psci::cpu_off::<Smc>();
                panic!("CPU_OFF returned {result:?}");
            }
            USE_TA => match crate::session::use_ta(rounds) {
                true => write(USED, read(USED) + 1),
                false => write(USED_BADLY, read(USED_BADLY) + 1),
            },
            _ => core::hint::spin_loop(),
        }
        fence(SeqCst);
        rounds += 1;
        write(ROUNDS, rounds);
    }
}

/// An SMC of the second core. Through the crate, since `arch::smc` is for one core.
pub fn plain_smc(x: [u64; 8]) -> [u32; 4] {
    let mut args = [0; 17];
    args[..7].copy_from_slice(&x[1..]);
    fence(SeqCst);
    let result = smccc::smc64(x[0] as u32, args);
    fence(SeqCst);
    core::array::from_fn(|n| result[n] as u32)
}

/// Starts the call at OWN_MESSAGE. The answer is as by SMC.
pub fn plain_begin() -> [u32; 4] {
    if FFA {
        return ffa::plain_begin();
    }
    let (high, low) = (OWN_MESSAGE >> 32, OWN_MESSAGE & 0xffff_ffff);
    plain_smc([CALL_WITH_RPC_ARG, high, low, 0, 0, 0, 0, 0])
}

pub fn plain_resume(ticket: u64) -> [u32; 4] {
    if FFA {
        return ffa::plain_resume(ticket);
    }
    plain_smc([RETURN_FROM_RPC, 0, 0, ticket, 0, 0, 0, 0])
}

/// One call of FF-A from the second core.
pub fn ask(x: ffa::Words) -> Result<ffa::Words, TestError> {
    order(ASK)?;
    for (n, x) in x.into_iter().enumerate() {
        write(X + 8 * n as u64, x);
    }
    let go = read(GO) + 1;
    fence(SeqCst);
    write(GO, go);
    let late = after(5000);
    while read(ANSWERED) != go {
        check!(!late(), "the second core got no answer");
    }
    fence(SeqCst);
    let w = core::array::from_fn(|n| read(X + 8 * n as u64));
    order(REST)?;
    Ok(w)
}

type Job<'a> = &'a mut (dyn FnMut() + Send);

/// Does this on the second core, while the first one only waits. So it can be any part of a test, with all that is made
/// for one core at a time: `arch::smc`, which checks every register, the interrupts, and the lists of the tests.
pub fn run(mut job: impl FnMut() -> TestResult + Send) -> TestResult {
    start()?;
    order(RUN)?;
    let mut result = Err(TestError::Failed);
    let mut all = || result = job();
    let mut all: Job = &mut all;
    write(JOB, &raw mut all as u64);
    let go = read(GO) + 1;
    fence(SeqCst);
    write(GO, go);
    let late = after(100_000);
    while read(ANSWERED) != go {
        // Not an error of the test: the other core would go on with what is on this stack.
        assert!(!late(), "the second core does not get to the end");
    }
    fence(SeqCst);
    order(REST)?;
    result
}

/// Switches the second core off, whatever it has left open in the secure world. `start` brings it back.
pub fn off() -> TestResult {
    order(REST)?;
    write(ORDER, ((read(ORDER) & !0xff) + 0x100) | OFF);
    let late = after(5000);
    loop {
        let state = psci::affinity_info::<Smc>(1, psci::LowestAffinityLevel::All);
        if state == Ok(psci::AffinityState::Off) {
            break;
        }
        check!(!late(), "the second core does not go off: {state:?}");
    }
    STARTED.store(false, SeqCst);
    Ok(())
}

/// Calls that never wait in OP-TEE either. Returns the number of wrong answers.
fn calls_of_second_core(round: u64) -> u64 {
    if FFA {
        return ffa::calls_of_second_core(round);
    }
    // Through the crate, since `arch::smc` is for one core.
    let smc = |fid: u64, a1: u64| {
        let mut args = [0; 17];
        (args[0], args[1]) = (a1 >> 32, a1 & 0xffff_ffff);
        fence(SeqCst);
        let result = smccc::smc64(fid as u32, args);
        fence(SeqCst);
        result
    };
    let uid = smc(CALLS_UID, 0);
    let mut wrong = (uid[..4] != [0x384f_b3e0, 0xe7f8_11e3, 0xaf63_0002, 0xa5d5_c51b]) as u64;
    let (m, want) = if round.is_multiple_of(2) {
        (Message::new(0xffff, &[]), Refused(EBADCMD))
    } else {
        // A list in secure memory.
        (Message::register(SECURE, PAGE, 0xbad), Done(BAD_PARAMETERS))
    };
    m.put_only(OWN_MESSAGE);
    let result = smc(CALL_WITH_ARG, OWN_MESSAGE);
    let got = match result[0] as u32 {
        OK => Done(read32(OWN_MESSAGE + 20)),
        code => Refused(code),
    };
    wrong += (got != want) as u64;
    wrong += result[..4].iter().any(|&x| leaks(x, |_| false)) as u64;
    wrong
}

pub fn after(milliseconds: u64) -> impl Fn() -> bool {
    let start = arch::counter();
    let ticks = arch::counter_frequency() * milliseconds / 1000;
    move || arch::counter().wrapping_sub(start) > ticks
}

/// Gives an order and waits until the second core follows it, so it no longer does what it did.
pub fn order(what: u64) -> TestResult {
    let new = ((read(ORDER) & !0xff) + 0x100) | what;
    fence(SeqCst);
    write(ORDER, new);
    let late = after(5000);
    while read(SEEN) != new {
        check!(!late(), "the second core does not answer");
    }
    // Once more, since the round in which it saw the order has just begun.
    let round = read(ROUNDS);
    while read(ROUNDS) == round {
        check!(!late(), "the second core stands still");
    }
    fence(SeqCst);
    Ok(())
}

/// Only the first core looks at this.
static STARTED: AtomicBool = AtomicBool::new(false);

/// After a test that failed in the middle of a race, so that the next ones can still tell something.
pub fn stop() {
    if STARTED.load(SeqCst) {
        let _ = order(REST);
    }
}

/// Starts the second core, if it does not run yet.
pub fn start() -> TestResult {
    if STARTED.load(SeqCst) {
        return order(REST);
    }
    // Also the last order, which may be to go off.
    for n in 0..2 * PAGE / 8 {
        write(SHARED + 8 * n, 0);
    }
    if FFA {
        ffa::share_own_message(OWN_MESSAGE);
    }
    fence(SeqCst);
    let result = psci::cpu_on::<Smc>(1, arch::second_entry as *const () as u64, 0);
    check!(result.is_ok(), "the second core does not start: {result:?}");
    STARTED.store(true, SeqCst);
    order(REST)
}

pub fn change(targets: &[Target]) -> TestResult {
    order(REST)?;
    for (n, target) in targets.iter().enumerate() {
        let at = TARGETS + 8 + 40 * n as u64;
        write(at, target.address | target.half as u64);
        for (i, value) in target.values.iter().enumerate() {
            write(at + 8 + 8 * i as u64, *value);
        }
    }
    write(TARGETS, targets.len() as u64);
    order(CHANGE)
}

/// Answers during a race, in the order of `ANSWERS`.
struct Tally([u32; 6]);
const ANSWERS: [Got; 6] = [
    Done(SUCCESS),
    Done(BAD_PARAMETERS),
    Done(OUT_OF_MEMORY),
    Done(ITEM_NOT_FOUND),
    Refused(EBADADDR),
    Refused(EBADCMD),
];

impl Tally {
    fn add(&mut self, got: Got) -> TestResult {
        match ANSWERS.iter().position(|&a| a == got) {
            Some(n) => self.0[n] += 1,
            None => {
                println!("nwtest: note during a race: {got}");
                return Err(TestError::Failed);
            }
        }
        Ok(())
    }

    fn has(&self, wanted: &[Got]) -> bool {
        ANSWERS
            .iter()
            .zip(self.0)
            .all(|(got, n)| n > 0 || !wanted.contains(got))
    }

    /// Without the different answers there was no race.
    fn end(&self, name: &str, at_least: &[Got]) -> TestResult {
        for (got, n) in ANSWERS.iter().zip(self.0).filter(|(_, n)| *n > 0) {
            println!("nwtest: note {name}: {n} times {got}");
        }
        let missing = ANSWERS
            .iter()
            .zip(self.0)
            .find(|(got, n)| *n == 0 && at_least.contains(got));
        if let Some((got, _)) = missing {
            println!("nwtest: note {name}: never {got}, so the race did not work");
            return Err(TestError::Failed);
        }
        Ok(())
    }
}

/// Sends the message at MESSAGE, which may change meanwhile, and looks only at the answer.
fn send_in_race(way: Way) -> Got {
    write32(MESSAGE + 20, UNTOUCHED);
    fence(SeqCst);
    let a = begin(way, MESSAGE);
    fence(SeqCst);
    let ret = read32(MESSAGE + 20);
    let written = ret != UNTOUCHED;
    if written != (a.w(0) == OK) {
        smc::violation(
            a.before.x[0],
            format_args!("w0 is {:#x}, but ret is {ret:#x}", a.w(0)),
        );
    }
    for word in 1..3 {
        let value = read(MESSAGE + 8 * word);
        if leaks(value, |_| false) {
            smc::violation(
                a.before.x[0],
                format_args!("leak in the header: {value:#x}"),
            );
        }
    }
    if a.w(0) == OK {
        Done(ret)
    } else {
        Refused(a.w(0))
    }
}

/// Every word of a registration changes between good and bad.
pub fn race_message() -> TestResult {
    start()?;
    put_list(LISTS, pages(DATA, 1100));
    put_list(LISTS + 4 * PAGE, [DATA, SECURE].into_iter());
    Message::register(LISTS, PAGE, COOKIES[0]).put(MESSAGE);
    let first = MESSAGE + 32;
    let target = |address, half, values| Target {
        address,
        half,
        values,
    };
    change(&[
        target(
            MESSAGE,
            true,
            [CMD_REGISTER, CMD_REGISTER, CMD_UNREGISTER, 0xffff].map(u64::from),
        ),
        target(MESSAGE + 28, true, [1, 1, 1, 0xffff_ffff]),
        target(
            first,
            false,
            [ATTR_PAGE_LIST, ATTR_PAGE_LIST, ATTR_PAGE_LIST, ATTR_RMEM_IN],
        ),
        target(
            first + 8,
            false,
            [LISTS, LISTS + 8, LISTS + 4 * PAGE, SECURE],
        ),
        target(first + 16, false, [PAGE, PAGE, 1100 * PAGE, u64::MAX]),
        target(
            first + 24,
            false,
            [COOKIES[0], COOKIES[0], COOKIES[1], COOKIES[1]],
        ),
    ])?;
    let wanted = [
        Done(SUCCESS),
        Done(BAD_PARAMETERS),
        Refused(EBADADDR),
        Refused(EBADCMD),
    ];
    let mut tally = Tally([0; 6]);
    let (enough, late) = (after(MILLISECONDS), after(AT_MOST));
    while !(late() || enough() && tally.has(&wanted)) {
        for way in [Way::Arg, Way::RpcArg] {
            tally.add(send_in_race(way))?;
        }
        // The other core goes on meanwhile, but these messages are not the ones that it changes.
        for cookie in COOKIES {
            forget(cookie);
        }
        good_calls()?;
    }
    order(REST)?;
    tally.end("race for the message", &wanted)?;
    good_calls()
}

/// The pages of a list change between normal and secure memory while the list is read. If the
/// registration succeeds, its pages have to be the normal ones.
pub fn race_page_list() -> TestResult {
    const COUNT: u64 = 600;
    start()?;
    let second = LISTS + PAGE;
    let far = DATA + 0x10 * PAGE;
    put_list(LISTS, pages(BIG, COUNT));
    let word = |address, values| Target {
        address,
        half: false,
        values,
    };
    // The first page, the link to the second page of the list, and the first page named there. Each
    // is good three times out of four.
    change(&[
        word(LISTS, [DATA, DATA, DATA, SECURE]),
        word(second - 8, [second, second, second, SECURE]),
        word(second, [far, far, far, SECURE + PAGE]),
    ])?;
    let wanted = [Done(SUCCESS), Done(BAD_PARAMETERS)];
    let mut tally = Tally([0; 6]);
    let (enough, late) = (after(MILLISECONDS), after(AT_MOST));
    while !(late() || enough() && tally.has(&wanted)) {
        Message::register(LISTS, COUNT * PAGE, COOKIES[0]).put(MESSAGE);
        let got = send_in_race(Way::Arg);
        tally.add(got)?;
        if got == Done(SUCCESS) {
            // If a secure page got in, the answer goes there and not into our message.
            for (offset, at) in [(0, DATA), (511 * PAGE, far)] {
                let m = Message::new(CMD_CLOSE, &[]);
                let got = put_and_send(Way::Registered(COOKIES[0], offset), at, &m);
                let name = format_args!("page {} after a race", offset / PAGE);
                judge(&name, got, Done(ITEM_NOT_FOUND), Same)?;
            }
            unregister(COOKIES[0])?;
        }
        good_calls()?;
    }
    order(REST)?;
    tally.end("race for the page list", &wanted)?;
    good_calls()
}

/// Both cores call at the same time, each with its own message.
pub fn race_two_callers() -> TestResult {
    start()?;
    order(CALL)?;
    let before = read(ROUNDS);
    let (enough, late) = (after(MILLISECONDS), after(AT_MOST));
    let mut rounds = 0;
    while !(late() || enough() && rounds >= 10 && read(ROUNDS) - before >= 10) {
        good_calls()?;
        rounds += 1;
    }
    let others = read(ROUNDS) - before;
    order(REST)?;
    let wrong = read(WRONG);
    println!("nwtest: note two callers: {rounds} and {others} rounds");
    check!(wrong == 0, "{wrong} wrong answers for the second core");
    check!(rounds >= 10 && others >= 10, "too few rounds");
    good_calls()
}
