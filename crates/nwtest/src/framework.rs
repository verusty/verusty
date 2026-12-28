//! A list of named tests, and the lines that scripts/test-nw.py reads.
use crate::console::println;
use crate::{second_core, smc, tests};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TestError {
    Failed,
    /// Not applicable here. The runner prints these and never counts them as passed.
    #[allow(dead_code)]
    Ignored,
}

pub type TestResult = Result<(), TestError>;

pub struct Test {
    pub name: &'static str,
    pub run: fn() -> TestResult,
}

/// Fails the test with a note unless the condition holds.
macro_rules! check {
    ($cond:expr, $($arg:tt)*) => {
        if !$cond {
            $crate::console::print!("nwtest: note ");
            $crate::console::println!($($arg)*);
            return Err($crate::framework::TestError::Failed);
        }
    };
}
pub(crate) use check;

pub fn run_all() {
    let list = || tests::TESTS.iter().copied().flatten();
    let expect = tests::EXPECT;
    // TF-A may have left the cursor in the middle of a line.
    println!("");
    println!(
        "nwtest: begin expect={expect} tests={} seed={:#x}",
        list().count(),
        tests::SEED
    );
    // The runner compares this list with the results, so a test that vanishes is noticed.
    for t in list() {
        println!("nwtest: list {}", t.name);
    }
    let (mut passed, mut failed, mut ignored) = (0, 0, 0);
    for t in list() {
        let violations = smc::violations();
        let mut result = (t.run)();
        // Every call checks the registers, so any test can find a broken one.
        if smc::violations() != violations {
            result = Err(TestError::Failed);
        }
        let word = match result {
            Ok(()) => {
                passed += 1;
                "passed"
            }
            Err(TestError::Failed) => {
                failed += 1;
                second_core::stop();
                "failed"
            }
            Err(TestError::Ignored) => {
                ignored += 1;
                "ignored"
            }
        };
        println!("nwtest: test {} {word}", t.name);
    }
    println!(
        "nwtest: end passed={passed} failed={failed} ignored={ignored} smcs={}",
        smc::calls()
    );
}
