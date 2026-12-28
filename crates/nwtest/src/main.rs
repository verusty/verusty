//! Normal-world test program. TF-A starts it in place of U-Boot, at EL1 non-secure.
//! It sends SMCs that a well-behaved driver never would. See docs/TESTING.md.
#![no_std]
#![no_main]

mod arch;
mod console;
mod ffa;
mod ffa_tests;
mod framework;
mod hostile;
mod message;
mod second_core;
mod session;
mod smc;
mod tests;

use aarch64_rt::{entry, exception_handlers, ExceptionHandlers, RegisterStateRef};
use arm_sysregs::el1::accessors::{read_esr_el1, read_far_el1};
use console::println;
use smccc::{psci, Smc};

// 128 KB of stack: a debug build keeps several copies of two pages there, and 64 KB were too few. The entry code of the crate also clears .bss and lets EL1 use the floating-point
// registers, which `arch::smc` needs. TF-A has masked all interrupts, and they stay so.
entry!(main, 32);
fn main(_: u64, _: u64, _: u64, _: u64) -> ! {
    arch::enable_vectors();
    framework::run_all();
    power_off()
}

fn power_off() -> ! {
    let result = psci::system_off::<Smc>();
    // The runner waits for QEMU to end, so coming back here ends in its time limit.
    println!("nwtest: panic SYSTEM_OFF returned {result:?}");
    loop {
        core::hint::spin_loop();
    }
}

/// Every unexpected exception ends the run: the state after it is not worth testing.
/// The report uses the stack of the program. Without a usable one there is no report, and the runner
/// stops the run at its time limit.
struct Exceptions;
exception_handlers!(Exceptions);

impl ExceptionHandlers for Exceptions {
    extern "C" fn sync_current(state: RegisterStateRef) {
        exception("synchronous", &state)
    }
    extern "C" fn irq_current(state: RegisterStateRef) {
        exception("IRQ", &state)
    }
    extern "C" fn fiq_current(state: RegisterStateRef) {
        exception("FIQ", &state)
    }
    extern "C" fn serror_current(state: RegisterStateRef) {
        exception("SError", &state)
    }
    // Nothing runs at EL0, so the others keep the panic that the crate gives them.
}

fn exception(kind: &str, state: &RegisterStateRef) -> ! {
    println!(
        "nwtest: panic exception {kind} esr={:#x} elr={:#x} far={:#x}",
        read_esr_el1().bits(),
        state.elr,
        read_far_el1().bits()
    );
    power_off()
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    println!("nwtest: panic {info}");
    power_off()
}
