//! Normal-world test program. TF-A starts it in place of U-Boot, at EL1 non-secure.
//! It sends SMCs that a well-behaved driver never would. See docs/TESTING.md.
#![no_std]
#![no_main]

mod arch;
mod console;
mod framework;
mod smc;
mod tests;

use console::println;

const PSCI_SYSTEM_OFF: u64 = 0x8400_0008;

/// Called from the entry code with a stack and cleared .bss.
#[no_mangle]
extern "C" fn nwtest_main() -> ! {
    framework::run_all(tests::TESTS);
    power_off()
}

fn power_off() -> ! {
    arch::plain_smc(PSCI_SYSTEM_OFF);
    // The runner waits for QEMU to end, so coming back here ends in its time limit.
    println!("nwtest: panic SYSTEM_OFF returned");
    arch::halt()
}

/// Every unexpected exception ends the run: the state after it is not worth testing.
#[no_mangle]
extern "C" fn nwtest_exception(esr: u64, elr: u64, far: u64, vector: u64) -> ! {
    println!("nwtest: panic exception vector={vector} esr={esr:#x} elr={elr:#x} far={far:#x}");
    power_off()
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    println!("nwtest: panic {info}");
    power_off()
}
