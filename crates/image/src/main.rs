//! The boot image of Verusty: BL32, at S-EL1, under TF-A's dispatcher for OP-TEE.
//!
//! Stage 0: it starts, hands its entry points to TF-A, and knows no SMC function yet.
//! The MMU is off. docs/BOOT.md says what follows from that.
#![no_std]
#![no_main]

mod arch;
mod console;

use arm_sysregs::el1::registers::SctlrEl1;
use console::println;
use core::arch::global_asm;

/// As many cores as TF-A supports on this platform. Each has its own stack.
const CORES: usize = 32;
const STACK_SIZE: usize = 16 * 1024;

/// MMU and both caches off, little endian, no pointer authentication. Set are the bits that are
/// reserved as one in Armv8.0, and the alignment checks for data and for sp at EL1 and EL0.
const SCTLR: u64 = SctlrEl1::LSMAOE
    .union(SctlrEl1::NTLSMD)
    .union(SctlrEl1::SPAN)
    .union(SctlrEl1::EIS)
    .union(SctlrEl1::TSCXT)
    .union(SctlrEl1::EOS)
    .union(SctlrEl1::A)
    .union(SctlrEl1::SA)
    .union(SctlrEl1::SA0)
    .bits();

/// The answer to a function that we do not know, as the SMC calling convention defines it.
const SMC_UNKNOWN_FUNCTION: u32 = 0xffff_ffff;

global_asm!(
    include_str!("entry.S"),
    CORES = const CORES,
    STACK_SIZE = const STACK_SIZE,
    SCTLR = const SCTLR,
    boot = sym boot,
    yielding_smc = sym yielding_smc,
    fast_smc = sym fast_smc,
    cpu_on = sym cpu_on,
    cpu_off = sym cpu_off,
    fiq = sym fiq,
    system_off = sym system_off,
    system_reset = sym system_reset,
    exception = sym exception,
);

/// Runs once, on the first core, before the normal world starts.
extern "C" fn boot() {
    console::init();
    assert!(arch::bss_is_clear(), ".bss is not clear");
    let build = if cfg!(debug_assertions) {
        "debug"
    } else {
        "release"
    };
    println!("Verusty {}, {} build", env!("CARGO_PKG_VERSION"), build);
    let level = arch::exception_level();
    assert!(level == 1, "started at EL{level}, not at EL1");
    println!(
        "verusty: core {:#x} ready, handing over to TF-A",
        arch::core_id()
    );
}

/// Calls that may be suspended. The argument is the function number, chosen by the normal world.
extern "C" fn yielding_smc(_function: u32) -> u32 {
    SMC_UNKNOWN_FUNCTION
}

/// Calls that run to their end.
extern "C" fn fast_smc(_function: u32) -> u32 {
    SMC_UNKNOWN_FUNCTION
}

extern "C" fn cpu_on() {
    println!("verusty: core {:#x} on", arch::core_id());
}

extern "C" fn cpu_off() {
    println!("verusty: core {:#x} off", arch::core_id());
}

/// A secure interrupt arrived while the normal world ran. We have enabled none, so this is a surprise,
/// but it has to be taken from the GIC, or it would come back at once and for ever.
extern "C" fn fiq() {
    match arch::take_interrupt() {
        Some(id) => println!("verusty: unexpected interrupt {id}"),
        None => println!("verusty: called for an interrupt, but none is pending"),
    }
}

extern "C" fn system_off() {
    println!("verusty: system off");
}

extern "C" fn system_reset() {
    println!("verusty: system reset");
}

/// `index` is the position in the vector table of the architecture.
extern "C" fn exception(index: u64, esr: u64, elr: u64, far: u64, spsr: u64) {
    let kind = ["synchronous", "IRQ", "FIQ", "SError"][(index % 4) as usize];
    let origin = ["EL1 with SP_EL0", "EL1", "EL0", "EL0 in AArch32"][(index / 4 % 4) as usize];
    println!(
        "verusty: exception: {kind} from {origin} on core {:#x}",
        arch::core_id()
    );
    println!("  ESR {esr:#x} ELR {elr:#x} FAR {far:#x} SPSR {spsr:#x}");
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    if arch::start_reporting() {
        println!("verusty: panic on core {:#x}: {info}", arch::core_id());
    }
    arch::stop()
}
