//! The boot image of Verusty: BL32, at S-EL1, under TF-A's dispatcher for OP-TEE or the one for FF-A.
//!
//! It starts, adds itself to the device tree, hands its entry points to TF-A, and passes calls to the verified
//! code. docs/BOOT.md describes the start, docs/ADAPTER.md the calls by SMC, docs/FFA.md those by FF-A.
#![no_std]
#![no_main]

mod arch;
mod check;
mod console;
mod devicetree;
mod ffa;
mod glue;
mod memory;
mod programs;
mod user;

use arm_sysregs::el1::registers::{SctlrEl1, TcrEl1};
use console::println;
use core::arch::global_asm;
use glue::{Memory, Messages, KERNEL};
use memory::LowerHalf;
use verusty_adapter::config::CORES;
use verusty_adapter::ram::{RamMap, Range};
use verusty_adapter::{smc, window};
use verusty_manager::abi;
use verusty_manager::spmc::{Spmc, Step};
use verusty_space::user::Frame;

/// The start needs the most: a debug build has four copies of the whole table of the core on the stack, some 14 KB each.
/// `boot` checks how much.
const STACK_SIZE: usize = 96 * 1024;
/// From one stack to the next: below each lies a page that is not mapped, so that an overflow faults.
const STACK_STRIDE: usize = STACK_SIZE + 4096;

/// MMU and both caches off, little endian, no pointer authentication. Set are the bits that are
/// reserved as one in Armv8.0, and the alignment checks for data and for sp at EL1 and EL0. And NTWE: S-EL0 may use `wfe`.
/// The architecture lets it trap only if it would really wait, so a TA with it would crash now and then.
const SCTLR_OFF: SctlrEl1 = SctlrEl1::LSMAOE
    .union(SctlrEl1::NTLSMD)
    .union(SctlrEl1::SPAN)
    .union(SctlrEl1::EIS)
    .union(SctlrEl1::TSCXT)
    .union(SctlrEl1::EOS)
    .union(SctlrEl1::NTWE)
    .union(SctlrEl1::A)
    .union(SctlrEl1::SA)
    .union(SctlrEl1::SA0);
/// MMU and both caches on. WXN: whatever is writable is not executable, also if a page table says so.
const SCTLR_ON: SctlrEl1 = SCTLR_OFF
    .union(SctlrEl1::M)
    .union(SctlrEl1::C)
    .union(SctlrEl1::I)
    .union(SctlrEl1::WXN);

/// Pages of 4 KB in both halves. The hardware reads the tables through the caches, inner shareable, as we write
/// them. The upper half is off until `use_window`. entry.S adds the size of physical addresses.
const TCR: TcrEl1 = {
    let write_back = 0b01;
    let inner_shareable = 0b11;
    TcrEl1::EPD1
        .with_t0sz(64 - memory::ADDRESS_BITS)
        .with_tg0(0b00)
        .with_irgn0(write_back)
        .with_orgn0(write_back)
        .with_sh0(inner_shareable)
        .with_t1sz(window::TOP.leading_ones() as u8)
        .with_tg1(0b10)
        .with_irgn1(write_back)
        .with_orgn1(write_back)
        .with_sh1(inner_shareable)
};

global_asm!(
    include_str!("entry.S"),
    CORES = const CORES,
    STACK_SIZE = const STACK_SIZE,
    STACK_STRIDE = const STACK_STRIDE,
    SCTLR_OFF = const SCTLR_OFF.bits(),
    SCTLR_ON = const SCTLR_ON.bits(),
    TCR = const TCR.bits(),
    IPS_SHIFT = const TcrEl1::IPS_SHIFT,
    MAIR = const window::MAIR,
    tables = sym memory::TABLES,
    boot = sym boot,
    yielding_smc = sym yielding_smc,
    fast_smc = sym fast_smc,
    cpu_on = sym cpu_on,
    cpu_resume = sym cpu_resume,
    cpu_off = sym cpu_off,
    fiq = sym fiq,
    system_off = sym system_off,
    system_reset = sym system_reset,
    exception = sym exception,
    ffa_call = sym ffa_call,
    MSG_WAIT = const ffa::MSG_WAIT,
);

/// Runs once, on the first core, before the normal world starts. `tree` is the address of the device tree.
/// Returns how to go on: 1 for FF-A, where TF-A comes back behind our `smc`, and 0 for the table of entries.
extern "C" fn boot(tree: usize) -> u64 {
    console::init();
    assert!(arch::bss_is_clear(), ".bss is not clear");
    let level = arch::exception_level();
    assert!(level == 1, "started at EL{level}, not at EL1");
    // SAFETY: the only one, since this function runs once.
    let mut lower_half = unsafe { LowerHalf::new() };
    // SAFETY: the MMU is off, TF-A has started no other core, and the tables map our image and the UART.
    unsafe { arch::first_mmu_on() };
    lower_half.mark_active();

    let build = if cfg!(debug_assertions) {
        "debug"
    } else {
        "release"
    };
    println!("Verusty {}, {} build", env!("CARGO_PKG_VERSION"), build);
    user::announce_demands();
    user::start_core();

    let ffa = ffa::is_offered();
    assert!(
        tree != 0,
        "TF-A passed no device tree. With spmd on QEMU it needs SPMC_OPTEE=1"
    );
    let room = tree..tree + devicetree::ROOM;
    // SAFETY: the normal world does not run yet, and TF-A has finished with the tree.
    let ready = unsafe { lower_half.with_normal(room, |bytes| start_kernel(ffa, tree, bytes)) };
    assert!(ready, "the kernel refuses the normal memory or its tables");
    use_window();

    check::this_core();
    check::window_is_closed();
    let pages = check::lower_half(0..0);
    let used = check::stack_used();
    // A panic at the deepest place needs room for its report.
    assert!(
        used <= STACK_SIZE / 4 * 3,
        "{used} bytes of the stack are used"
    );
    println!("verusty: checked: {pages} pages mapped as planned, {used} of {STACK_SIZE} bytes of the stack used");
    if ffa {
        ffa::register_other_cores();
    }
    println!(
        "verusty: core {:#x} ready, handing over to TF-A",
        arch::core_id()
    );
    ffa as u64
}

/// Tells the kernel what normal memory is, and Linux where we are. False if the kernel refuses.
fn start_kernel(ffa: bool, tree: usize, bytes: &mut [u8]) -> bool {
    let mut map = RamMap::new(Range {
        start: memory::SECURE.start,
        end: memory::SECURE.end,
    });
    let room = tree as u64..tree as u64 + bytes.len() as u64;
    let mut complete = true;
    let mut tree_is_normal = false;
    devicetree::normal_memory(bytes, |found| {
        tree_is_normal |= found.start <= room.start && room.end <= found.end;
        complete &= map.add(found.start, found.end - found.start);
    });
    assert!(tree_is_normal, "the device tree is not in normal memory");
    devicetree::announce(bytes, memory::OURS, !ffa).expect("room in the device tree");

    let mut kernel = KERNEL.lock();
    let leaf = kernel.endpoint().window().leaf().as_ptr() as u64;
    let tables = kernel.endpoint().spaces_at().as_ptr() as u64;
    let image = programs::range();
    complete
        && kernel.start(
            ffa,
            map,
            leaf,
            programs::built_in(),
            tables,
            glue::pool(),
            memory::first_entry(),
            (image.start, image.end),
            &mut Memory::new(),
        )
}

/// Lets this core use the window. Each core has to.
fn use_window() {
    let root = KERNEL.lock().endpoint().window().root().as_ptr();
    // SAFETY: the tables lie in a static, and only verified code writes them.
    unsafe { arch::use_window(root.cast()) };
}

/// Four words for the normal world. In C's rules they come back in x0 and x1, where entry.S takes them.
#[repr(C)]
struct Answer([u32; 4]);

/// Calls that may be suspended, new ones and those that go on. The arguments are x0 to x7, chosen by the normal world.
#[allow(clippy::too_many_arguments)]
extern "C" fn yielding_smc(
    x0: u64,
    x1: u64,
    x2: u64,
    x3: u64,
    x4: u64,
    x5: u64,
    x6: u64,
    x7: u64,
) -> Answer {
    let x = [x0, x1, x2, x3, x4, x5, x6, x7];
    let words = until_linux(|kernel, frame, memory| {
        kernel.smc(arch::core_number(), x, frame, &mut Messages, memory)
    });
    Answer([0, 1, 2, 3].map(|n| words[n] as u32))
}

/// By FF-A, from one `smc` in entry.S to the next: what TF-A brings, and then the answer, both in x0 to x7. It may be a call of
/// Linux or a message of TF-A itself.
extern "C" fn ffa_call(x: &mut [u64; 8]) {
    let core = arch::core_number();
    if x[0] as u32 == abi::INTERRUPT {
        // It has to be taken from the GIC first, or it comes back for ever.
        arch::report_interrupt();
    }
    if ffa::is_core_off(x) {
        println!("verusty: core {:#x} off", arch::core_id());
    }
    *x = until_linux(|kernel, frame, memory| kernel.call(core, *x, frame, &mut Messages, memory));
}

/// The first step, and then S-EL0 and further steps, until there is something for Linux.
fn until_linux(first: impl FnOnce(&mut Spmc, &mut Frame, &mut Memory) -> Step) -> [u64; 8] {
    let core = arch::core_number();
    let mut frame = EMPTY;
    let mut memory = Memory::new();
    // The lock is free again at the end of each of these statements, so S-EL0 never runs with it.
    let mut next = first(&mut KERNEL.lock(), &mut frame, &mut memory);
    let mut linux = None;
    loop {
        let ttbr = match next {
            Step::User { ttbr } => ttbr,
            Step::Return(words) => {
                if let Some(linux) = linux {
                    user::Linux::load(linux);
                }
                return words;
            }
        };
        let linux = linux.get_or_insert_with(user::Linux::save);
        let trap = user::run(linux, &mut frame, ttbr);
        next = KERNEL
            .lock()
            .trap(core, trap, &mut frame, &mut Messages, &mut memory);
        // The console is slow, so other cores do not wait for it.
        memory.say();
    }
}

/// Before the kernel has filled it.
const EMPTY: Frame = Frame {
    x: [0; 31],
    sp: 0,
    pc: 0,
    pstate: 0,
    thread: 0,
    fpcr: 0,
    fpsr: 0,
    unused: 0,
    v: [0; 64],
};

/// Calls that run to their end. They need no state, so no lock.
#[allow(clippy::too_many_arguments)]
extern "C" fn fast_smc(
    x0: u64,
    x1: u64,
    x2: u64,
    x3: u64,
    x4: u64,
    x5: u64,
    x6: u64,
    x7: u64,
) -> Answer {
    Answer(smc::fast_call([x0, x1, x2, x3, x4, x5, x6, x7]))
}

extern "C" fn cpu_on() {
    use_window();
    user::start_core();
    check::this_core();
    println!(
        "verusty: core {:#x} on, number {}",
        arch::core_id(),
        arch::core_number()
    );
}

/// After a suspend with power down. Says nothing, since Linux may suspend a core whenever it is idle.
extern "C" fn cpu_resume() {
    use_window();
    user::start_core();
    check::this_core();
}

extern "C" fn cpu_off() {
    println!("verusty: core {:#x} off", arch::core_id());
}

/// A secure interrupt arrived while the normal world ran.
extern "C" fn fiq() {
    arch::report_interrupt();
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
    // One text, so that no other core can come in between.
    println!(
        "verusty: exception: {kind} from {origin} on core {:#x}\n  \
         ESR {esr:#x} ELR {elr:#x} FAR {far:#x} SPSR {spsr:#x}",
        arch::core_id()
    );
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    if arch::start_reporting() {
        println!("verusty: panic on core {:#x}: {info}", arch::core_id());
    }
    arch::stop()
}
