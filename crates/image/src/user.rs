//! S-EL0, and the registers that Linux may have in use while it runs. user.S has the instructions.
//!
//! TF-A keeps the general registers of the two worlds apart, SP_EL0, TPIDR_EL0 and most registers of EL1. It leaves alone
//! those here, so whoever changes them has to put them back.

use core::arch::asm;
use core::cell::UnsafeCell;
use core::mem::offset_of;

use verusty_space::user::{Frame, Trap};

use crate::console::println;
use crate::{arch, CORES};

/// The longest vectors of the architecture, 2048 bits.
const Z_BYTES: usize = 256;

/// Of Linux, for one core. `zcr` and `p` only on a chip with SVE.
#[repr(C, align(16))]
struct Vectors {
    zcr: u64,
    fpcr: u64,
    fpsr: u64,
    /// 0 until the first use, and then for ever the number of the core and 1.
    owner: u64,
    /// Z0 to Z31, one after the other in the length of this chip. Without SVE V0 to V31.
    z: [u8; 32 * Z_BYTES],
    /// P0 to P15 and FFR, an eighth of the length of Z.
    p: [u8; 17 * Z_BYTES / 8],
}

/// For each core, used only between `Linux::save` and `load` on that core.
struct OfLinux(UnsafeCell<[Vectors; CORES]>);

// SAFETY: `vectors` gives each core its own part.
unsafe impl Sync for OfLinux {}

static OF_LINUX: OfLinux = OfLinux(UnsafeCell::new(
    [const {
        Vectors {
            zcr: 0,
            fpcr: 0,
            fpsr: 0,
            owner: 0,
            z: [0; 32 * Z_BYTES],
            p: [0; 17 * Z_BYTES / 8],
        }
    }; CORES],
));

fn vectors() -> *mut Vectors {
    // SAFETY: the number is below `CORES`.
    unsafe { OF_LINUX.0.get().cast::<Vectors>().add(arch::core_number()) }
}

core::arch::global_asm!(
    include_str!("user.S"),
    V = const offset_of!(Frame, v),
    FPCR = const offset_of!(Frame, fpcr),
    SP = const offset_of!(Frame, sp),
    PSTATE = const offset_of!(Frame, pstate),
    Z = const offset_of!(Vectors, z),
    P = const offset_of!(Vectors, p),
    tables = sym crate::memory::TABLES,
);

// user.S loads and stores these in pairs.
const _: () = {
    assert!(offset_of!(Frame, x) == 0 && size_of::<Frame>() == 816);
    assert!(offset_of!(Frame, pc) == offset_of!(Frame, sp) + 8);
    assert!(offset_of!(Frame, thread) == offset_of!(Frame, pstate) + 8);
    assert!(offset_of!(Frame, fpsr) == offset_of!(Frame, fpcr) + 8);
    assert!(offset_of!(Vectors, zcr) == 0 && offset_of!(Vectors, fpcr) == 8);
    assert!(offset_of!(Vectors, fpsr) == 16);
};

extern "C" {
    fn run_user(frame: &mut Frame, ttbr: u64) -> u64;
    fn start_sve() -> usize;
    fn save_sve(to: *mut Vectors);
    fn load_sve(from: *const Vectors);
    fn save_simd(to: *mut Vectors);
    fn load_simd(from: *const Vectors);
}

/// Four bits of an identification register. 0 means that the chip does not have the feature.
macro_rules! feature {
    ($register:literal, $at:literal) => {{
        let bits: u64;
        // SAFETY: only reads a register.
        unsafe { asm!(concat!("mrs {}, ", $register), out(reg) bits, options(nomem, nostack, preserves_flags)) };
        bits >> $at & 0xf
    }};
}

fn has_sve() -> bool {
    feature!("id_aa64pfr0_el1", 32) != 0
}

/// Some other kind of counters, without PMUSERENR_EL0, is 15.
fn has_pmu() -> bool {
    !matches!(feature!("id_aa64dfr0_el1", 8), 0 | 15)
}

/// What Verusty asks of TF-A, on the first core at boot, before `start_core` relies on it.
pub fn announce_demands() {
    if has_sve() {
        println!("This chip has SVE. If nothing follows, build TF-A with ENABLE_SVE_FOR_SWD=1");
    }
}

/// On each core when it starts. Stops if it has registers that we do not keep.
pub fn start_core() {
    assert!(
        feature!("id_aa64pfr0_el1", 16) != 15 && feature!("id_aa64pfr0_el1", 20) != 15,
        "this chip has no floating point"
    );
    assert!(
        feature!("id_aa64pfr1_el1", 24) == 0,
        "this chip has SME, and Verusty does not keep its registers for Linux"
    );
    if has_sve() {
        // SAFETY: it uses no memory, and Linux has nothing in these registers yet.
        let bytes = unsafe { start_sve() };
        assert!(
            bytes.is_multiple_of(16) && (16..=Z_BYTES).contains(&bytes),
            "vectors of {bytes} bytes"
        );
    }
}

/// The registers of Linux, while they are saved. S-EL0 can run only with one of these. Not dropped, but loaded.
pub struct Linux {
    pmuserenr: u64,
}

impl Linux {
    /// Before S-EL0 runs for the first time in an SMC.
    pub fn save() -> Self {
        // Two cores with one place would hardly ever meet there, as only one of them is in the TA. But then Linux would get
        // the registers of another core back. So this stops the second one that comes.
        let me = arch::core_number() as u64 + 1;
        // SAFETY: the part of this core.
        unsafe {
            let owner = &mut (*vectors()).owner;
            assert!(*owner == 0 || *owner == me, "the place of another core");
            *owner = me;
        }
        // SAFETY: the assembly writes only to the part of this core, which has the room. The kernel itself has no
        // values in these registers.
        unsafe {
            if has_sve() {
                save_sve(vectors())
            } else {
                save_simd(vectors())
            }
        };
        let mut pmuserenr = 0;
        if has_pmu() {
            // SAFETY: the counters of performance trap at S-EL0 from here on. No effect on the kernel.
            unsafe {
                asm!("mrs {}, pmuserenr_el0", "msr pmuserenr_el0, xzr", out(reg) pmuserenr, options(nomem, nostack, preserves_flags))
            };
        }
        // AMUSERENR_EL0 is left as it is: TF-A lets the secure world touch no register of the activity monitors, not even
        // this one. scripts/pack.py keeps them out of programs.
        Linux { pmuserenr }
    }

    /// Before we go back to Linux. Nothing of S-EL0 is left in these registers.
    pub fn load(self) {
        if has_pmu() {
            // SAFETY: as it was.
            unsafe {
                asm!("msr pmuserenr_el0, {}", in(reg) self.pmuserenr, options(nomem, nostack, preserves_flags))
            };
        }
        // SAFETY: `save` has written there on this core, and we have been here since.
        unsafe {
            if has_sve() {
                load_sve(vectors())
            } else {
                load_simd(vectors())
            }
        }
    }
}

/// Runs S-EL0 with the registers in `frame` until it stops, and leaves its registers there. `ttbr` is from the kernel.
pub fn run(_: &Linux, frame: &mut Frame, ttbr: u64) -> Trap {
    loop {
        // SAFETY: `Next::User` brought both. The tables behind `ttbr` give S-EL0 only its own memory, and have the first
        // entry of ours. What S-EL0 can do to `PSTATE`, the kernel has proven to be harmless.
        let kind = unsafe { run_user(frame, ttbr) };
        let (esr, far): (u64, u64);
        // SAFETY: only reads registers. Nothing has changed them since the exception.
        unsafe {
            asm!("mrs {}, esr_el1", "mrs {}, far_el1", out(reg) esr, out(reg) far, options(nomem, nostack, preserves_flags))
        };
        arch::kernel_is_alone();
        match kind {
            0 => {
                if esr >> 26 != 0x15 {
                    println!(
                        "verusty: crash at S-EL0: ESR {esr:#x} PC {:#x} FAR {far:#x}",
                        frame.pc
                    );
                }
                return Trap::Synchronous { esr };
            }
            // Of the secure world. We have enabled none.
            1 => arch::report_interrupt(),
            // Of Linux. It stays pending until we are back there.
            2 => return Trap::Foreign,
            _ => panic!("SError at S-EL0: ESR {esr:#x} PC {:#x}", frame.pc),
        }
    }
}
