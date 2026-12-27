//! What Linux may ask of Verusty through OP-TEE's SMC interface, and what it gets. See docs/ADAPTER.md.
//!
//! `smc` answers fast calls, `machine` drives a yielding call step by step, `message` says what a message
//! asks for, `ram` what normal memory is, `window` how we reach it, `registry` what Linux registered.
//!
//! `outcome` says what a call does as a whole, and proves what follows. `turn` ties a call to the core. `example` shows
//! that the contract of `Glue` can be met.
//!
//! The image uses it like this. `Hardware` implements `machine::Glue`: `sync` tells the compiler that the tables
//! are read, then come `dsb ishst`, `tlbi vaae1is` for the window, `dsb ish`, `isb`; `read` and `write` are loops
//! of single 64-bit volatile accesses at `window::WINDOW + offset`.
//!
//! ```text
//! static KERNEL: SpinMutex<Adapter> = SpinMutex::new(Adapter::empty());    // 150 KB, never on a stack
//!
//! // At boot. Both functions return false if the device tree or the address makes no sense.
//! let mut map = RamMap::new(SECURE);
//! map.add(start, size);                                                    // each enabled memory node
//! let leaf = adapter.window().leaf().as_ptr() as u64;
//! adapter.start(map, leaf);
//! // Then TTBR1_EL1 = address of adapter.window().root(), on every core.
//!
//! // Calls. x is x0 to x7. The four words go into x1 to x4 for TF-A, with the upper halves clear.
//! smc::fast_call(x)                                                        // no lock
//! KERNEL.lock().call(core, x, &mut Hardware)                               // core: as for the stack
//! ```
#![no_std]

pub mod config;
pub mod machine;
pub mod message;
pub mod outcome;
pub mod ram;
pub mod registry;
pub mod smc;
pub mod window;

// Only for proofs. A normal build has no use for them.
#[cfg(verus_only)]
pub mod example;
#[cfg(verus_only)]
pub mod turn;
