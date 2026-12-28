//! What Linux may ask of Verusty through OP-TEE's SMC interface, and what it gets. See docs/ADAPTER.md.
//!
//! `smc` answers fast calls. `serve` has the steps of all others: `Adapter::enter` for an SMC, and `Adapter::trap` when
//! S-EL0 stops. `machine` has the kernel's data, what is copied, and the registrations. `message` says what a message
//! asks for, `asks` what it asks of a TA, `ram` what normal memory is, `window` how we reach it, `registry` what Linux
//! registered. The calls into the TA themselves are in `verusty_calls`.
//!
//! `step` says what a step does as a whole, `outcome` the same for messages that need no TA, and `facts` proves what
//! follows. `turn` ties a call to the core. `example` shows that the contracts of `Glue` and `Manager` can be met.
//!
//! By FF-A a message is `ffa::Adapter::message`: the same step, between `adopt` and `sweep` of `lend`, which get memory from a
//! `promise::Manager` and give it back. `held` and `room` prove what follows.
//!
//! The image does not use this crate directly, but `verusty_manager::spmc::Spmc`, which has an `Adapter` in it, for both ways.
//! It implements `machine::Glue`: `sync` tells the compiler that the tables are read, then come `dsb ishst`, `tlbi vaae1is` for
//! the window, `dsb ish`, `isb`; `read` and `write` are loops of single 64-bit volatile accesses at `window::WINDOW + offset`.
//! And it implements `verusty_space::hardware::Hardware`.
//!
//! ```text
//! static KERNEL: SpinMutex<Spmc> = SpinMutex::new(Spmc::empty());          // never on a stack
//!
//! // At boot. All return false if the device tree or an address makes no sense.
//! let mut map = RamMap::new(SECURE);
//! map.add(start, size);                                                    // each enabled memory node
//! let leaf = spmc.endpoint().window().leaf().as_ptr() as u64;
//! let tables = spmc.endpoint().spaces_at().as_ptr() as u64;
//! spmc.start(ffa, map, leaf, built_in, tables, pool, kernel_table, programs, &mut hardware);
//! // Then TTBR1_EL1 = address of endpoint().window().root(), on every core.
//!
//! // Calls. x is x0 to x7, core the number of this core, frame its own place for the registers of S-EL0.
//! smc::fast_call(x)                                                        // by SMC only, no lock
//! let mut next = KERNEL.lock().smc(core, x, frame, &mut glue, &mut hardware);      // or call, by FF-A
//! while let Step::User { ttbr } = next {                                   // the lock is free
//!     let trap = run_user(frame, ttbr);                                    // until S-EL0 stops
//!     next = KERNEL.lock().trap(core, trap, frame, &mut glue, &mut hardware);
//! }
//! // By SMC the first four words of Step::Return go into x1 to x4 for TF-A. By FF-A all eight go into x0 to x7.
//! ```
#![no_std]

#[allow(unused_variables)]
pub mod asks;
pub mod config;
#[allow(unused_variables)]
pub mod ffa;
#[allow(unused_variables)]
pub mod lend;
#[allow(unused_variables)]
pub mod machine;
pub mod message;
pub mod outcome;
pub mod promise;
pub mod ram;
pub mod registry;
#[allow(unused_variables)]
pub mod serve;
pub mod smc;
pub mod step;
pub mod window;

// Only for proofs. A normal build has no use for them.
#[cfg(verus_only)]
pub mod example;
#[cfg(verus_only)]
pub mod facts;
#[cfg(verus_only)]
pub mod held;
#[cfg(verus_only)]
pub mod room;
#[cfg(verus_only)]
pub mod turn;
