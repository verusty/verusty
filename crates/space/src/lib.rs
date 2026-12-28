//! The address spaces of the TA and its service, and the secure memory in them. See docs/TA.md, sections 1 and 2.
//!
//! `world` is the model: what there is and what S-EL0 reaches with it. `spaces` keeps the page tables and is proven to
//! follow the model. `tables` says how the hardware reads them, `hardware` what the image has to do for us, and
//! `user` what goes in and out of S-EL0. `example` shows that the contract of `Hardware` can be met.
//!
//! ```text
//! static memory: Spaces::empty()                              // 70 KB, never on a stack
//! // At boot, once this structure has its final place.
//! spaces.start(spaces.tables().as_ptr() as u64, pool, first entry of the kernel's root, programs, &mut hw);
//! spaces.build(TA, &program, &mut hw);
//! // Before `eret`, on the core that runs it: dsb ishst; isb; TTBR0_EL1 = spaces.root(TA); isb.
//! ```
#![no_std]

pub mod hardware;
// Arguments that only proofs use.
#[allow(unused_variables)]
pub mod spaces;
pub mod tables;
pub mod user;
pub mod world;

// Only for proofs. A normal build has no use for it.
#[cfg(verus_only)]
pub mod example;
