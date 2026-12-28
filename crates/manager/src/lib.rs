//! Verusty as the partition manager at S-EL1: what TF-A brings by FF-A, and what it gets back. See docs/FFA.md.
//!
//! `spmc` is the top of all verified code, also for the way by SMC, and `table` says what a call by FF-A does. `abi` has the numbers and the registers of each answer.
//! `shares` keeps the memory that Linux shares, `descriptor` reads what Linux says of it, and `handle` names it.
#![no_std]

pub mod abi;
pub mod descriptor;
pub mod handle;
#[allow(unused_variables)]
pub mod shares;
#[allow(unused_variables)]
pub mod spmc;
pub mod table;

// Only for proofs. A normal build has no use for them.
#[cfg(verus_only)]
pub mod example;
#[cfg(verus_only)]
pub mod theorems;
