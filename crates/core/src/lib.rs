//! The verified core of Verusty. It knows nothing of the formats of OP-TEE or FF-A.
//!
//! Calls that can stop in the middle, see docs/THREADS.md:
//! `model` says what may happen, `invariant` what is true in every reachable state,
//! `theorems` what follows, `runs` that the model can do its work, `thread` is the code,
//! and `route` a small trial of how the code goes under a lock.
#![no_std]

pub mod model;
pub mod thread;

// Only proofs. A normal build has no use for them.
#[cfg(verus_only)]
pub mod invariant;
#[cfg(verus_only)]
pub mod runs;
#[cfg(verus_only)]
pub mod theorems;

// The kernel does not use the trial.
#[cfg(any(verus_only, test))]
pub mod route;

#[cfg(test)]
mod tests;
