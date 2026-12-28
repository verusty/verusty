//! Sessions with the built-in TA: who is in it, what it sees of Linux, what it finds in its registers, and who waits.
//! It knows nothing of the formats of OP-TEE or FF-A.
//!
//! `calls` has the words, `rules` says what each step does and what is true between two steps, `tas` is the code.
//! It uses `events` for the table of the core, `jobs` for what is kept of each call, and `registers`. `proofs` has the
//! reasons that all steps share, and `user` uses the interface as the adapter does.
#![no_std]

// Some arguments are only for proofs, and a normal build does not use them.
pub mod calls;
#[allow(unused_variables)]
pub mod events;
#[allow(unused_variables)]
pub mod jobs;
#[allow(unused_variables)]
pub mod registers;
#[allow(unused_variables)]
pub mod tas;

// Only proofs. A normal build has no use for them.
#[cfg(verus_only)]
pub mod proofs;
#[cfg(verus_only)]
pub mod rules;
#[cfg(verus_only)]
pub mod user;
