//! What a program at S-EL0 is built from: a TA, or the service. docs/TA.md, section 5, has the interface to the kernel.
//!
//! A TA implements [`Ta`] and ends with `ta!(Its, Its::NEW)`. `src/bin/test-ta.rs` is an example.
//!
//! The programs are compiled without floating point, since the only target of this repository has none. The kernel keeps
//! the registers of S-EL0 for it, so assembly may use them, and so may a program built for `aarch64-unknown-none`.
//!
//! A crash ends the TA, with all its sessions. These are crashes: every instruction that EL1 can refuse, such as SVE,
//! `wfi`, `dc zva` and reading CTR_EL0; and an access that is not aligned.
#![no_std]

pub mod kernel;
pub mod params;
#[doc(hidden)]
pub mod start;

pub use params::{Kind, Params, Shared};

/// A result other than success, as GlobalPlatform numbers them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Error(pub u32);

impl Error {
    pub const ACCESS_DENIED: Error = Error(0xffff_0001);
    pub const BAD_PARAMETERS: Error = Error(0xffff_0006);
    pub const NOT_SUPPORTED: Error = Error(0xffff_000a);
    pub const OUT_OF_MEMORY: Error = Error(0xffff_000c);
    pub const SHORT_BUFFER: Error = Error(0xffff_0010);
}

pub type Result<T = ()> = core::result::Result<T, Error>;

/// A TA with one instance and many sessions. The kernel lets one call in at a time, so there is no lock.
pub trait Ta {
    /// Before the first session.
    fn create(&mut self) -> Result {
        Ok(())
    }

    /// A new session. The kernel keeps the word, and gives it back with each call of this session.
    fn open(&mut self, params: &mut Params) -> Result<u64>;

    fn invoke(&mut self, session: u64, command: u32, params: &mut Params) -> Result;

    fn close(&mut self, _session: u64) {}

    /// After the last session.
    fn destroy(&mut self) {}
}

/// Makes `$first`, of type `$ta`, the TA of this program.
#[macro_export]
macro_rules! ta {
    ($ta:ty, $first:expr) => {
        $crate::start!(ta_main);

        extern "C" fn ta_main(entry: &$crate::start::Entry) -> ! {
            static mut TA: $ta = $first;
            // SAFETY: the kernel lets in one call at a time, and this function does not return, so there is no other
            // reference.
            let ta = unsafe { &mut *(&raw mut TA) };
            $crate::start::run_ta(ta, entry)
        }
    };
}

/// Makes `$serve`, a `fn([u64; 4], &[u8], &mut [u8]) -> ([u64; 4], usize)`, the service of this program. It gets the
/// words and the input of a TA, and returns words and the length of what it wrote.
#[macro_export]
macro_rules! service {
    ($serve:path) => {
        $crate::start!(service_main);

        extern "C" fn service_main(entry: &$crate::start::Entry) -> ! {
            #[link_section = ".bss.pages"]
            static mut PAGES: $crate::start::Pages = $crate::start::Pages::EMPTY;
            // SAFETY: as for a TA.
            let pages = unsafe { &mut *(&raw mut PAGES) };
            $crate::start::run_service($serve, pages, entry)
        }
    };
}

/// Writes one line to the secure console. What does not fit into 256 bytes is cut off.
#[macro_export]
macro_rules! log {
    ($($arg:tt)*) => { $crate::kernel::log_line(format_args!($($arg)*)) };
}
