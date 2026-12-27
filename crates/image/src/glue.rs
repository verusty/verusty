//! What the verified adapter needs from the hardware. Nothing here decides anything.

use spin::mutex::SpinMutex;
use verusty_adapter::config::PAGE_WORDS;
use verusty_adapter::machine::{Adapter, Glue};
use verusty_adapter::window::{Window, WINDOW};

use crate::arch;

/// All that the kernel knows, for one core at a time. A core holds the lock for a whole call. Exceptions are masked,
/// so it cannot be interrupted and wait for itself. After a panic in a call the lock stays closed.
pub static KERNEL: SpinMutex<Adapter> = SpinMutex::new(Adapter::empty());

pub struct Hardware;

impl Glue for Hardware {
    fn sync(&mut self, window: &Window) {
        arch::tables_are_read(window.leaf());
        arch::sync_window();
    }

    /// Linux may write there at any time, so there must be no reference to that memory, and no word may be read
    /// twice. A volatile access gives both: one load for each word, of whatever is there.
    fn read(&mut self, window: &Window, offset: usize, words: usize, into: &mut [u64; PAGE_WORDS]) {
        arch::tables_are_read(window.leaf());
        let from = (WINDOW as usize + offset) as *const u64;
        for (n, word) in into[..words].iter_mut().enumerate() {
            // SAFETY: the adapter proves that the window shows a page, and that these words lie in it, aligned. No
            // Rust object is there.
            *word = unsafe { from.add(n).read_volatile() };
        }
    }

    fn write(&mut self, window: &Window, offset: usize, words: usize, from: &[u64; PAGE_WORDS]) {
        arch::tables_are_read(window.leaf());
        let to = (WINDOW as usize + offset) as *mut u64;
        for (n, word) in from[..words].iter().enumerate() {
            // SAFETY: as in `read`, and the adapter proves that the page is mapped for writing.
            unsafe { to.add(n).write_volatile(*word) };
        }
    }
}
