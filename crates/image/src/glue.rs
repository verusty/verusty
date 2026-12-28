//! What the verified code needs from the hardware. Nothing here decides anything.

use core::cell::UnsafeCell;

use spin::mutex::SpinMutex;
use verusty_adapter::config::PAGE_WORDS;
use verusty_adapter::machine::Glue;
use verusty_adapter::window::{Window, WINDOW};
use verusty_manager::spmc::Spmc;
use verusty_space::hardware::Hardware;
use verusty_space::spaces::{asid_of, Spaces, SECURE_PAGES};
use verusty_space::user::LOG_BYTES;

use crate::console::println;
use crate::{arch, programs};

/// All that the kernel knows, for one core at a time. A core holds the lock for a whole step, but not while S-EL0 runs.
/// Exceptions are masked, so it cannot be interrupted and wait for itself. After a panic in a step the lock stays closed.
pub static KERNEL: SpinMutex<Spmc> = SpinMutex::new(Spmc::empty());

/// The words of messages, in memory of Linux.
pub struct Messages;

impl Glue for Messages {
    fn sync(&mut self, window: &Window) {
        arch::seen_by_others(window.leaf());
        arch::sync_window();
    }

    /// Linux may write there at any time, so there must be no reference to that memory, and no word may be read
    /// twice. A volatile access gives both: one load for each word, of whatever is there.
    fn read(&mut self, window: &Window, offset: usize, words: usize, into: &mut [u64; PAGE_WORDS]) {
        arch::seen_by_others(window.leaf());
        let from = (WINDOW as usize + offset) as *const u64;
        for (n, word) in into[..words].iter_mut().enumerate() {
            // SAFETY: the adapter proves that the window shows a page, and that these words lie in it, aligned. No
            // Rust object is there.
            *word = unsafe { from.add(n).read_volatile() };
        }
    }

    fn write(&mut self, window: &Window, offset: usize, words: usize, from: &[u64; PAGE_WORDS]) {
        arch::seen_by_others(window.leaf());
        let to = (WINDOW as usize + offset) as *mut u64;
        for (n, word) in from[..words].iter().enumerate() {
            // SAFETY: as in `read`, and the adapter proves that the page is mapped for writing.
            unsafe { to.add(n).write_volatile(*word) };
        }
    }
}

const PAGE: usize = 4096;

#[repr(C, align(4096))]
struct Page([u64; PAGE_WORDS]);

/// The secure memory of programs at S-EL0. The entry code does not clear it, `Spaces::start` does.
#[repr(transparent)]
struct Pool(UnsafeCell<[Page; SECURE_PAGES]>);

// SAFETY: the kernel uses it only through `Memory`, with the lock, and S-EL0 gets a page only from verified code.
unsafe impl Sync for Pool {}

#[link_section = ".pool"]
static POOL: Pool = Pool(UnsafeCell::new(
    [const { Page([0; PAGE_WORDS]) }; SECURE_PAGES],
));

/// Its address for the kernel, which is also the physical one.
pub fn pool() -> u64 {
    POOL.0.get() as u64
}

/// Address of a secure page.
fn page_at(page: usize) -> *mut Page {
    assert!(page < SECURE_PAGES);
    // SAFETY: just checked.
    unsafe { POOL.0.get().cast::<Page>().add(page) }
}

/// What programs at S-EL0 get and lose. And what they say: one text at most in each step. It gets to the console when the
/// step is over and the lock is free.
pub struct Memory {
    text: [u8; LOG_BYTES as usize],
    len: usize,
    name: &'static str,
}

impl Memory {
    pub const fn new() -> Self {
        Memory {
            text: [0; LOG_BYTES as usize],
            len: 0,
            name: "",
        }
    }

    /// One line for the text. A program can print nothing that looks like a line of the kernel.
    pub fn say(&mut self) {
        if self.len > 0 {
            println!("{}: {}", self.name, self.text[..self.len].escape_ascii());
            self.len = 0;
        }
    }
}

extern "C" {
    fn copy_from_user(ttbr: u64, from: u64, to: *mut u8, len: usize);
    fn copy_to_user(ttbr: u64, from: *const u8, to: u64, len: usize);
}

impl Hardware for Memory {
    fn clear(&mut self, _: &Spaces, page: usize) {
        let to = page_at(page);
        // SAFETY: the verified code proves that no space can write there. No core runs in a space that can.
        unsafe { to.write_bytes(0, 1) };
        arch::seen_by_others(to);
    }

    fn fill(&mut self, _: &Spaces, page: usize, from: u64) {
        let programs = programs::range();
        assert!(programs.start <= from && from + PAGE as u64 <= programs.end);
        let to = page_at(page);
        // SAFETY: a page of a static that nobody changes, and `to` as in `clear`.
        unsafe { to.copy_from_nonoverlapping(from as *const Page, 1) };
        arch::seen_by_others(to);
    }

    fn flush(&mut self, spaces: &Spaces, s: usize) {
        arch::seen_by_others(spaces);
        arch::flush_space(asid_of(s));
    }

    fn copy_in(&mut self, spaces: &Spaces, s: usize, from: u64, page: usize, len: usize) {
        arch::seen_by_others(spaces);
        assert!(0 < len && len <= PAGE);
        let to = page_at(page).cast();
        // SAFETY: the verified code proves that S-EL0 may read there. The processor checks it again.
        unsafe { copy_from_user(spaces.root(s), from, to, len) };
        arch::kernel_is_alone();
    }

    fn copy_out(&mut self, spaces: &Spaces, page: usize, s: usize, to: u64, len: usize) {
        arch::seen_by_others(spaces);
        assert!(0 < len && len <= PAGE);
        let from = page_at(page).cast();
        // SAFETY: as above, for writing.
        unsafe { copy_to_user(spaces.root(s), from, to, len) };
        arch::kernel_is_alone();
    }

    fn print(&mut self, spaces: &Spaces, s: usize, from: u64, len: usize) {
        arch::seen_by_others(spaces);
        assert!(self.len == 0, "a text that nobody has printed");
        self.name = ["TA", "service"][s];
        let text = &mut self.text[..len];
        // SAFETY: as in `copy_in`, and `text` has the room.
        unsafe { copy_from_user(spaces.root(s), from, text.as_mut_ptr(), len) };
        arch::kernel_is_alone();
        self.len = len;
    }
}
