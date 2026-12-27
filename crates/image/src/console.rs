//! The secure console: a PL011 that TF-A leaves to us.
//!
//! There is no lock. With the MMU off, all data accesses are to device memory, where exclusive and
//! atomic instructions are not guaranteed to work. Two cores that print at once mix their characters, and nothing
//! else goes wrong.

use arm_pl011_uart::{
    DataBits, Interrupts, LineConfig, PL011Registers, Parity, StopBits, Uart, UniqueMmioPointer,
};
use core::fmt::{self, Write};
use core::ptr::NonNull;

/// UART 1 of QEMU virt, which is secure when the machine has `secure=on`.
const BASE: NonNull<PL011Registers> = NonNull::new(0x0904_0000 as *mut PL011Registers).unwrap();
const CLOCK: u32 = 24_000_000;
const BAUD_RATE: u32 = 115_200;

/// Made anew for each use, so that a panic can print whatever this or another core was doing.
fn uart() -> Uart<'static> {
    // SAFETY: the device is there on this platform, and no Rust object lies in its range. The crate also asks
    // for the only pointer to it, which we cannot promise: another core may print at the same time.
    // It does nothing with the pointer but single loads and stores of device registers, in assembly,
    // so this mixes characters and harms no memory.
    Uart::new(unsafe { UniqueMmioPointer::new(BASE) })
}

/// 8 bits, no parity, no interrupts. Called once, by the first core. The crate also switches the
/// receiver on. We never read from it.
pub fn init() {
    let mut uart = uart();
    // The crate does not wait for the last characters of TF-A, nor does it mask interrupts.
    while uart.is_busy() {}
    uart.set_interrupt_masks(Interrupts::empty());
    let line = LineConfig {
        data_bits: DataBits::Bits8,
        parity: Parity::None,
        stop_bits: StopBits::One,
    };
    uart.enable(line, BAUD_RATE, CLOCK)
        .expect("the clock allows this baud rate");
}

struct Console(Uart<'static>);

impl Console {
    fn put(&mut self, byte: u8) {
        while self.0.is_tx_fifo_full() {}
        self.0.write_word(byte);
    }
}

/// The crate writes text as well, but does not put a carriage return before a line feed.
impl Write for Console {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for byte in s.bytes() {
            if byte == b'\n' {
                self.put(b'\r');
            }
            self.put(byte);
        }
        Ok(())
    }
}

pub fn print_line(args: fmt::Arguments) {
    let mut console = Console(uart());
    // `Console` itself never fails, and a failing `Display` leaves only a line cut short.
    let _ = console.write_fmt(args);
    let _ = console.write_str("\n");
}

macro_rules! println {
    ($($arg:tt)*) => { $crate::console::print_line(format_args!($($arg)*)) };
}
pub(crate) use println;
