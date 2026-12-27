//! The secure console: a PL011 that TF-A leaves to us.
//!
//! There is no lock. With the MMU off, all data accesses are to device memory, where exclusive and
//! atomic instructions are not guaranteed to work. Two cores that print at once mix their characters, and nothing
//! else goes wrong.

use core::fmt::{self, Write};

/// UART 1 of QEMU virt, which is secure when the machine has `secure=on`.
const BASE: usize = 0x0904_0000;

const DR: usize = 0x00;
const FR: usize = 0x18;
const IBRD: usize = 0x24;
const FBRD: usize = 0x28;
const LCR_H: usize = 0x2c;
const CR: usize = 0x30;
const IMSC: usize = 0x38;

const FR_BUSY: u32 = 1 << 3;
const FR_TX_FULL: u32 = 1 << 5;
const LCR_H_FIFO: u32 = 1 << 4;
const LCR_H_8_BITS: u32 = 3 << 5;
const CR_ENABLE: u32 = 1 << 0;
const CR_TX: u32 = 1 << 8;

fn read(offset: usize) -> u32 {
    // SAFETY: the callers pass offsets of registers of the PL011 only. The device is there on this
    // platform, no Rust object lies in its range, and the access is aligned.
    unsafe { ((BASE + offset) as *const u32).read_volatile() }
}

fn write(offset: usize, value: u32) {
    // SAFETY: as in `read`. The UART does no DMA, so a write to it changes no memory.
    unsafe { ((BASE + offset) as *mut u32).write_volatile(value) }
}

/// 115200 baud, 8 bits, no parity, transmit only, no interrupts. Called once, by the first core.
pub fn init() {
    while read(FR) & FR_BUSY != 0 {}
    write(CR, 0);
    write(IMSC, 0);
    // The clock is 24 MHz: 24000000 / (16 * 115200) = 13 + 1/64.
    write(IBRD, 13);
    write(FBRD, 1);
    // The baud rate takes effect with the write to LCR_H.
    write(LCR_H, LCR_H_FIFO | LCR_H_8_BITS);
    write(CR, CR_ENABLE | CR_TX);
}

fn put(byte: u8) {
    while read(FR) & FR_TX_FULL != 0 {}
    write(DR, byte.into());
}

struct Console;

impl Write for Console {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for byte in s.bytes() {
            if byte == b'\n' {
                put(b'\r');
            }
            put(byte);
        }
        Ok(())
    }
}

pub fn print_line(args: fmt::Arguments) {
    // `Console` itself never fails, and a failing `Display` leaves only a line cut short.
    let _ = Console.write_fmt(args);
    let _ = Console.write_str("\n");
}

macro_rules! println {
    ($($arg:tt)*) => { $crate::console::print_line(format_args!($($arg)*)) };
}
pub(crate) use println;
