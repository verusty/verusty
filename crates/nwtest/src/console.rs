//! Output on the first PL011, which TF-A has already set up.
use core::fmt::{self, Write};
use core::ptr::{read_volatile, write_volatile};

const UART: usize = 0x0900_0000;
const UART_FR: usize = UART + 0x18;
const FR_TX_FULL: u32 = 1 << 5;

pub struct Console;

impl Write for Console {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for b in s.bytes() {
            // SAFETY: the registers of the normal-world UART; only this core uses them.
            unsafe {
                while read_volatile(UART_FR as *const u32) & FR_TX_FULL != 0 {}
                write_volatile(UART as *mut u32, b as u32);
            }
        }
        Ok(())
    }
}

macro_rules! print {
    ($($arg:tt)*) => {{
        let _ = core::fmt::Write::write_fmt(&mut $crate::console::Console, format_args!($($arg)*));
    }};
}
macro_rules! println {
    ($($arg:tt)*) => {{
        $crate::console::print!($($arg)*);
        $crate::console::print!("\r\n");
    }};
}
pub(crate) use {print, println};
