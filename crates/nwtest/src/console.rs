//! Output on the first PL011, which TF-A has already set up.
use arm_pl011_uart::{PL011Registers, Uart, UniqueMmioPointer};
use core::ptr::NonNull;

const BASE: NonNull<PL011Registers> = NonNull::new(0x0900_0000 as *mut PL011Registers).unwrap();

pub fn uart() -> Uart<'static> {
    // SAFETY: the UART of the normal world, and no Rust object lies in its range. There is one core,
    // and each `Uart` is gone after one `print!`, unless a panic or an exception ends the program there.
    Uart::new(unsafe { UniqueMmioPointer::new(BASE) })
}

macro_rules! print {
    ($($arg:tt)*) => {{
        let _ = core::fmt::Write::write_fmt(&mut $crate::console::uart(), format_args!($($arg)*));
    }};
}
macro_rules! println {
    ($($arg:tt)*) => {{
        $crate::console::print!($($arg)*);
        $crate::console::print!("\r\n");
    }};
}
pub(crate) use {print, println};
