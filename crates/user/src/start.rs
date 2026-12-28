//! From the kernel to the functions of a program, and back. Used by the macros.

use core::panic::PanicInfo;

use crate::{kernel, Params, Result, Ta};

/// x0 to x11 as the kernel sets them.
#[repr(C)]
pub struct Entry([u64; 12]);

/// The kernel sets the program counter to `_start`, sp to the end of the stack, and all other registers to 0.
#[doc(hidden)]
#[macro_export]
macro_rules! start {
    ($main:ident) => {
        core::arch::global_asm!(
            ".section .text.start, \"ax\"",
            ".global _start",
            "_start:",
            "    sub     sp, sp, #96",
            "    stp     x0, x1, [sp]",
            "    stp     x2, x3, [sp, #16]",
            "    stp     x4, x5, [sp, #32]",
            "    stp     x6, x7, [sp, #48]",
            "    stp     x8, x9, [sp, #64]",
            "    stp     x10, x11, [sp, #80]",
            "    mov     x0, sp",
            "    bl      {main}",
            "    udf     #0",
            main = sym $main,
        );
    };
}

const CREATE: u64 = 0;
const OPEN: u64 = 1;
const INVOKE: u64 = 2;
const CLOSE: u64 = 3;
const DESTROY: u64 = 4;
const SERVE: u64 = 5;

pub fn run_ta(ta: &mut impl Ta, entry: &Entry) -> ! {
    let [why, session, command, types, a, b, c, d, e, f, g, h] = entry.0;
    let mut params = Params::new(types as u32, [[a, b], [c, d], [e, f], [g, h]]);
    let mut word = session;
    let result: Result = match why {
        CREATE => ta.create(),
        OPEN => ta.open(&mut params).map(|new| word = new),
        INVOKE => ta.invoke(session, command as u32, &mut params),
        CLOSE => {
            ta.close(session);
            Ok(())
        }
        DESTROY => {
            ta.destroy();
            Ok(())
        }
        _ => panic!("entered with {why}"),
    };
    kernel::finish(
        result.map_or_else(|error| error.0, |()| 0),
        word,
        params.words(),
    )
}

/// The first two zeroed pages of a service. The kernel puts the input into the first, and takes the output from the second.
#[repr(C, align(4096))]
pub struct Pages {
    input: [u8; kernel::SERVICE_MAX],
    output: [u8; kernel::SERVICE_MAX],
}

impl Pages {
    pub const EMPTY: Self = Pages {
        input: [0; kernel::SERVICE_MAX],
        output: [0; kernel::SERVICE_MAX],
    };
}

/// Words and input of a TA, room for output. Returns words, and the length of what it wrote.
pub type Serve = fn([u64; 4], &[u8], &mut [u8]) -> ([u64; 4], usize);

pub fn run_service(serve: Serve, pages: &mut Pages, entry: &Entry) -> ! {
    let [why, a, b, c, d, input, len, output, room, ..] = entry.0;
    assert!(why == SERVE, "entered with {why}");
    // The kernel counts pages, and the linker has placed ours.
    assert!(input == pages.input.as_ptr() as u64 && output == pages.output.as_ptr() as u64);
    // The kernel wrote there, which the compiler does not know.
    let input = core::hint::black_box(&pages.input);
    let output = &mut pages.output[..room as usize];
    let (words, len) = serve([a, b, c, d], &input[..len as usize], output);
    core::hint::black_box(output);
    kernel::finish_service(words, len)
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    crate::log!("panic: {info}");
    kernel::panic(0)
}
