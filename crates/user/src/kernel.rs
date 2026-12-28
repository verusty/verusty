//! The system calls.

use core::arch::asm;
use core::fmt::{self, Write};

use crate::{Error, Result};

const FINISH: u64 = 0;
const PANIC: u64 = 1;
const LOG: u64 = 2;
const CALL_SERVICE: u64 = 3;

/// The longest text that `log` takes.
pub const LOG_MAX: usize = 256;
/// The most that goes to the service, or comes back, in one call.
pub const SERVICE_MAX: usize = 4096;

/// Any system call that returns, with x0 to x7. Returns x0 to x5.
///
/// # Safety
///
/// The kernel may write where the arguments say.
pub unsafe fn call(number: u64, mut x: [u64; 8]) -> [u64; 6] {
    // SAFETY: the kernel changes nothing but x0 to x5, and the memory for which our caller answers.
    unsafe {
        asm!(
            "svc #0",
            inout("x0") x[0],
            inout("x1") x[1],
            inout("x2") x[2],
            inout("x3") x[3],
            inout("x4") x[4],
            inout("x5") x[5],
            in("x6") x[6],
            in("x7") x[7],
            in("x8") number,
            options(nostack),
        )
    };
    [x[0], x[1], x[2], x[3], x[4], x[5]]
}

fn result(x0: u64) -> Result {
    match x0 as u32 {
        0 => Ok(()),
        code => Err(Error(code)),
    }
}

/// The TA's last word. `words` are two for each parameter.
pub fn finish(result: u32, session: u64, words: &[[u64; 2]; 4]) -> ! {
    let [[a, b], [c, d], [e, f], [g, h]] = *words;
    // SAFETY: the kernel ends this entry. It does not come back.
    unsafe {
        asm!(
            "svc #0",
            in("x0") result as u64,
            in("x8") FINISH,
            in("x9") session,
            in("x10") a,
            in("x11") b,
            in("x12") c,
            in("x13") d,
            in("x14") e,
            in("x15") f,
            in("x16") g,
            in("x17") h,
            options(noreturn, nostack),
        )
    }
}

/// The service's answer.
pub fn finish_service(words: [u64; 4], len: usize) -> ! {
    // SAFETY: as in `finish`.
    unsafe {
        asm!(
            "svc #0",
            in("x0") words[0],
            in("x1") words[1],
            in("x2") words[2],
            in("x3") words[3],
            in("x4") len,
            in("x8") FINISH,
            options(noreturn, nostack),
        )
    }
}

/// Ends the TA, or the service and with it the TA. Linux hears `TARGET_DEAD` and nothing of `code`.
pub fn panic(code: u64) -> ! {
    // SAFETY: as in `finish`.
    unsafe { asm!("svc #0", in("x0") code, in("x8") PANIC, options(noreturn, nostack)) }
}

/// Text for the secure console.
pub fn log(text: &[u8]) -> Result {
    let x = [text.as_ptr() as u64, text.len() as u64, 0, 0, 0, 0, 0, 0];
    // SAFETY: the kernel only reads the text.
    result(unsafe { call(LOG, x) }[0])
}

/// Gives four words and `input` to the service, and returns its words and the length of its output. That can be more
/// than there is room for in `output`. Then the rest is lost.
pub fn call_service(words: [u64; 4], input: &[u8], output: &mut [u8]) -> Result<([u64; 4], usize)> {
    let [a, b, c, d] = words;
    let (from, to) = (input.as_ptr() as u64, output.as_mut_ptr() as u64);
    let x = [
        a,
        b,
        c,
        d,
        from,
        input.len() as u64,
        to,
        output.len() as u64,
    ];
    // SAFETY: the kernel reads `input`, and writes no more than `output.len()` bytes to `output`.
    let y = unsafe { call(CALL_SERVICE, x) };
    result(y[0])?;
    Ok(([y[1], y[2], y[3], y[4]], y[5] as usize))
}

/// The physical counter. The kernel allows it.
pub fn ticks() -> u64 {
    let ticks;
    // SAFETY: reads a register. The barrier keeps what is measured in its place.
    unsafe { asm!("isb", "mrs {}, cntpct_el0", out(reg) ticks, options(nostack, preserves_flags)) };
    ticks
}

struct Line {
    text: [u8; LOG_MAX],
    len: usize,
}

impl Write for Line {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let n = s.len().min(LOG_MAX - self.len);
        self.text[self.len..][..n].copy_from_slice(&s.as_bytes()[..n]);
        self.len += n;
        Ok(())
    }
}

pub fn log_line(args: fmt::Arguments) {
    let mut line = Line {
        text: [0; LOG_MAX],
        len: 0,
    };
    // A failing `Display` leaves only a line cut short, and a line that the kernel refuses is lost.
    let _ = line.write_fmt(args);
    let _ = log(&line.text[..line.len]);
}
