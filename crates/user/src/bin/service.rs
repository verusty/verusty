//! The service of the test TA, in an address space of its own. It inverts its input. The first word asks for something
//! else, for tests.
#![no_std]
#![no_main]

use verusty_user::kernel;

const INVERT: u64 = 0;
/// Crash. The TA dies with its service.
const CRASH: u64 = 1;
/// Read a byte at the address in the second word, and return it. In the space of the TA something may be there.
const READ: u64 = 2;
/// Call a service. The result is the first word of the answer.
const CALL: u64 = 3;

fn serve(words: [u64; 4], input: &[u8], output: &mut [u8]) -> ([u64; 4], usize) {
    match words[0] {
        INVERT => {
            let n = input.len().min(output.len());
            // SAFETY: any bytes are good words, and the other way round. Both buffers begin with a page, so the parts in the
            // middle are as long.
            let (from, to) = unsafe {
                (
                    input[..n].align_to::<u64>(),
                    output[..n].align_to_mut::<u64>(),
                )
            };
            for (b, a) in to.1.iter_mut().zip(from.1) {
                *b = !a;
            }
            for (b, a) in to.2.iter_mut().zip(from.2) {
                *b = !a;
            }
            (words.map(|w| !w), input.len())
        }
        // SAFETY: ends this program, and nothing else.
        CRASH => unsafe { core::arch::asm!("udf #1", options(noreturn)) },
        // SAFETY: if there is nothing for us, it ends this program, which is what the test wants.
        READ => (
            [
                unsafe { (words[1] as *const u8).read_volatile() } as u64,
                0,
                0,
                0,
            ],
            0,
        ),
        CALL => {
            let code = match kernel::call_service([0; 4], &[], &mut []) {
                Ok(_) => 0,
                Err(error) => error.0,
            };
            ([code as u64, 0, 0, 0], 0)
        }
        _ => ([0; 4], 0),
    }
}

verusty_user::service!(serve);
