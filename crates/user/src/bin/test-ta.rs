//! The built-in TA of stage 2: it does what the tests ask for, good and bad.
//!
//! | Command | Parameters | What it does |
//! |---|---|---|
//! | 0 `ADD` | value inout | a and b become a + b and a - b |
//! | 1 `INVERT` | memory input, memory output | Copies with all bits inverted. Any size, also 0 |
//! | 2 `INVERT_IN_PLACE` | memory inout | The same in one buffer |
//! | 3 `DESCRIBE` | any four | Each value output becomes: a the types, b a number whose bit i is set if parameter i has a pointer other than 0 |
//! | 4 `SPIN` | value input a, value output | A million times a steps of `spin`. a is the checksum, b is 1 if all registers were right at each step |
//! | 5 `SESSION` | value output | a is the word of the session, b the number of calls in it, with this one |
//! | 6 `ECHO` | memory input, memory output, up to 4096 bytes | Through the service, which inverts |
//! | 7 `HOSTILE` | value input a and b, memory input, value output | Attempt number a, see `hostile`. b is what the system call returned. Attempt 38 tries the system instruction number b |
//! | 8 `MEASURE` | value input, value output | a = 0: b times an empty `log`; 1, 2, 3: b calls of the service with 0, 64, 4096 bytes. a is the ticks |
//!
//! Other commands and types give `BAD_PARAMETERS`. An output that is too small gives `SHORT_BUFFER` and the size needed. An open takes
//! nothing, or one value input, and refuses with `ACCESS_DENIED` if its a is 1.
#![no_std]
#![no_main]

use core::arch::{asm, global_asm};

use verusty_user::kernel::{self, SERVICE_MAX};
use verusty_user::Kind::{MemoryIn, MemoryInOut, MemoryOut, None, ValueIn, ValueInOut, ValueOut};
use verusty_user::{log, Error, Params, Result, Shared, Ta};

/// As many as the kernel has.
const SESSIONS: usize = 16;

const FIRST: u64 = 0x5eed_0f7e_57ab_1e00;

/// Zero in a new TA. We leave something there, which the next one must not find.
static mut CLEAR: [u64; 1024] = [0; 1024];

/// A page of data in which no word is zero, so that one which the kernel does not copy shows, also the last one. We write to
/// it, since what is only read stays in the image, and no copy is made.
#[repr(align(4096))]
struct Whole([u64; 512]);
static mut WHOLE: Whole = Whole([FIRST; 512]);

struct Test {
    /// `FIRST` until the first session. So this memory has a content from the start, not only zeros.
    first: u64,
    /// The word of each open session, and how many calls it had. Word 0 is none.
    sessions: [(u64, u64); SESSIONS],
    last: u64,
    input: [u8; SERVICE_MAX],
    output: [u8; SERVICE_MAX],
}

impl Test {
    const NEW: Self = Test {
        first: FIRST,
        sessions: [(0, 0); SESSIONS],
        last: 0,
        input: [0; SERVICE_MAX],
        output: [0; SERVICE_MAX],
    };

    /// What we know of a session.
    fn session(&mut self, word: u64) -> Result<&mut (u64, u64)> {
        let known = self.sessions.iter_mut().find(|s| s.0 == word);
        known.ok_or(Error::BAD_PARAMETERS)
    }
}

impl Ta for Test {
    fn create(&mut self) -> Result {
        // All of our memory is as the program has it, also after a crash.
        assert!(self.first == FIRST && self.last == 0 && self.sessions[0].0 == 0);
        self.first = 0;
        // SAFETY: nobody else uses it.
        let whole = unsafe { &mut (*core::hint::black_box(&raw mut WHOLE)).0 };
        assert!(whole.iter().all(|word| *word == FIRST));
        core::hint::black_box(whole).fill(0);
        // SAFETY: nobody else uses it.
        let clear = unsafe { (&raw mut CLEAR).as_mut_unchecked() };
        assert!(
            clear.iter().all(|word| *word == 0),
            "somebody else's memory"
        );
        clear.fill(FIRST);
        core::hint::black_box(clear);
        log!("created");
        Ok(())
    }

    fn open(&mut self, params: &mut Params) -> Result<u64> {
        if params.types() != 0 {
            params.expect([ValueIn, None, None, None])?;
            if params.value(0).0 == 1 {
                return Err(Error::ACCESS_DENIED);
            }
        }
        *self.session(0).map_err(|_| Error::OUT_OF_MEMORY)? = (self.last + 1, 0);
        self.last += 1;
        Ok(self.last)
    }

    fn invoke(&mut self, session: u64, command: u32, params: &mut Params) -> Result {
        let known = self.session(session)?;
        known.1 += 1;
        let calls = known.1;
        match command {
            0 => {
                params.expect([ValueInOut, None, None, None])?;
                // The client's values have 32 bits.
                let (a, b) = (params.value(0).0 as u32, params.value(0).1 as u32);
                params.set_value(0, a.wrapping_add(b).into(), a.wrapping_sub(b).into());
                Ok(())
            }
            1 => {
                params.expect([MemoryIn, MemoryOut, None, None])?;
                let from = params.memory(0);
                invert(from, params.output(1, from.len())?)
            }
            2 => {
                params.expect([MemoryInOut, None, None, None])?;
                invert(params.memory(0), params.memory(0))
            }
            3 => {
                let mask = (0..4).fold(0, |mask, i| {
                    mask | u64::from(params.memory(i).address() != 0) << i
                });
                for i in 0..4 {
                    params.set_value(i, params.types().into(), mask);
                }
                Ok(())
            }
            4 => {
                params.expect([ValueIn, ValueOut, None, None])?;
                let a = params.value(0).0;
                // SAFETY: it keeps what a function must keep.
                let Spun { sum, good } = unsafe { spin(a * 1_000_000, a) };
                params.set_value(1, sum & 0xffff_ffff, good);
                Ok(())
            }
            5 => {
                params.expect([ValueOut, None, None, None])?;
                params.set_value(0, session, calls);
                Ok(())
            }
            6 => self.echo(params),
            7 => self.hostile(params),
            8 => self.measure(params),
            _ => Err(Error::BAD_PARAMETERS),
        }
    }

    fn close(&mut self, session: u64) {
        let known = self.session(session).expect("a session that is open");
        *known = (0, 0);
    }

    fn destroy(&mut self) {
        assert!(self.sessions.iter().all(|s| s.0 == 0));
        log!("destroyed after {} sessions", self.last);
    }
}

fn invert(from: Shared, to: Shared) -> Result {
    let mut part = [0; 512];
    let mut done = 0;
    while done < from.len() {
        let n = part.len().min(from.len() - done);
        from.read(done, &mut part[..n])?;
        for byte in &mut part[..n] {
            *byte = !*byte;
        }
        to.write(done, &part[..n])?;
        done += n;
    }
    Ok(())
}

impl Test {
    fn echo(&mut self, params: &mut Params) -> Result {
        params.expect([MemoryIn, MemoryOut, None, None])?;
        let from = params.memory(0);
        let n = from.len();
        let input = self.input.get_mut(..n).ok_or(Error::BAD_PARAMETERS)?;
        let to = params.output(1, n)?;
        from.read(0, input)?;
        let words = [0, 1, 2, 3];
        let (answer, len) = kernel::call_service(words, input, &mut self.output[..n])?;
        assert!(answer == words.map(|w| !w) && len == n);
        to.write(0, &self.output[..n])
    }

    fn measure(&mut self, params: &mut Params) -> Result {
        params.expect([ValueIn, ValueOut, None, None])?;
        let (kind, rounds) = params.value(0);
        let start = kernel::ticks();
        if kind == 0 {
            for _ in 0..rounds {
                kernel::log(&[])?;
            }
        } else {
            let sizes = [0, 64, SERVICE_MAX];
            let n = *sizes.get(kind as usize - 1).ok_or(Error::BAD_PARAMETERS)?;
            for _ in 0..rounds {
                kernel::call_service([0; 4], &self.input[..n], &mut self.output[..n])?;
            }
        }
        params.set_value(1, kernel::ticks() - start, rounds);
        Ok(())
    }

    /// Attempts 0 to 9 are system calls that the kernel has to refuse. 10 is a text that it has to print as a text and not
    /// as a line of its own. The others end the TA.
    fn hostile(&mut self, params: &mut Params) -> Result {
        params.expect([ValueIn, MemoryIn, ValueOut, None])?;
        let (attempt, which) = params.value(0);
        let shared = params.memory(1).address();
        let own = (&raw mut self.output) as u64;
        let code = code_start as *const () as u64;
        let log_call = |from: u64, len: u64| (2, [from, len, 0, 0, 0, 0, 0, 0]);
        let service_call = |to: u64, len: u64| (3, [0, 0, 0, 0, own, 0, to, len]);
        let (number, x) = match attempt {
            0 => log_call(KERNEL, 16),
            1 => log_call(0, 16),
            2 => log_call(u64::MAX - 7, 16),
            3 => log_call(SPACE, 16),
            4 => log_call(shared, 16),
            5 => log_call(own, 257),
            6 => (99, [0; 8]),
            7 => service_call(code, 16),
            8 => service_call(shared, 16),
            // The service calls a service.
            9 => {
                let (words, _) = kernel::call_service([3, 0, 0, 0], &[], &mut [])?;
                params.set_value(2, 0, words[0]);
                return Ok(());
            }
            10 => {
                let text = &mut self.output[..kernel::LOG_MAX];
                text.fill(0x9b); // on a terminal the start of a command
                text[..FALSE_PANIC.len()].copy_from_slice(FALSE_PANIC);
                log_call(own, text.len() as u64)
            }
            _ => {
                // SAFETY: the attempt has to end this program.
                unsafe { crash(attempt, which, shared, own) };
                // Back from a crash: the client sees a success.
                return Ok(());
            }
        };
        // SAFETY: if the kernel writes there, it is a mistake that this has to show.
        let y = unsafe { kernel::call(number, x) };
        params.set_value(2, 0, y[0]);
        Ok(())
    }
}

const FALSE_PANIC: &[u8] = b"\r\nverusty: panic\r\n";

/// Inside the image of the kernel.
const KERNEL: u64 = 0x0e10_0000;
/// The first page of our space, which is left out.
const SPACE: u64 = 0x4000_0000;

extern "C" {
    #[link_name = "_start"]
    fn code_start();
    static __stack_end: u8;
}

/// # Safety
///
/// It must not come back, but if the kernel has a mistake, it does, and has changed some of our memory.
unsafe fn crash(attempt: u64, which: u64, shared: u64, own: u64) {
    let read = |at: u64| {
        // SAFETY: meant to end this program.
        core::hint::black_box(unsafe { (at as *const u8).read_volatile() });
    };
    // SAFETY: as above.
    let write = |at: u64| unsafe { (at as *mut u8).write_volatile(0) };
    let service = |words| {
        let _ = kernel::call_service(words, &[], &mut []);
    };
    // SAFETY: as above, for all of them.
    unsafe {
        match attempt {
            16 => read(KERNEL),
            17 => read(0),
            18 => read(&raw const __stack_end as u64),
            19 => write(code_start as *const () as u64),
            20 => write(shared),
            21 => {
                (own as *mut u32).write_volatile(0xd65f_03c0); // ret
                asm!("blr {}", in(reg) own, clobber_abi("C"));
            }
            22 => asm!("msr ttbr0_el1, xzr"),
            23 => asm!("smc #0", clobber_abi("C")),
            24 => asm!("hvc #0", clobber_abi("C")),
            25 => asm!(".arch_extension sve", "ptrue p0.b", ".arch_extension nosve"),
            26 => asm!("udf #0"),
            27 => asm!("brk #0"),
            28 => asm!("ldr {0}, [{0}]", inout(reg) own + 1 => _),
            29 => asm!("wfi"),
            30 => kernel::panic(30),
            31 => {
                core::hint::black_box(recurse(1));
            }
            32 => service([1, 0, 0, 0]),
            // Our parameter is not in the space of the service, at whose end the same tables would be wrong.
            33 => service([2, shared, 0, 0]),
            // The kernel's side of the upper half: the window to memory of Linux, and what is left of the lower half.
            34 => read(0xffff_ffff_ffff_f000),
            35 => read(0x8000_0000),
            // A register of the kernel's own timer, and the address of a system register that EL1 owns.
            36 => asm!("mrs {}, cntvct_el0", out(reg) _),
            37 => asm!("dc zva, {}", in(reg) own & !63),
            // Some of these are allowed, and then the TA goes on.
            38 => {
                assert!(which < 1 << 14);
                asm!(
                    "adr x2, 1f",
                    "br {at}",
                    "1:",
                    // What an allowed one may have changed.
                    "msr s3_3_c4_c4_0, xzr", // fpcr
                    "msr s3_3_c4_c4_1, xzr", // fpsr
                    "msr tpidr_el0, xzr",
                    ".inst 0xd503405f", // msr dit, #0
                    ".inst 0xd503403f", // msr ssbs, #0
                    at = in(reg) sweep as *const () as u64 + 8 * which,
                    inout("x1") own & !63 => _,
                    clobber_abi("C"),
                );
            }
            _ => {}
        }
    }
}

#[inline(never)]
#[allow(unconditional_recursion)]
fn recurse(n: u64) -> u64 {
    let frame = core::hint::black_box([n; 32]);
    recurse(n + 1) + frame[n as usize % 32]
}

#[repr(C)]
struct Spun {
    sum: u64,
    /// 1 if every register had the right value after each step.
    good: u64,
}

extern "C" {
    /// `steps` steps of x = x * 6364136223846793005 + 1442695040888963407 in a general register, and in each of the four
    /// parts of a vector register y = y * 0x915f77f5 + 0x3c6ef35f. x and the parts begin with `first`. The sum is x, its
    /// upper half, and the first and the third part, all xor. Meanwhile all other registers hold numbers that must not change.
    fn spin(steps: u64, first: u64) -> Spun;
}

extern "C" {
    /// Two instructions for each number below 2^14: one that is made from the number, and the way back.
    fn sweep();
}

// All instructions MSR, MRS, SYS and SYSL, and the hints and barriers among them, with op1 = 3: what the architecture has
// for EL0. From the top the bits of the number are L, op0 (2), CRn (4), CRm (4) and op2 (3). x1 is the register, which has
// an address that we may write, but none for op0 = 0. scripts/pack.py refuses the registers of the activity monitors.
global_asm!(
    r#"
.section .text.sweep, "ax"
.balign 8
.global sweep
sweep:
.set number, 0
.rept 1 << 14
.set op0, (number >> 11) & 3
.if op0 == 3 && ((number >> 7) & 15) == 13 && ((number >> 3) & 15) >= 2
    udf     #0
.elseif op0 == 0
    .inst   0xd503001f | (number >> 11) << 19 | (number & 0x7ff) << 5
.else
    .inst   0xd5030001 | (number >> 11) << 19 | (number & 0x7ff) << 5
.endif
    ret     x2
.set number, number + 1
.endr
"#
);

// x0 steps left, x1 x, x2 the sum of the general registers, x3 and x4 for anything, x5 all differences so far,
// x6 and x7 the sums of the vector registers, x8 to x30 numbers. v0 y, v1 and v2 its constants, v3 for anything, v4 to
// v31 numbers.
global_asm!(
    r#"
.arch_extension fp
.arch_extension simd

.macro sum_general to
    add     \to, x8, x9
    .irp n,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
    add     \to, \to, x\n
    .endr
.endm

.macro sum_vectors low, high
    add     v3.2d, v4.2d, v5.2d
    .irp v,v6.2d,v7.2d,v8.2d,v9.2d,v10.2d,v11.2d,v12.2d,v13.2d,v14.2d,v15.2d,v16.2d,v17.2d,v18.2d,v19.2d,v20.2d,v21.2d,v22.2d,v23.2d,v24.2d,v25.2d,v26.2d,v27.2d,v28.2d,v29.2d,v30.2d,v31.2d
    add     v3.2d, v3.2d, \v
    .endr
    mov     \low, v3.d[0]
    mov     \high, v3.d[1]
.endm

// `do` is a macro. It gets each register, with its number in x3. All numbers are different.
.macro each_general do
    ldr     x3, =0x0123456789abcdef
    ldr     x4, =0x9e3779b97f4a7c15
    .irp n,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
    add     x3, x3, x4
    \do     x\n
    .endr
.endm
.macro set_x reg
    mov     \reg, x3
.endm
.macro check_x reg
    eor     \reg, \reg, x3
    orr     x5, x5, \reg
.endm

// The same. The upper half of a vector register holds the number with all bits inverted.
.macro each_vector do
    ldr     x3, =0xfedcba9876543210
    ldr     x4, =0xd1b54a32d192ed03
    .irp n,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    add     x3, x3, x4
    \do     v\n
    .endr
.endm
.macro set_v reg
    mov     \reg\().d[0], x3
    mvn     x6, x3
    mov     \reg\().d[1], x6
.endm
.macro check_v reg
    mov     x6, \reg\().d[0]
    eor     x6, x6, x3
    orr     x5, x5, x6
    mov     x6, \reg\().d[1]
    mvn     x6, x6
    eor     x6, x6, x3
    orr     x5, x5, x6
.endm

// Differences between a special register and its number.
.macro check_special reg, value
    mrs     x4, \reg
    ldr     x3, =\value
    eor     x4, x4, x3
    orr     x5, x5, x4
.endm

.equ FLAGS, 0xa0000000          // N and C
.equ ROUNDING, 0x00400000       // FPCR: towards plus infinity
.equ SATURATED, 0x08000000      // FPSR: QC

.section .text.spin, "ax"
.global spin
spin:
    stp     x29, x30, [sp, #-96]!
    stp     x19, x20, [sp, #16]
    stp     x21, x22, [sp, #32]
    stp     x23, x24, [sp, #48]
    stp     x25, x26, [sp, #64]
    stp     x27, x28, [sp, #80]
    mov     x5, xzr
    mov     x3, #ROUNDING
    msr     fpcr, x3
    mov     x3, #SATURATED
    msr     fpsr, x3
    mov     x3, sp
    msr     tpidr_el0, x3
    .inst   0xd503415f                  // msr dit, #1
    .inst   0xd503413f                  // msr ssbs, #1
    dup     v0.4s, w1
    ldr     w3, =0x915f77f5
    dup     v1.4s, w3
    ldr     w3, =0x3c6ef35f
    dup     v2.4s, w3
    each_general set_x
    each_vector set_v
    sum_general x2
    sum_vectors x6, x7
    cbz     x0, 2f

1:  mov     x3, #FLAGS
    msr     nzcv, x3
    // The step. From here on nothing changes the flags until they are checked.
    ldr     x3, =6364136223846793005
    ldr     x4, =1442695040888963407
    madd    x1, x1, x3, x4
    mul     v0.4s, v0.4s, v1.4s
    add     v0.4s, v0.4s, v2.4s
    sum_general x3
    eor     x3, x3, x2
    orr     x5, x5, x3
    sum_vectors x3, x4
    eor     x3, x3, x6
    orr     x5, x5, x3
    eor     x4, x4, x7
    orr     x5, x5, x4
    check_special fpcr, ROUNDING
    check_special fpsr, SATURATED
    check_special s3_3_c4_c2_5, 0x01000000    // DIT
    check_special s3_3_c4_c2_6, 0x00001000    // SSBS
    mrs     x4, tpidr_el0
    mov     x3, sp
    eor     x4, x4, x3
    orr     x5, x5, x4
    check_special nzcv, FLAGS
    sub     x0, x0, #1
    cbnz    x0, 1b

2:  // A sum does not notice two registers that changed places. So now each by itself.
    each_general check_x
    each_vector check_v
    .inst   0xd503405f                  // msr dit, #0
    .inst   0xd503403f                  // msr ssbs, #0
    msr     tpidr_el0, xzr
    msr     fpsr, xzr
    msr     fpcr, xzr
    eor     x0, x1, x1, lsr #32
    mov     w3, v0.s[0]
    eor     x0, x0, x3
    mov     w3, v0.s[2]
    eor     x0, x0, x3
    cmp     x5, #0
    cset    x1, eq
    ldp     x19, x20, [sp, #16]
    ldp     x21, x22, [sp, #32]
    ldp     x23, x24, [sp, #48]
    ldp     x25, x26, [sp, #64]
    ldp     x27, x28, [sp, #80]
    ldp     x29, x30, [sp], #96
    ret
    .ltorg
"#
);

verusty_user::ta!(Test, Test::NEW);
