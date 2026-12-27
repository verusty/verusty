# Testing BL32 without Linux

`crates/nwtest` is a small normal-world program. TF-A starts it in place of U-Boot, at EL1. It sends SMCs that a well-behaved
driver never would, prints one result for each test on the first serial port, and powers the machine off. A run takes about a second.
Start-up code and exception vectors come from `aarch64-rt`, the console from `arm-pl011-uart`, the power-off from `smccc`. The SMC under test is our own code,
because no crate sets and checks all registers around it.

    . scripts/env.sh
    scripts/test-nw.py                                   # the original OP-TEE, to check the program itself
    scripts/test-nw.py --expect stage0 --bl32-dir DIR    # Verusty at stage 0: every call answers "unknown"
    scripts/test-nw.py --self-test                       # the runner refuses broken output; needs no QEMU

`DIR` holds `bl32.bin` and `bl32_extra1.bin`, which `scripts/mkimage.py ELF DIR` makes. `--profile release` tests the optimised build, `--keep` keeps images and logs.
`--expect` selects a build-time feature, `expect-stage0`. The program prints what it was built for, and the runner compares.

**The exit code is 0 only if** all of this holds:

- The program started, and listed exactly the tests that the runner knows.
- Every test has a result, none failed, and at least one passed. Ignored tests are named in the last line; at present there are none.
- The totals agree, and at least 4096 SMCs were sent.
- QEMU powered off by itself within the time limit.
- With `--expect stage0`: the secure console holds Verusty's version, "ready" and "system off", and nothing else but the panic with which TF-A waits for the
  power to go. An unexpected interrupt, for example, changes no answer and shows only there.

**To add a test,** write a function in `src/tests.rs` and put its name into the list at the top, and into `TESTS` in the runner. Say what each kind of BL32 has to answer.
When Verusty has more to say on the secure console, `STAGE0_REPORT` in the runner must follow.

**Registers.** Every SMC starts with a pattern in all general registers that do not carry its arguments. A call fails the test if it changes one of these:

- x4 to x30, SP, SP_EL0, v0 to v31, FPCR, FPSR. We assume version 1.1 or later of the calling convention, which TF-A reports, and results in x0 to x3 only.
- the timers' compare and control registers and the pointer authentication keys, which nobody restores if BL32 changes them
- some system registers of EL1 that TF-A keeps apart, such as SCTLR, VBAR and TTBR0; `src/arch.rs` has the list

**Leaks.** TF-A hands x0 to x3 to the caller as BL32 left them, all 64 bits. At stage 0 every call that reaches BL32 must return exactly `0xffffffff` in x0 and zero in x1 to x3.
For OP-TEE the runner does not judge x1 to x3 beyond the defined results, nor the upper half of x0. The `regs` lines show the new values.

**Random calls.** 4096 calls from a fixed seed. Left out, with the reasons in the output, are the calls that take a message pointer, and those
that change state or could start a core. The message calls have their own tests with chosen pointers.

**Not covered:** several cores, power functions other than the power-off (`run-qemu.py --power-cycle` has them, see BOOT.md), interrupts during a call, calls that suspend, SVE registers,
system registers not in the list. An exception in the program itself is reported only while its stack is usable; otherwise the run ends
at the time limit. A single function number that misbehaves is found only if a test names it or the random calls hit it. The program runs without MMU and
caches, which QEMU does not mind. Real hardware would need cache maintenance for shared memory.
