# Testing BL32 without Linux

`crates/nwtest` is a small normal-world program. TF-A starts it in place of U-Boot, at EL1. It sends SMCs that a well-behaved
driver never would, prints one result for each test on the first serial port, and powers the machine off. A run takes
10 to 40 s, or 3 to 9 s if the test program is optimised.
Start-up code and exception vectors come from `aarch64-rt`, the console from `arm-pl011-uart`, the power-off from `smccc`. The SMC under test is our own code,
because no crate sets and checks all registers around it.

    . scripts/env.sh
    scripts/test-nw.py                                   # the original OP-TEE, to check the program itself
    scripts/test-nw.py --expect stage1 --bl32-dir DIR    # Verusty at stage 1: fast calls and registered memory, no TA
    scripts/test-nw.py --self-test                       # the runner refuses broken output; needs no QEMU

`DIR` holds `bl32.bin` and `bl32_extra1.bin`, which `scripts/mkimage.py ELF DIR` makes. `--profile release` tests the optimised build, `--keep` keeps images and logs.
`--expect stage1` selects a build-time feature, `expect-stage1`. The program prints what it was built for, and the runner compares.

**The exit code is 0 only if** all of this holds:

- The program started, and listed exactly the tests that the runner knows.
- Every test has a result, none failed, and at least one passed. Ignored tests are named in the last line; at present there are none.
- The totals agree, and at least 4096 SMCs were sent.
- QEMU powered off by itself within the time limit.
- With `--expect stage1`: the secure console begins with the version, then come "checked" (see [BOOT.md](BOOT.md)), "ready" and "system off", and no line sounds like a failure (`BAD_WORDS` in the runner).
  After it only the panic may follow with which TF-A waits for the power to go. An unexpected interrupt, for example, changes no answer and shows only there.

**To add a test,** write a function in `src/tests.rs`, or in `src/hostile.rs` if it sends messages. Put its name into the list at the top of `src/tests.rs`, and into
`CALL_TESTS` or `MESSAGE_TESTS` in the runner. Say what each kind of BL32 has to answer.
When Verusty reports something else on the secure console, `REPORT` in the runner must follow.

**Registers.** Every SMC starts with a pattern in all general registers that do not carry its arguments. A call fails the test if it changes one of these:

- x4 to x30, SP, SP_EL0, v0 to v31, FPCR, FPSR. We assume version 1.1 or later of the calling convention, which TF-A reports, and results in x0 to x3 only.
- the timers' compare and control registers and the pointer authentication keys, which nobody restores if BL32 changes them
- some system registers of EL1 that TF-A keeps apart, such as SCTLR, VBAR and TTBR0; `src/arch.rs` has the list

**Leaks.** TF-A hands x0 to x3 to the caller as BL32 left them, all 64 bits. At stage 1 every fast call has one exact answer in all four registers, and any bit that is not part of a result must be zero.
For OP-TEE nobody judges x1 to x3 beyond the defined results, nor the upper half of x0. The `regs` lines show the new values.
With every BL32, a new value in x0 to x3 or in a message that is an address in secure memory, `0x0e000000` to `0x0f000000`, fails the test.

**Random calls.** 4096 calls from a fixed seed. Left out, with the reasons in the output, are the calls that take a message pointer, and those
that change state or could start a core. The message calls have their own tests with chosen pointers.

**Messages** (`src/hostile.rs`, `src/message.rs`). The good ways come first: open a session, register memory, use it for a message, unregister, register again.
Then what a driver must not do: too many parameters, wrong types, unknown commands, messages and page lists in secure memory, in a device, outside of memory or not aligned, lists that run in a circle,
one bad page at any place of a long list, sizes that overflow, cookies used twice or never registered, messages that do not fit. After each hostile call, or each small group of them, good calls have to work: open,
register, use, unregister.

- **Memory** is compared after each call: a refused message is unchanged, any other changes only in `session`, `ret` and `ret_origin`, and the page after it never.
- **Random messages:** 2000 from the fixed seed, most of them nearly right. `Model` in `hostile.rs` works out what stage 1 has to answer, from ADAPTER.md and not from the code in `crates/adapter`.
- **Races:** a second core changes every word of a registration, or the entries of a page list, while the first one is in the call, for about a second each. The answer must be one that the interface knows, and
  after a success the memory has to be the normal pages, which a message in it shows. If the different answers do not all occur, there was no race, and the test fails. In a third test both cores call at once.
- **Threads:** one core can use up the threads of OP-TEE, since its calls wait for the normal world. At stage 1 no call waits, so there the test is that many calls in a row all find a thread.

The same tests run against OP-TEE. The program then answers its requests for memory, files and TAs, with "not found" where it can. This shows that the tests understand the interface.

**Where OP-TEE answers differently.** Each case is named in the test with both answers, and a run prints it as `OP-TEE differs`.

| Case | OP-TEE | Verusty at stage 1 |
|---|---|---|
| UUID and revision of the OS, capabilities | Its own; also `MEMREF_NULL` and others | Our own; `DYNAMIC_SHM` and `RPC_ARG` only |
| Unknown yielding call | `EBADCMD` | `0xffffffff` |
| Message commands 6 to 11, for notifications and others | Has some of them; the test skips them | `EBADCMD` |
| Open the device PTA | `SUCCESS` | `ITEM_NOT_FOUND`, no TA |
| Open with a login of more than 32 bits | Takes the low half | `BAD_PARAMETERS` |
| Open with a parameter in memory that is not registered or not normal | `BAD_PARAMETERS` | `ITEM_NOT_FOUND`, the memory is not looked at |
| Register more than 16384 pages, or a size that overflows | `BAD_PARAMETERS` | `OUT_OF_MEMORY` |
| Register 16384 pages | `BAD_PARAMETERS`, its heap is too small in this build | `SUCCESS` |
| A 65th registration, or one page more than 16384 in all | `SUCCESS` while its heap lasts | `OUT_OF_MEMORY` |
| Register cookie 0 | `SUCCESS`, but `CALL_WITH_ARG` cannot unregister it | `BAD_PARAMETERS` |
| Register a cookie that is in use | `SUCCESS`, keeps both, the newer one is found first | `SUCCESS`, the old one is gone, also if the new one fails |
| The same with a message in the old memory | `SUCCESS` | `BAD_PARAMETERS` |
| Unregister with a wrong parameter type | `SUCCESS`, the type is ignored | `BAD_PARAMETERS` |
| Unregister the memory in which the message lies | Not run: from its source, it would wait for itself for ever | `BAD_PARAMETERS` |
| Registered message across two pages | Accepted | `EBADADDR` |
| Registered message behind the end of the memory, in the same page | Accepted, sizes count in whole pages | `EBADADDR` |
| `ret_origin` after register and unregister | Not written | 3, the TEE |

**Not covered:** more than two cores, power functions other than the power-off (`run-qemu.py --power-cycle` has them, see BOOT.md), interrupts during a call, calls that suspend, SVE registers,
system registers not in the list. An exception in the program itself is reported only while its stack is usable; otherwise the run ends
at the time limit. A single function number that misbehaves is found only if a test names it or the random calls hit it. The program runs without MMU and
caches, which QEMU does not mind. Real hardware would need cache maintenance for shared memory.
