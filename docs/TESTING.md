# Testing

Two programs in the normal world test BL32. The first one runs without Linux and does what no driver would do. The second one is an ordinary client of libteec in Linux.
`scripts/check.sh` runs both, with the proofs and the lints. All tests run by both ways to BL32, by SMC and by FF-A, each with its own TF-A and the same image.

# Without Linux

`crates/nwtest` is a small normal-world program. TF-A starts it in place of U-Boot, at EL1. It sends SMCs that a well-behaved
driver never would, prints one result for each test on the first serial port, and powers the machine off. A run takes
10 to 40 s, or 3 to 15 s if the test program is optimised.
Start-up code and exception vectors come from `aarch64-rt`, the console from `arm-pl011-uart`, the power-off from `smccc`. The SMC under test is our own code,
because no crate sets and checks all registers around it.

    . scripts/env.sh
    scripts/test-nw.py                                   # the original OP-TEE, to check the program itself
    scripts/test-nw.py --expect stage1 --bl32-dir DIR    # Verusty at stage 1: fast calls and registered memory, no TA
    scripts/test-nw.py --expect stage2 --bl32-dir DIR    # Verusty at stage 2: with the test TA
    scripts/test-nw.py --ffa                             # by FF-A, with the original OP-TEE as manager
    scripts/test-nw.py --ffa --expect stage2 --bl32-dir DIR    # by FF-A, with Verusty as manager
    scripts/test-nw.py --self-test                       # the runner refuses broken output; needs no QEMU

`DIR` holds `bl32.bin` and `bl32_extra1.bin`, which `scripts/mkimage.py ELF DIR` makes. `--profile release` tests the optimised build, `--keep` keeps images and logs.
`--expect stage1` and `stage2` select a build-time feature, `expect-stage1` or `expect-stage2`. The program prints what it was built for, and the runner compares.
`--ffa` adds the feature `ffa` and takes another TF-A. Stage 1 has no FF-A.

**The folders for `--ffa`** lie in `$VERUSTY_STACK`, beside the other images. Both runners use them:

| Folder | What it must contain |
|---|---|
| `ffa` | `bl1.bin`, `bl2.bin`, `bl31.bin` of a TF-A whose dispatcher is `spmd`, with the manager at S-EL1. [BOOT.md](BOOT.md) has the options. And `tos_fw_config.dtb`, which `dtc -I dts -O dtb -o tos_fw_config.dtb crates/image/manifest.dts` makes. BL32 comes from `DIR` or the ELF |
| `ffa-optee` | The same three files of TF-A. `bl32.bin`, `bl32_extra1.bin` and `bl32_extra2.bin` of an OP-TEE built with `CFG_CORE_SEL1_SPMC=y`, and as `tos_fw_config.dtb` the manifest for it that OP-TEE's build for QEMU has. Without its early TAs, or Linux finds a TPM in one of them and does not power off |

U-Boot, Linux and the root file system are the same as without `--ffa`.
`scripts/check.sh` needs the folder `ffa`, and compares its manifest with one that it makes from `crates/image/manifest.dts`. It does not need `ffa-optee`: the runs with OP-TEE, by both ways, test the tests, and are for whoever changes these.

**The exit code is 0 only if** all of this holds:

- The program started, and listed exactly the tests that the runner knows.
- Every test has a result, none failed, and at least one passed. Ignored tests are named in the last line; at present there are none.
- The totals agree, and at least 4096 SMCs were sent.
- QEMU powered off by itself within the time limit.
- With Verusty: the secure console begins with the version, then come "checked" (see [BOOT.md](BOOT.md)), "ready" and "system off", which by FF-A nobody tells us, and no line sounds like a failure (`BAD_WORDS` in the runner).
  After it only the panic may follow with which TF-A waits for the power to go. An unexpected interrupt, for example, changes no answer and shows only there.
  At stage 2 programs print lines of their own, and the tests make a TA crash. Then the kernel's line about a crash at S-EL0 has to be there, and is no failure.
  So has the text with which the TA imitates a panic, once, in one line and with its line ends as escapes.

**To add a test,** write a function in `src/tests.rs`, or in `src/hostile.rs` if it sends messages, or in `src/session.rs` if it needs a TA. Put its name into one of the lists at the top of `src/tests.rs`,
and into the same place in the runner. `src/ffa_tests.rs` is for calls of the manager. Say what each kind of BL32 has to answer.
When Verusty reports something else on the secure console, `REPORT` in the runner must follow.

**Registers.** Every SMC starts with a pattern in all general registers that do not carry its arguments. A call fails the test if it changes one of these:

- x4 to x30, or x8 to x30 by FF-A, SP, SP_EL0, FPCR, FPSR, and the registers of SVE: z0 to z31, whose lower part is v0 to v31, p0 to p15 and FFR. Their length changes from call to call, mostly 256 bits, sometimes 128 or 2048. We assume version 1.1 or later of the calling convention, which TF-A reports, and results in x0 to x3 only, or in x0 to x7 by FF-A.
- the timers' compare and control registers and the pointer authentication keys, which nobody restores if BL32 changes them
- some system registers of EL1 that TF-A keeps apart, such as SCTLR, VBAR and TTBR0; `src/arch.rs` has the list

**Leaks.** TF-A hands x0 to x3 to the caller as BL32 left them, all 64 bits. With Verusty every fast call has one exact answer in all four registers, and any bit that is not part of a result must be zero.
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

**Sessions** (`src/session.rs`). These tests use the test TA of Verusty, or a TA for tests in the kernel of OP-TEE, which holds a mutex for a while. So with both a call can wait for another one.
`Call` goes through a call step by step. After each step it compares the message with a copy: an interrupt changes nothing, a request only its own message, an answer only the outputs.

- **Interrupts:** the timer runs during the SMC, and stops the TA after some microseconds or at its first instruction. The program writes the few registers of the interrupt controller itself, since the crate for it needs older versions of two others that we have.
- **Tickets:** never given out, used before, brought by two cores at once, with junk in all other registers.
- **The other core meanwhile:** while the TA runs on one core without a pause, some hundred calls of the other one have to end. A kernel that keeps its lock while S-EL0 runs lets hardly any through. The client in Linux would not notice.
- **Waiting:** resumed too early, with a wrong answer to the request, with all threads in use, while the session is closed, and on both cores.
- **On the second core:** the test with interrupts runs there once more, with all registers checked, as each core sets up its own. Then a core goes off while a call that an interrupt stopped there is open. Its memory stays in use, the first core ends the call, and the second one comes back and uses the TA.
  `second_core::run` does any part of a test there, while the first core waits. So can other tests.
- **System instructions,** only with Verusty: the TA tries every encoding of `MRS`, `MSR`, `SYS` and `SYSL` with op1 = 3, which the architecture has for EL0, hints and barriers included. 16384 in release, every seventh in a debug build, which needs 5 ms for each crash.
  `is_for_a_ta` lists the 268 that must work, for QEMU's processor. All others have to end the TA. The registers of the activity monitors are left out, as they would stop the machine.
  The second core gets fewer of them: all reads of the timers, the counters of performance and the channel to a debugger, and some of the rest.
- **Only with Verusty,** where OP-TEE is less exact or does something else: calls without room for a request, wrong memory for a TA, unregistering memory that a suspended call uses, a message that changes completely while
  its call is suspended, more than 16 sessions, a crash while others wait, and 3000 random commands. For these a model says from TA.md what has to come out.

**By FF-A** (`--ffa`). `src/ffa.rs` carries the messages, so most tests for messages and sessions run by both ways, with the same expectations. Memory is registered with the manager, and `src/ffa.rs` keeps a list of names and handles.
The tests that only SMC has, such as those for page lists and cookies, are left out. In their place come those of `src/ffa_tests.rs`. Verusty has one exact answer in all eight registers for each of them:

- **The calls of the manager:** versions, features, the buffers, the list of partitions, and every number of FF-A that we do not offer, with several values. TF-A itself answers some of them.
- **Messages:** wrong source and destination, framework bits, unknown services, a message at each place of a page.
- **Descriptors:** each field and each register wrong once, every bit of a good one flipped, every length from 0 to a page, sums that overflow, ranges in secure memory, in a device, outside of memory and not aligned.
  After a share that succeeds, a message in each page shows that it is the right one.
- **Fragments:** short, empty, too long, with a wrong handle, with other calls in between, and after a new `VERSION` or without the buffers.
- **Handles:** made up, single bits flipped, taken back twice, during a suspended call. All 216 places of the table in use: then shares of one page and calls still have to succeed.
- **Races:** a second core changes the descriptor in the buffer during the share.
- **Random calls:** 20000 from the fixed seed. `model` in `ffa_tests.rs` works out each answer from FFA.md.
- **One page in two shares:** the second call waits for the first, and neither share can be taken back while its call runs.
- **Large calls:** calls that together use 16000 of the 16384 pages, and then a small one, which has to pass. The run prints how long the largest one takes.

The same tests run against OP-TEE. The program then answers its requests for memory, files and TAs, with "not found" where it can. This shows that the tests understand the interface.

**Where OP-TEE answers differently.** Each case is named in the test with both answers, and a run prints it as `OP-TEE differs`.

| Case | OP-TEE | Verusty |
|---|---|---|
| UUID and revision of the OS, capabilities | Its own; also others | Our own; `DYNAMIC_SHM`, `MEMREF_NULL` and `RPC_ARG` only |
| Unknown yielding call | `EBADCMD` | `0xffffffff` |
| Message commands 6 to 11, for notifications and others | Has some of them; the test skips them | `EBADCMD` |
| Open the device PTA | `SUCCESS` | `ITEM_NOT_FOUND`, there is only the test TA |
| Open with a login of more than 32 bits | Takes the low half | `BAD_PARAMETERS` |
| Open with a parameter in memory that is not registered or not normal | `BAD_PARAMETERS` | Stage 1: `ITEM_NOT_FOUND`, the memory is not looked at. Stage 2: `BAD_PARAMETERS` |
| Register more than 16384 pages, or a size that overflows | `BAD_PARAMETERS` | `OUT_OF_MEMORY` |
| Register 16384 pages | `BAD_PARAMETERS`, its heap is too small in this build | `SUCCESS` |
| A 257th registration, a 217th of more than one page, or one of two pages if 16384 pages are in use | `SUCCESS` while its heap lasts | `OUT_OF_MEMORY` |
| Register cookie 0 | `SUCCESS`, but `CALL_WITH_ARG` cannot unregister it | `BAD_PARAMETERS` |
| Register a cookie that is in use | `SUCCESS`, keeps both, the newer one is found first | `SUCCESS`, the old one is gone, also if the new one fails |
| The same with a message in the old memory | `SUCCESS` | `BAD_PARAMETERS` |
| Unregister with a wrong parameter type | `SUCCESS`, the type is ignored | `BAD_PARAMETERS` |
| Unregister the memory in which the message lies | Not run: from its source, it would wait for itself for ever | `BAD_PARAMETERS` |
| Registered message across two pages | Accepted | `EBADADDR` |
| Registered message behind the end of the memory, in the same page | Accepted, sizes count in whole pages | `EBADADDR` |
| A ticket after its call has gone on | May be good again, it is the number of the thread | Never good again |
| A message while its call is interrupted | An answer or a request may be in it already | Unchanged |
| `ret_origin` after register and unregister | Not written | 3, the TEE |

**The same by FF-A,** with OP-TEE as the manager. A run prints these too:

| Case | OP-TEE | Verusty |
|---|---|---|
| Version of FF-A, and what a partition can do | 1.2, its own properties | 1.1, 32 contexts, only direct requests |
| One page for both buffers, or buffers of two pages | Accepts | `INVALID_PARAMETERS` |
| `RX_RELEASE` without a list | `DENIED` | `SUCCESS` if there are buffers |
| A second list before the first is released | `BUSY` | The list again |
| The number of partitions with an unknown UUID | `SUCCESS`, 0 | `INVALID_PARAMETERS` |
| Share without buffers | `DENIED` | `INVALID_PARAMETERS` |
| Descriptor in other memory than the buffer | Accepts | `INVALID_PARAMETERS` |
| Another sender, a tag, memory to be wiped, reserved words, a receiver of 8 or 32 bytes | Accepts | `INVALID_PARAMETERS` |
| A range that starts inside a normal page, an empty range beside others | Accepts | `INVALID_PARAMETERS` |
| A handle in the descriptor, or very many pages | `NO_MEMORY` | `INVALID_PARAMETERS` |
| A handle after it was taken back | Used again at once | Not used again at once |
| Taken back twice | `INVALID_PARAMETERS` | The same for shares of the table. `SUCCESS` for a share of one range, which has no record |
| Memory that a call has used | Has to be unregistered first | Can be taken back as soon as no call uses it |
| Memory with an unknown handle in a message | `BAD_PARAMETERS` | `OUT_OF_MEMORY` |
| Unknown command in a message | `EBADCMD` | `EBADADDR`, as for every message that we refuse |
| Unknown service in a message, or bits of the framework | Its own error, some are answered | One error each, see [FFA.md](FFA.md) |
| All places for shares in use | 64 places. The next share fails and frees the first place, which is in use, and a later one stops OP-TEE. So the test ends at 30 | 216 places, then `NO_MEMORY` |

**Not covered:** more than two cores, power functions other than the power-off (`run-qemu.py --power-cycle` has them, see BOOT.md), interrupts at a chosen instruction of the TA other than its first,
system registers not in the list. An exception in the program itself is reported only while its stack is usable; otherwise the run ends
at the time limit. A single function number that misbehaves is found only if a test names it or the random calls hit it. The program runs without MMU and
caches, which QEMU does not mind. Real hardware would need cache maintenance for shared memory.

# With a client in Linux

`client/client.c` is one C program for libteec. It has its own declarations of the GlobalPlatform client API in `client/teec.h`, since the build machine needs no headers of OP-TEE. `scripts/run-qemu.py --client` compiles it with `$VERUSTY_CC` or
`aarch64-linux-gnu-gcc`, links it with the libteec of the pinned root file system, and appends it to the initrd as a second archive. The pinned files stay as they are.

    scripts/run-qemu.py ELF --client                     # Verusty, on one core
    scripts/run-qemu.py ELF --client --smp 2             # calls meet, and move between the cores
    scripts/run-qemu.py ELF --client --el2 --smp 2       # Linux runs at EL2
    scripts/run-qemu.py --optee --client --smp 2         # OP-TEE, to check the client itself
    scripts/run-qemu.py ELF --ffa --client --smp 2       # by FF-A. Also with --el2, --power-cycle and --rebind
    scripts/run-qemu.py --optee --ffa --client --smp 2   # OP-TEE as manager
    scripts/run-qemu.py ELF --ffa --small-manifest       # Verusty has to stop at boot and say why
    scripts/run-qemu.py ELF --client --case crashes      # one case; may be repeated
    scripts/run-qemu.py ELF --kexec --smp 2              # three cases, a kexec, then all cases. Also with --ffa
    scripts/run-qemu.py ELF --measure                    # how long a system call and the service take

The runner knows the name of each case. It wants all of them in their order, each with `ok`, and the last line with the right totals.

- **Shared with OP-TEE:** open and close, an unknown TA, values, wrong commands and types, 16 sessions, memory by address and registered, one buffer twice, empty memory and NULL, an output that is too small, 2 MB, a client that moves to the other core while the TA works,
  two clients, twelve clients for eight threads, clients that are killed during a call. There, `hello_world` and the TAs for tests from the pinned image take the place of ours.
- **Only with Verusty:** a client that fills the table of registrations with buffers of two pages and dies with sessions open, while twelve others work; after it all 16 sessions must be free. It is the first case, since later Linux has enough memory for its messages.
  By FF-A the two pages of a buffer must not be neighbours, or it needs no place in the table. The client asks Linux for the numbers of the pages and swaps them where needed. If the TEE refuses a buffer, libteec tries once more with one of its own,
  whose pages can be neighbours by chance, so the case ends at the first such buffer.
- **Only by FF-A:** the same with 1000 buffers of one page. All of them have to succeed, as they need no place. By SMC they would fill the table.
- **Then, only with Verusty:** all kinds of parameters as the TA sees them, the word of each session, an open that the TA refuses, the service, system calls that must fail, each kind of crash, a crash beside other sessions, and crashes while another client works.
- **All the time** one more process on each core keeps numbers in all registers of SVE and compares them. This finds a kernel that loses registers of Linux. One that saves only as much as `ZCR_EL1` says when the call comes is found with `--el2`, in 4 of 4 runs: there Linux uses another register for its length. With Linux at EL1 it was found only by chance.

**With `--ffa`** the runner also wants to see that Linux found the right manager, by its version of FF-A, and that the driver sits on the bus of FF-A. Errors of the driver when it gives memory back fail the run. So does an attempt of Linux to reach us by SMC first, which means that `/firmware/optee` was left in the device tree.
`--small-manifest` changes `binary_size` in a copy of the manifest to 256 bytes. The message has to come, and Linux must not start.

**With `--kexec`** the root file system has the kernel and itself once more, as files. `verusty-client kexec` loads them and starts the second Linux. Verusty goes on, and the runner wants it to begin only once. All cases then pass in the second Linux, also the one that needs every place in the table.
The clients of the first Linux have ended before. Calls that are open at a kexec stay open for ever, see [ADAPTER.md](ADAPTER.md), and no run tries that. tee-supplicant goes first: by FF-A Linux's driver otherwise waits in its own shutdown until nobody uses `/dev/teepriv0`.

`--measure` makes QEMU count one ns for each instruction. So the numbers can be compared with each other, but are no time of a real machine. [TA.md](TA.md), section 7, has them.

**Which mistakes these runs notice** was tried with planted bugs, see [TA.md](TA.md), section 10. Two are noticed by none of them: a glue that does not flush the TLBs, and a missing barrier. [FFA.md](FFA.md), section 10, has those for FF-A, with two more that nothing on QEMU shows.
For the way by FF-A 18 more were planted in the manager and the image, such as memory in use that goes back, a buffer or a page that is not checked, and a share that outlives a new `VERSION`. 15 were noticed by `test-nw.py --ffa`,
and three by the runs with Linux: one range that cannot be taken back, a wrong answer when a core goes off, and an image that goes on although TF-A refused its entry. A single case of the client can miss the first of these, since the driver keeps the pages for its messages.

**Not covered:** other libteec versions, a client in the kernel, the supplicant, cancellation, and real hardware.
