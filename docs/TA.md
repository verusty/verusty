# Trusted applications (stage 2)

A client of libteec in Linux opens a session with a TA in our image, invokes it and closes the session. The TA runs at S-EL0 in its own address space, and an interrupt of Linux stops it in the middle.
Linux then resumes the call, on any core.

`crates/space` has the address spaces and the secure memory, `crates/calls` the sessions, who is inside the TA, and its registers. Both are proven. [ADAPTER.md](ADAPTER.md) says how messages of Linux get there, [BOOT.md](BOOT.md) how the image enters and leaves
S-EL0, which is not proven. `crates/user` is the library for programs at S-EL0, with the test TA and its service.

**Limits of this stage:** one built-in TA with one instance and a service, 16 sessions, 8 threads, four parameters of at most 2 MB. No cancelling, no loading, no second TA. TAs in Rust are compiled without floating point.

**[T]** is tested on QEMU, **[R]** is read in the source of TF-A or of Linux's driver, **[B]** is only believed. Nothing has run on real hardware.

## 1. Address spaces

- **The kernel stays** in the first GB of the lower half, and in `TTBR1` keeps the window of the adapter. Each *space* has its own root with two entries. Entry 0 leads to the kernel's tables: EL1 only, global, the same everywhere. Entry 1 (from `0x4000_0000`) leads to tables that verified code writes.
- **Two spaces:** TA and service. ASID 0 is the kernel, space `s` has `s + 1`. No two are the same, which is proven, since pages of S-EL0 are not global and a switch flushes nothing.
- **Layout** (`World::reach`): in the first 2 MB a page left out, code, constants, data, zeroed memory, a page left out, stack. Then four places of 2 MB for parameters. Nothing is writable and executable; only code of the program is executable.
- **Before the start** no space leads anywhere, not even to the kernel. `Spaces::start` refuses if tables, pool and programs overlap, and is proven to use the places that the image names.
- **An entry only goes from invalid to valid, or back,** so break-before-make never arises. This is a precondition of the only function that writes leaves. After a removal the space is flushed in the same lock hold. New entries need a barrier before S-EL0 uses them: `run_user` always begins with `dsb ishst; isb`.

## 2. Secure memory

One pool of 512 pages. `World::own` records which space owns which page; the allocator takes the first free ones. The end of a space has one order: tables empty, flush, clear each page, then free. Both programs are
checked to fit at boot, so an open never fails for lack of it. Code and constants are mapped straight from the image and never written. Every mapping is write-back cacheable,
so we expect that no cache needs maintenance before stage 5 [B]. QEMU has no caches and cannot tell.

## 3. Entry and exit

`run_user` behaves like a function: it loads a frame, does `eret`, and returns when S-EL0 stops. One stack for each core is enough, since the kernel never stops in the middle.

```
SMC -> lock, enter(), unlock -> Return: load Linux's registers, SMC back
                             -> User: run_user() without the lock -> lock, trap(), unlock -> Return or User ...
```

`enter` and `trap` decide everything. Verified code keeps frame and call with the thread, so any core can resume it [T]. Without the lock they are safe because only one thread is inside the TA.
`trap` may be called only after `User` on the same core: that is the one precondition that the glue must keep. What a program prints is copied under the lock, but printed after it, since one line can take 90 ms at 115200 baud.
Interrupts of Linux are masked on that core meanwhile, so a TA that prints a lot slows down the core that it is on.

**The frame is not trusted.** S-EL0 can set DIT, SSBS, TCO and BTYPE in its `PSTATE`, so to demand that only flags are set would let a TA stop the kernel. Verified code masks what comes in, and proves that only such bits go out.

| Registers of Linux | Who keeps them |
|---|---|
| x4 to x30, `SP_EL0`, `TPIDR_EL0`, most EL1 system registers | TF-A [R, T] |
| Z, P, FFR, `FPCR`, `FPSR` | **Only we** [R, T]. Saving V is not enough: writing V clears the upper part of Z |
| `ZCR_EL1` | **Only we** [R, T]. It sets how much of Z we save, and if Linux runs at EL2 it is not what Linux uses. So it is set to the longest vectors while we save and load, and then put back |
| `PMUSERENR_EL0` | Nobody else [R, T]. We keep it, and it is 0 for the TA |
| `AMUSERENR_EL0` | Not touched. TF-A lets the secure world use no register of the activity monitors, and any access would stop the machine [R] |
| `MDSCR_EL1` | TF-A [T]. Ours has `TDCC`, so that S-EL0 cannot use the channel to a debugger, which both worlds share |
| SME state | We refuse to start on a chip with SME [T] |

We save this before the first entry to S-EL0 in an SMC, and load it before we leave, which also wipes what the TA had there. `TPIDRRO_EL0` is 0 for the TA. `CNTKCTL_EL1` is 1, so it can read the physical counter and measure.

**Demands on TF-A** are in [BOOT.md](BOOT.md): `ENABLE_SVE_FOR_SWD=1` on a chip with SVE, and that programs contain neither `PACGA` nor a register of the activity monitors, since these end in EL3 and stop the machine. `scripts/pack.py` refuses such programs.
At stage 5 the check moves into the verified loader.

**What S-EL0 may use** of the system instructions and registers is a list in `nwtest`, which tries all 16384 encodings that the architecture has for EL0, but for the activity monitors [T]. It has barriers, hints, the flags and modes of its own `PSTATE`, `FPCR`, `FPSR`, `TPIDR_EL0`, random numbers, the physical counter,
and a few registers that it can only read. All others end the TA: cache maintenance, `dc zva`, `CTR_EL0`, the virtual counter, timers, performance counters, the debug channel, `wfi`. `wfe` is allowed: the architecture lets it trap only if it would really wait, so a TA with it would crash now and then.
SVE and accesses that are not aligned are crashes too [T]. TAs are compiled for strict alignment.

**The kernel cannot use memory of S-EL0 by an ordinary access:** `PSTATE.PAN` is on from Armv8.1. That and `TTBR0_EL1` are checked each time S-EL0 has stopped, and after each copy. A mistake there would show in nothing else.

## 4. Interrupts

- **Of Linux:** FIQ from the lower level. We do not touch the GIC. The thread suspends, and Linux gets `0xffff0004, 0, 0, ticket`. The interrupt stays pending and reaches Linux after the return; its driver then resumes with the ticket [T].
- **Secure:** arrives as IRQ; we acknowledge and report it, and S-EL0 goes on. We enable none. It was tried once by hand.
- **SError:** report and stop, as OP-TEE does [R]. Not tested.

## 5. System calls

`svc`, with any immediate. Number in x8, result in x0. Registers not named stay as they are.

| Number, name | In | Out |
|---|---|---|
| 0 `finish` | x0 result, x9 word of the session, x10 to x17 two words for each parameter | Does not return |
| 1 `panic` | x0 code, only for the TA's own log | Does not return |
| 2 `log` | x0 pointer, x1 length up to 256 | |
| 3 `call_service` | x0 to x3 words, x4 and x5 input, x6 and x7 room for output, each up to 4096 bytes | x1 to x4 words, x5 length |

**Entering a TA:** x0 is why (0 create, 1 open, 2 invoke, 3 close, 4 destroy), x1 the word of the session, x2 the command, x3 the types as GlobalPlatform packs them, x4 to x11 two words for each parameter: values, or pointer and size.
All else is 0. Only outputs that the types allow are taken back, and a size may be larger than it was, as for `SHORT_BUFFER`.

**The service** is entered with x0 = 5, the four words in x1 to x4, input in x5 and x6, room for output in x7 and x8. It ends with `finish`: x0 to x3 words, x4 length. Its first two zeroed pages are for input and output.
If it reports more than there was room for, the TA hears the length, but gets no more bytes than fit.

**Errors:** unknown number `NOT_SUPPORTED`, also when the service calls a service; bad pointer `ACCESS_DENIED`; too long `BAD_PARAMETERS`. Anything but `svc` is a crash, and a crash of the service is one of the TA.

**Buffers must be the space's own memory,** never memory of Linux, so there stays one way out. `check` proves the rights of each byte. Then the copy goes **through a page of the service**: both spaces use the
same addresses, so no single root shows both sides. The side of the TA uses `ldtr` and `sttr` under its own root, so the processor checks again; the other side is the kernel's mapping of the pool.

## 6. Messages, sessions, shared memory

**Memory of Linux is mapped, not copied.** TAs written for OP-TEE expect that, large buffers need no secure memory, and FF-A too gives us pages that we unmap before we give them back. The price: the
content may change at any time, so a TA must copy before it checks, and it sees the rest of the first and last page. Pages are non-secure, cached, never executable, read-only for a pure input, and pinned during the call.

Size 0 maps nothing and gives a pointer that is not NULL. NULL comes as an address 0 and gives pointer 0 and size 0, as in OP-TEE; for it we announce `MEMREF_NULL`. Any other address without a registration is refused: we offer no reserved memory, so the driver sends none [R].

| Message | Events of the core, in order |
|---|---|
| All | `Enter`; `Pin` the memory of message and parameters, each once; ... ; `Unpin` it; `Exit` |
| Open, first | `Create` instance; `EnterTa`; build the spaces; run create; `Publish` it; then as below, already inside. If create fails: `LeaveTa`; `Unpin`; end the spaces; `Release` |
| Open | `Pin` instance; `EnterTa`; `Create` session; run open; `Publish` and `Unpin` session, or if refused `Unpin` and `Release` it; `LeaveTa`; `Unpin` instance |
| Invoke | `Pin` session; `PinInstance`; `EnterTa`; run; `LeaveTa`; `Unpin` both |
| Close | `Pin` session; `PinInstance`; `EnterTa`; `Unpin` and `Close` session; run close; `Release` it; `LeaveTa`; `Unpin` instance |
| Last `Unpin` of the instance | Answers `Last`, and we are inside again: run destroy; `LeaveTa`; end the spaces; `Release` |
| Crash | In one lock hold: `Kill`; the session of this call goes as it would have, a new one is dropped; end the spaces; `Release`. Other sessions stay as empty handles until closed. The next open makes a new instance |

Memory leaves the space, with a flush, whenever the TA finishes an open or invoke, before anything is unpinned. **While a session closes** it is gone for all others: they do not wait for the end of the close.
**A client that dies** needs nothing special: its call runs to the end, then the driver closes each session [T].

**A full table of registrations is worse than it looks.** The driver registers the memory for its own messages too. If that fails while it closes a session, it forgets the session, and here it stays open until the next boot. So a part of the table is kept for registrations of one page, see [ADAPTER.md](ADAPTER.md).
A client that takes larger buffers until none is left can then harm only itself [T]. **One that takes buffers of a single page still can:** nothing tells them from messages. With 255 of them, 2 of 12 other clients could not open a session while it lived [T].

**What Linux hears.** The checks run in the order of `asks::asks`, then `rules::first`, and the first wrong parameter decides.

| Case | Result, origin |
|---|---|
| Open: wrong form; unknown UUID; no session free or a buffer over 2 MB | `BAD_PARAMETERS`; `ITEM_NOT_FOUND`; `OUT_OF_MEMORY`; all TEE |
| Invoke: no such session; its TA crashed earlier; a buffer over 2 MB | `BAD_PARAMETERS`; `TARGET_DEAD`; `OUT_OF_MEMORY`; TEE |
| Close: no such session; its TA crashed earlier | `ITEM_NOT_FOUND`; `SUCCESS`; TEE |
| Registered memory: unknown cookie; range not inside the registration | `BAD_PARAMETERS`; `SECURITY`; TEE |
| Memory by address: 0; anything else | NULL with size 0; `BAD_PARAMETERS`, TEE |
| Open, invoke or close by `CALL_WITH_ARG`, when it would reach the TA | `NOT_SUPPORTED`, TEE, see below |
| The TA crashes during the call | `TARGET_DEAD`, TEE, session 0, no output. If only the last run of the TA crashes, the answer stands that it gave before |
| The TA answers | Its result, origin `TRUSTED_APP`, values and sizes of outputs. The result of a close is always `SUCCESS`, TEE |
| Cancel | `BAD_PARAMETERS`: no call can be cancelled yet |

The 2 MB count from the start of the first page.

**Waiting: whoever waits holds nothing of the TA.** If `EnterTa` says `Occupied`, the thread gives back session and instance, suspends, and later starts anew, with all checks. So nobody waits for a waiter, a session is closed by one thread at most, and
a crash finds nobody else inside. It suspends with the notification RPC (command 4, key = thread + 1). A thread that is done with the TA wakes all who wait and were not told: one RPC for each, then its own answer. An early wake-up is remembered by Linux [R], an extra one does no harm [T].
If Linux never resumes a call, the TA stays occupied: that is denial of service, which Linux can always do. Nor is the order of those who wait kept: a thread that was woken can find the TA occupied again.

A call without room for that RPC (`CALL_WITH_ARG`) could neither wait nor wake others, so it does not get into the TA: `NOT_SUPPORTED`. The driver never sends one here [R].

**Memory in use is not unregistered:** `BUSY`, also when its cookie is registered anew. The driver never asks, as each call holds a reference [R].

## 7. The service, and what a round trip costs

The service sees neither the TA nor memory of Linux, and ends with the TA. For now it only inverts its input. The core needed no change, since only the thread inside the TA gets there.

Measured with `scripts/run-qemu.py ELF --measure`, release build, one core. QEMU counts one ns for each instruction, so these are **numbers of instructions and no times**. Two rounds in one run gave the same numbers.

| From the TA and back | Instructions |
|---|---|
| Empty system call (`log` with 0 bytes) | 1453 |
| Service, no bytes | 3745 |
| Service, 64 bytes in and out | 4067 |
| Service, 4096 bytes in and out | 13643 |

This has all of the real path: assembly, lock, verified step, copies, and the work of the service. In a trial with only the assembly an empty system call took 122, and two in turn under two ASIDs 242, so most of it is the verified step, which copies whole frames of 816 bytes.
A debug build needs three to four times as much. **Only hardware gives a time,** with its caches, TLBs and barriers. So whether a service for each TA is fast enough stays open.

## 8. The theorems

For all messages, registers and faults, any order of steps, on up to 32 cores. They speak of the state between two steps, or of what one step does; the contracts of `Tas` in `crates/calls` and of `enter` and `trap` in `crates/adapter` say that the code keeps to that.

| Name | In plain words | It does not say |
|---|---|---|
| `space_reaches_only_its_own` | S-EL0 reaches constant pages of its program, its own pages, and pages of Linux that are shared now | That the TA uses them wisely |
| `tables_are_out_of_reach` | S-EL0 reaches no page table | |
| `asids_are_apart` | Each space has an ASID of its own, and none has 0 | |
| `old_entries_are_gone` | Nor does an old TLB entry with its ASID lead anywhere else, after any step | That the glue really flushes |
| `placed_as` | Tables, pool and image are the ones that the image named at the start, for ever | That it named the right ones |
| `shared_only_during_a_call` | Memory of Linux is mapped only in the TA, only while the call that named it is inside, only with the asked right, and pinned | That its content stays the same |
| `page_has_one_owner`, `free_pages_are_clear` | No page has two owners, and the last thing that the kernel did to a free page was to clear it | Anything about caches |
| `cleared_when_freed` | A step that takes a page from a space clears it, in this very step. So nothing is left of what S-EL0 wrote there, which is in no log | |
| `memory_stays` | A program that goes on living keeps its pages, and nobody clears or fills them | That S-EL0 or a call of the service does not write there |
| `pages_add_up` | Free and owned pages are always all 512. So both programs always find room | |
| `starts_fresh` | A new instance has its programs as they are in the image, and else only cleared pages | |
| `user_state_masks_nothing` | S-EL0 always runs at EL0, with no interrupt masked, and without single steps | |
| `registers_come_back` | A resumed TA has the frame with which it stopped, whatever others did meanwhile | That the assembly loads it |
| `free_instance_has_nothing` | After a crash or the last close no page and no mapping is left | |
| `other_sessions_stay` | A step changes no session but its own, and an open takes only a free place. A session loses its TA only if the instance is gone | What the TA itself does with its sessions |
| `waiters_are_not_forgotten` | Whoever waits was told, or a thread that does not wait is inside or will tell it | That Linux delivers it, or fairness |
| `one_way_out`, `one_way_out_after_a_resume`, `one_way_out_of_a_new_call` | Registers and words for Linux are one function of `Released`, of Linux's own message and the ticket. The three are for a stop of S-EL0, a resume and a new call | That the answer is harmless. What a TA writes to shared memory leaves by itself |
| `interrupt_releases_a_ticket`, `crash_releases_one_code` | An interrupt tells Linux nothing but the ticket, a crash nothing but `TARGET_DEAD` | How long it took |
| `good_open_is_accepted`, `good_invoke_is_accepted`, `good_close_is_accepted` | A well-formed message gets into the TA, or waits for it | That the TA ends, or that an answer comes |

`placed_as`, `free_pages_are_clear`, `cleared_when_freed`, `memory_stays`, `starts_fresh` and `other_sessions_stay` are statements that the contracts of each step keep, in `crates/calls` and in `crates/adapter`. The others are lemmas. The last four rows are in `crates/adapter`; [ADAPTER.md](ADAPTER.md) has more of these.

**Trusted:** the assembly, the kernel's own tables, the glue that copies, clears and flushes, the lock, the model of walk and TLB, `TCR`, `MAIR`, TF-A, and the packer. TA and service are not.

## 9. The test TA

UUID `bd109f21-175f-439b-a758-04ff04d4a284`; in a message the words `0x9b435f17219f10bd` and `0x84a2d404ff0458a7`. Its session word is a counter that starts at 1. An open takes nothing, or one value input, and is refused with `ACCESS_DENIED` if its a is 1.
Other commands and other types than these give `BAD_PARAMETERS`. A size too small for the output gives `SHORT_BUFFER` and the size needed.

| Command | Parameters | What it does |
|---|---|---|
| 0 `ADD` | value inout | a and b become a + b and a - b, in 32 bits |
| 1 `INVERT` | memory input, memory output | Copies, with all bits inverted. Any size, also 0 |
| 2 `INVERT_IN_PLACE` | memory inout | The same in one buffer |
| 3 `DESCRIBE` | any four | Each value output becomes: a the types in x3, b a number whose bit i is set if parameter i has a pointer that is not 0. Sizes of memory outputs stay |
| 4 `SPIN` | value input a, value output | Computes a million times a, in general and vector registers. b is 1 if all registers were right at each step, a is the checksum, cut to 32 bits |
| 5 `SESSION` | value output | a is the session word, b the number of calls in this session, with this one |
| 6 `ECHO` | memory input, memory output, up to 4096 bytes | Through the service, which inverts |
| 7 `HOSTILE` | value input a and b, memory input, value output | Attempt number a, below. b is what the system call returned |
| 8 `MEASURE` | value input, value output | a = 0: b times an empty `log`; 1, 2, 3: b calls of the service with 0, 64, 4096 bytes. a is the ticks |

**Attempts of `HOSTILE`.** 0 to 9 are system calls that must give an error, which the TA returns: `log` from 0 a kernel address, 1 address 0, 2 a range that wraps, 3 an unmapped page, 4 the memory parameter, 5 with 257 bytes; 6 an unknown number; `call_service` with its output 7 into code, 8 into the memory parameter; 9 from the service. 10 is a `log` that succeeds: 256 bytes that begin like a panic of the kernel on a line of its own.

16 to 37 are crashes: 16 read of a kernel address, 17 of address 0, 18 past the stack; 19 write to code, 20 to the read-only parameter; 21 jump into data; 22 `msr` to a register of EL1, 23 `smc`, 24 `hvc`, 25 SVE, 26 `udf`, 27 `brk`, 28 an unaligned load, 29 `wfi`; 30 `panic`, 31 endless recursion;
32 a crash in the service, 33 the service reads the TA's parameter; 34 read of the upper half, 35 of `0x8000_0000`; 36 `CNTVCT_EL0`, 37 `dc zva`. 38 runs the system instruction with number b, which has the bits L, op0, CRn, CRm and op2; op1 is 3.

## 10. How it is tested

[TESTING.md](TESTING.md) describes the client in Linux and `nwtest`, which does what no driver would do. Host tests in each verified crate play random steps against a second model, written from this text.

**Planted bugs,** one at a time in a copy of the image, or of the verified code. "Client" is the run with libteec on two cores.

| Bug | Noticed by |
|---|---|
| Linux's registers not restored | `nwtest`, and the client: Linux itself fails |
| `ZCR_EL1` not set | The client with Linux at EL2 (4 of 4 runs, some 800 errors each). With Linux at EL1 `nwtest` and the client passed: there we save as much as Linux itself can see |
| Page not cleared, in the glue or in `crates/space` | `nwtest` and the client: the TA checks its new memory. In `crates/space` also the proof |
| The last word of a page of data not copied from the image | `nwtest`: the TA has a page in which no word is zero |
| `CNTKCTL_EL1` with another value on the second core | The kernel's check of that core, and without it `nwtest`, which tries the system instructions there too |
| Linux's registers not restored on the second core only | `nwtest` |
| Wake-up left out | The proof, `nwtest`, and the client, which waits for ever |
| Lock held at S-EL0 | `nwtest`: while the TA runs the second core gets through 1 to 5 rounds of calls, instead of many hundred. The client does not notice |
| One place for the vector registers of Linux on all cores | `nwtest`: the kernel stops the second core that comes. Without that check nothing did, as two cores hardly ever meet there |
| `TTBR0_EL1` not put back after S-EL0, or after a copy; PAN left off | `nwtest`: the kernel stops at its own check |
| A copy that does not use `ldtr` or `sttr` | The exception, in `nwtest` for reads, and with the client for writes. Without PAN nothing did |
| `PMUSERENR_EL0` not cleared; `TDCC` not set; `UCI` set; the virtual counter open; `wfi` allowed | `nwtest`, by trying all system instructions |
| Text of a TA printed as it is | `nwtest`: its runner finds a panic that is none |
| No part of the table kept, or a table of 64 | The client. `nwtest` and the proof too, for the first |
| Two spaces with one ASID; the pool or the tables elsewhere; interrupts masked at S-EL0; the TA cleared after each invoke; pages not cleared at the end | The proof. The host tests find most of these as well |
| Flush left out in `crates/space` | The proof, and the host tests. On QEMU nothing |
| **Flush left out in the glue** | **Nothing.** QEMU forgets its whole TLB whenever the ASID changes. Only reading the code helps |
| **First barrier of `run_user` left out** | **Nothing** on QEMU |

**Not tested:** real hardware with its caches, TLBs and barriers; more than two cores with a TA; SError at S-EL0; a secure interrupt, but for one try by hand; a guest of KVM with short vectors; TF-A without `ENABLE_SVE_FOR_SWD`; the registers of Linux on a chip without SVE.
