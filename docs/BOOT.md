# Boot

How TF-A starts Verusty, and how the two pass control to each other. Verusty switches on the MMU and the caches, adds itself to the device tree, and hands over
its entry points. It gives each call to the verified code, and runs programs at S-EL0 for it, see [TA.md](TA.md). The code is in `crates/image`, that of the
programs in `crates/user`.

**One image serves two dispatchers of TF-A.** `opteed` passes on OP-TEE's own SMCs, see [ADAPTER.md](ADAPTER.md). `spmd` passes on FF-A, see [FFA.md](FFA.md). At boot the image asks which one is there.
Start, memory and S-EL0 are the same for both. What differs is under *Handoff*.

## Memory

| Range (QEMU `virt`) | Use |
|---|---|
| `0x0e000000`, 1 MB | TF-A: mailbox, BL2, BL31 |
| `0x0e100000`, 15 MB | Verusty, all of it. TF-A enters at the first byte |
| `0x09040000` | Secure UART, a PL011: our console, through `arm-pl011-uart` |
| from `0x40000000` | Normal memory. TF-A puts the device tree at its start |

`link.ld` fixes the address, so there is nothing to relocate. `.bss` is cleared by the entry code,
and checked before the version is printed. It always holds a small sample, so the loop and the check have something to do.
The pool, 2 MB of memory for S-EL0, is not part of it: verified code clears each page of it at boot, and again before it changes hands.

**Programs.** The image contains the TA and its service. `build.rs` compiles them with a second `cargo` in a folder of its own, with the profile of the image, and `scripts/pack.py`
turns each ELF file into whole pages and the numbers for `Program` in `crates/space`. Nothing would apply a relocation, and the kernel checks only the numbers. So the packer refuses

- a layout other than that of `Program::own_at`: code, constants, data, zeroed memory, a page left out, stack, each with its rights and in whole pages
- relocations, dynamic linking, thread-local storage, an entry outside of the code, more than 2 MB
- code with `PACGA` or with a register of the activity monitors (`AMU`), see *Demands on TF-A*

`scripts/pack.py --self-test` feeds it 44 bad programs.

**Image files.** TF-A loads two files, which `scripts/mkimage.py` makes from the ELF file: `bl32.bin`, a header of 28 bytes with load address and size, and
`bl32_extra1.bin`, the image. `bl32_extra2.bin` is for a paged OP-TEE and stays empty. TF-A itself is not rebuilt.

**The manifest,** only for `spmd`: a small device tree that tells it our number (`0x8000`), our version of FF-A (1.1), and where we lie. TF-A loads it as `tos_fw_config.dtb` from the same folder, and does not boot without it.
The source is `crates/image/manifest.dts`. `dtc` of the Device Tree Compiler (tried with 1.7.2) makes the file:

    dtc -I dts -O dtb -o tos_fw_config.dtb crates/image/manifest.dts

## Address space

Every core uses the same tables. **The lower half** (TTBR0, 39 bits) maps each address to itself, in pages of 4 KB. `memory.rs` makes it once, with `aarch64-paging`:

| Part, in this order | Rights |
|---|---|
| Code | Read, execute |
| Constants, then the packed programs in pages of their own | Read |
| Data, `.bss`, the pool | Read, write |
| 32 stacks of 96 KB, one for each core that TF-A supports here | Read, write. Below each lies a **guard page** that is not mapped |
| The UART | Read, write, as a device |
| The device tree, 1 MB from its start | Read, write, as **non-secure** memory. Only while we edit it |

Nothing else is mapped, neither the rest of our 15 MB nor TF-A. In addition `SCTLR_EL1.WXN` makes the hardware refuse to execute whatever is writable.
All of it is for EL1 only and global. A space of S-EL0 has a root of its own, whose first entry leads to these same tables. So the kernel stays where it is when TTBR0 changes. At each boot `check.rs` asks the
processor whether S-EL0 could read or write any of these pages.
**The upper half** (TTBR1) belongs to the adapter: one page, through which alone we reach normal memory after the start.

**Checked at each boot,** by `check.rs`, in every build. It walks all tables of the lower half from TTBR0 and compares each entry with numbers written out there: address, rights, cached or device, secure or not. For each page
it also asks the hardware, with `AT S1E1R` and `AT S1E1W`. It does so while the device tree is mapped, and again at the end. Then come, on every core when it starts or resumes, the switches in `SCTLR_EL1`, and the registers of `init_el1` that say what S-EL0 may use: `VBAR_EL1`, `CPACR_EL1`, `CNTKCTL_EL1`, `MDSCR_EL1` and `TPIDRRO_EL0`. Last, how much of the first stack was
used: 58 KB in a debug build, 26 KB in release. The start needs the most, since the table of the core is built on the stack and then copied. More than 72 KB is a failure, since a panic needs room as well. If all is right, one line begins with `verusty: checked:`, and the scripts want to see it.

An overflow of a stack faults in the guard page, and is reported from the top of the same stack. A single frame of more than 4 KB could jump over the page; rustc touches each
page of such a frame in order, so that it does not.

## Switching on the MMU and the caches

QEMU models neither caches nor most of the barriers, so it shows no mistake here. The order, and why:

**First core**

1. MMU and caches off. **Clean and invalidate** our range, from the code to the last stack. TF-A loaded the image through its caches, and a line written back later would destroy
   what we write now. TF-A has cleaned the image itself; if a part were missing, this would save it.
2. Clear `.bss`, make the tables. All this goes past the caches, to memory.
3. **Invalidate** the same range again: the caches must not hold even a clean line with old content when they go on.
4. `MAIR`, `TCR`, TTBR0. Then `dsb`, invalidate this core's TLB and instruction cache, `dsb`, `isb`. Last `SCTLR`, with MMU and both caches in one write, and `isb`.
5. Map the device tree. Read what normal memory is, add our nodes. Then remove it from the tables and, with `tlbi vaae1is`, from all TLBs. Only now write it back to memory and out of the caches, because U-Boot starts with
   them off: as long as it was mapped as cached, the core could have loaded lines again. The cache instructions need an address, so for them it is mapped once more, as a device.
6. Start the adapter, and switch the upper half on for this core.

**Each other core** does step 4 before its first access to data, since what the first core wrote may still be in that core's cache. It reads only constants of the image until then.
Then it switches on the upper half. It must not do steps 1 and 3: they would throw away what others wrote.

**The window** changes with each call. `sync` in `glue.rs` makes that visible: `dsb ishst`, so that the entry is written; `tlbi vaae1is`, for all cores; `dsb ish` and `isb`, to wait for it.

**For a suspend** `cpu_suspend` switches the MMU and the caches off before it returns, since TF-A saves the registers of EL1 at that moment and restores them later. So `cpu_resume` begins with the MMU off,
and does the same as a new core. Otherwise its first instruction would be fetched through a TLB whose content is not defined.

While the MMU is off, every data access is to device memory. An unaligned one faults, so the target must have `strict-align`, as `aarch64-unknown-none-softfloat` does. Exclusive instructions
are not guaranteed to work, so code that runs then takes no lock.

## Device tree

TF-A passes its address in x2. It was made before the normal world runs, so we trust it, and stop if it is missing or broken. `devicetree.rs` uses `dtoolkit` to

- read the ranges of normal memory: nodes with `device_type = "memory"` that are enabled. On QEMU the node of the secure memory has this type too, but is disabled
- add `/firmware/optee`, by which Linux's driver finds us, with `compatible = "linaro,optee-tz"` and `method = "smc"`. Not with FF-A: there Linux finds us by asking, and would only log a failed probe
- add `/reserved-memory/verusty@e100000` with our 15 MB and `no-map`

Nodes that exist already stay as they are. The tree needs 1 MB of room in normal memory. TF-A keeps it free on this platform.

## Handoff

1. BL31 enters at `0x0e100000`: S-EL1 with SP_EL1, all exceptions masked, MMU off. It passes the address of the device tree in x2.
2. We set up EL1, memory and the console, and print the version.
3. We ask for `FFA_VERSION`, 1.1. The answer -1 means `opteed`, a version from 1.1 on, but below 2, means `spmd`. Anything else stops the boot.
4. We edit the device tree, as above, and start the kernel. It learns there which dispatcher it has, for good.
5. We leave with an `smc` that says that the start is over. BL31 goes on to U-Boot.

### opteed

The `smc` of step 5 has x0 = `0xbe000000` (entry done) and x1 = address of the vector table. From then on BL31 enters through the table. It **jumps to** an entry, so each is one branch instruction. The order is fixed.

| Entry | When | Return code in x0 | x1 |
|---|---|---|---|
| Yielding SMC, fast SMC | Call from the normal world, x0-x7 as given there | `0xbe000005` | Result in w1 to w4, see below |
| `cpu_on` | A core starts | `0xbe000001` | 0 |
| `cpu_off` | A core stops | `0xbe000002` | 0 |
| `cpu_resume` | After a suspend with power down | `0xbe000004` | 0 |
| `cpu_suspend` | Before it | `0xbe000003` | 0 |
| `fiq` | Secure interrupt while the normal world runs | `0xbe000006` | not used |
| `system_off`, `system_reset` | PSCI calls | `0xbe000007`, `0xbe000008` | 0, ignored |

BL31 panics if a power function returns anything but 0 in x1.

### spmd

There is no table. **TF-A comes back behind our own `smc`,** and x0 to x7 are the next message. So each core has a loop, `ffa_loop` in `entry.S`:

```
smc -> set the stack, x0 to x7 into an array; ffa_call(); the array into x0 to x7, 0 into x8 to x17; smc ...
```

- **Before step 5** we check with `FFA_ID_GET` that TF-A calls us `0x8000`, and give it `ffa_secondary` as the entry of the other cores, with `FFA_SECONDARY_EP_REGISTER`. **If TF-A refuses, the boot stops.** The other cores would
  then start at the first byte of the image and clear the memory of the kernel. TF-A refuses if the entry, in the first page of the image, lies outside of `binary_size` in the manifest. It uses this size for nothing else.
- **The `smc` of step 5** is `FFA_MSG_WAIT`, on the first core and at the end of the start of each other one. A core that comes back after it went off starts the same way.
- **`ffa_call`** in `main.rs` does the first step of the kernel, and then S-EL0 and further steps, as by SMC. Two messages concern the image as well: before `FFA_INTERRUPT` is answered, the secure interrupt
  is taken from the GIC, or it would come back for ever. When TF-A says that a core goes off, one line goes to the console.
- **x8 to x17** hold what the compiler left there. TF-A hands them to Linux if both sides speak 1.2 and an answer has a 64-bit number. We never do, and clear them all the same.
- Nothing is kept on the stack or in x18 to x30 from one `smc` to the next, though TF-A would keep them.
- **We are not told** of a suspend, a power-off or a reset. So `verusty: system off` and `system reset` appear only by SMC. After a suspend with power-down nobody cleans TLB and instruction cache as `cpu_resume` does, see section 9 of [FFA.md](FFA.md).

### Both

**More than one core.** Each core gets its own stack, chosen by its MPIDR in the same way as in TF-A. A core that has no stack stops without touching memory.
Every entry starts at the top of the stack again, since nothing is kept on it between entries.

**Locks**, both from `spin`. Exceptions are masked whenever we run, so a core cannot be interrupted while it holds one.

- `KERNEL` holds the `Spmc`, all state of the verified code. Each step of a call has it, `smc` or `call` for what comes from TF-A and `trap` each time S-EL0 stops, and other cores wait. **S-EL0 runs without it.** Fast calls by SMC need no state and take no lock.
  After a panic in a step it stays closed. What a program prints is copied in the step and written to the console after it, as the console is slow.
- The console. A core that waits too long prints all the same, because the holder may have failed.

## Registers

| | Who keeps the normal world's values | What we do |
|---|---|---|
| x0-x3 after an SMC | Replaced by our x1-x4 | The four words of the adapter, upper halves clear. After any other entry 0 |
| x0-x7 with FF-A | Replaced by ours. Under 1.2 also x8-x17 | The eight words of the manager. x8 to x17 are 0 |
| All others of x4-x30, SP_EL0, PMCR_EL0 | BL31 saves and restores | Nothing |
| System registers of EL1 | BL31 saves and restores both worlds. After `fiq` it does **not** save ours, so that entry must leave them as they were | Set SCTLR, CPACR, VBAR, TPIDR, MAIR, TCR, MDSCR, CNTKCTL and both TTBR on each new core |
| Floating point, SVE, FPCR, FPSR, ZCR_EL1, PMUSERENR_EL0 | **Nobody.** This build of TF-A leaves them as they are | The kernel never touches them: the target has no such instructions, and CPACR_EL1 = 0 makes any trap. Around S-EL0 we save and load them, see below |
| SME | **Nobody** | Verusty does not start on a chip with SME |
| Timers of the normal world (except CNTKCTL_EL1, which BL31 keeps), pointer authentication keys | Nobody | Never touch them |

## S-EL0

`run_user` in `user.S` behaves like a function: it loads a frame, does `eret`, and returns when S-EL0 stops. So one stack for each core is enough. `until_linux` in `main.rs` has the loop, for both ways:

```
lock, smc() or call(), unlock -> Return: load Linux's registers if they were saved, SMC back
                      -> User: save Linux's registers the first time; run_user(); lock, trap(), unlock; print -> Return or User ...
```

**Order in `run_user`:** `dsb ishst; isb`, so that table entries which any core wrote before it gave up the lock are visible; `TTBR0_EL1` with root and ASID, floating point on, `isb`; the frame; `eret`. On the way back the
frame first, then `TTBR0_EL1` of the kernel, floating point off, `isb`, PAN on.

**PAN.** Each exception switches `PSTATE.PAN` off here, since `SCTLR_EL1.SPAN` is 1, as Armv8.0 wants it. So both the entry code and `run_user` switch it on, if the chip has it. From then on an ordinary access of the kernel to memory of S-EL0 is an exception, and only `ldtr` and `sttr` work.
After `run_user` and after each copy the kernel checks that PAN is on and that `TTBR0_EL1` has its own tables. It would run on without either, and nobody would notice.

**What stops S-EL0,** by the entry of the vector table:

| Exception | What happens |
|---|---|
| Synchronous | `trap` gets the whole of ESR_EL1. If it is no `svc`, the console shows where it was |
| FIQ | An interrupt of Linux, since this is how the GIC shows interrupts of the other world. We do not touch it. `trap` suspends the call, and Linux takes the interrupt after the return |
| IRQ | A secure interrupt. Reported and dropped, S-EL0 goes on |
| SError | Report, and stop this core |

**Registers of Linux.** Before S-EL0 runs for the first time in an SMC we save what TF-A leaves alone, and load it before the last instruction. This also removes what S-EL0 had there.

- Z0 to Z31, P0 to P15, FFR, FPCR, FPSR; without SVE V0 to V31. To save only V is not enough: writing V clears the upper part of Z.
- `ZCR_EL1`, the length of the vectors at EL1. If Linux runs at EL2, it is not the length that Linux uses. So we keep the old value, set the longest, save, and at the end load with the longest and put the old value back.
- `PMUSERENR_EL0`, 0 for S-EL0.

They lie in `.bss`, one place for each core, which notes whose it is at the first use and refuses any other core. General registers, SP_EL0 and TPIDR_EL0 come back from TF-A.

**What S-EL0 may use:** all general and floating-point registers, TPIDR_EL0, and the physical counter (`CNTKCTL_EL1` = 1), with which a TA can measure. Linux has a clock too, so that gives nothing away. These trap, and are a
crash: SVE, `wfi`, cache maintenance, `dc zva`, `CTR_EL0`, the virtual counter, timers, performance counters, the channel to a debugger (`MDSCR_EL1.TDCC`), access that is not aligned. `TPIDRRO_EL0` is 0.
`wfe` does not trap (`SCTLR_EL1.nTWE`): the architecture promises that only where it would really wait, so nobody could rely on it. `nwtest` tries all system instructions and registers that the architecture has for EL0, but for those of the activity monitors.

**Copies between spaces.** `Memory` in `glue.rs` clears, fills and flushes, and copies for system calls. Such a copy switches `TTBR0_EL1` to the space and uses `ldtr` or `sttr` on that side. So the processor checks the rights of S-EL0 again,
and if the kernel had checked wrongly, it would stop with a report.

## Demands on TF-A

- **For FF-A:** `SPD=spmd`, `SPMD_SPM_AT_SEL2=0`, our manifest, and the address of the device tree in x2, which on QEMU needs `SPMC_OPTEE=1`. Without the tree or with a wrong number in the manifest the boot stops with a message.
  A manifest with `min_ver` 0 is **not** noticed: TF-A then answers Linux's question for the version itself, and Linux uses other layouts than ours.
- **`ENABLE_SVE_FOR_SWD=1`, if the chip has SVE.** The default is 0. OP-TEE's build for QEMU sets it. Without it our first SVE instruction ends in EL3, and TF-A stops the machine. So at boot we first print a line that names the option, and then
  execute one. If nothing follows this line, that is the reason.
- **`PACGA` at S-EL0 ends in EL3 too,** as TF-A lets only the normal world use pointer authentication by default, and EL1 cannot trap it. The same holds for all registers of the activity monitors (`AMU`), at EL1 as well:
  TF-A opens them only for the normal world. We may therefore not even save `AMUSERENR_EL0`. The packer keeps both out of programs. If Linux has opened these counters to user space and a program could still read them,
  the machine would stop, and nothing would leak.
- **`TCR2_EL1` is 0 for us.** On a chip that has this register it could give the bits of our page tables another meaning. TF-A keeps it apart for the two worlds, and ours begins with 0. This is from its source. We do not read it,
  since on a chip where TF-A does not know it that would end in EL3. The check at each boot asks the processor what S-EL0 may reach, so a wrong meaning would probably show there.

## Failures

Exceptions stay masked while we run. A panic or an exception prints a report on the secure console and stops that core for good. There is no recovery, and Linux loses the
core. A failure inside a report stops without a second report. We enable no secure interrupt; if one arrives, it is acknowledged, reported and dropped.
A crash at S-EL0 is no failure of this kind: the line "crash at S-EL0" says where it was, the TA ends, and Linux hears `TARGET_DEAD`.

## Trusted

Nothing in this crate is verified. We rely on:

- TF-A: that it loads the whole image, enters as above, keeps the worlds' registers apart as in the table, and gives us one entry at a time on each core
- with FF-A the manifest, and that TF-A keeps x18 to x30 and `sp` of ours to itself. The loop in `entry.S`, that it brings the eight registers of the kernel to the `smc` unchanged and clears x8 to x17
- `entry.S`, `user.S`, the linker script, `mkimage.py`, `pack.py`, and all `unsafe` blocks
- the crates below, `arm-pl011-uart` and `arm-sysregs`, and what they depend on. `Cargo.toml` pins their versions, `Cargo.lock` those of the rest
- that `arm-pl011-uart` works when two cores use the device at once, which can happen after a failure. It asks for a single owner.
  We rely on it doing nothing but single loads and stores of device registers
- the order of cache, TLB and barrier instructions above, and the values of `SCTLR` and `TCR` in `main.rs`. No test covers them, but for four bits of `SCTLR` at each boot, and in `nwtest` those that decide what S-EL0 may use
- `aarch64-paging`, which writes the tables of the lower half, and `check.rs`, which compares them with the table above
- the glue: that `read` and `write` move each word once and only through the window, that `sync` does what is said above, and that `Memory` clears, fills, copies and flushes what it is told
- that `run_user` loads and saves every register in the order of `Frame`, and that nothing but these and the registers of Linux named above is seen by S-EL0 or changed by it. TA and service themselves are not trusted
- `dtoolkit`, and that the device tree is right about normal memory
- `smccc`, for the three calls to TF-A at the start with FF-A
- `spin`, for one core at a time in the kernel
- the hardware: that the normal world reaches neither our memory nor the secure UART
- rustc and its `core` library, that they emit no floating-point or unaligned access for this target, and exclusive instructions only where the source has them

## Try it

    . scripts/env.sh
    cargo build --locked -p verusty --target aarch64-unknown-none-softfloat
    scripts/run-qemu.py target/aarch64-unknown-none-softfloat/debug/verusty
    scripts/run-qemu.py --optee        # the same stack with OP-TEE, as a control
    scripts/run-qemu.py target/aarch64-unknown-none-softfloat/debug/verusty --ffa    # by FF-A: another TF-A, the same image

The script succeeds when Verusty's version is on the secure console, and Linux has brought up all cores, says "optee: initialized driver" and names our reserved memory exactly once in each boot, and shows `login:`.
A warning of Linux with a call trace is a failure. `--help` lists the options.

**The standard check** after a change to this crate, for the debug and the release build:

    scripts/run-qemu.py target/aarch64-unknown-none-softfloat/debug/verusty --rebind
    scripts/run-qemu.py target/aarch64-unknown-none-softfloat/debug/verusty --power-cycle

**The first** has one core. From the shell it takes the `optee` driver away from its device and gives it back, 260 times, which is more than there are entries for registrations. Linux registers memory each time and has to unregister it.
The driver's own message is not enough here: it also says "initialized" if registering fails, because it takes any failure to open its first session as "no such TA". So after each
time a client of `libteec`, `optee_example_hello_world`, opens a session, and must be told `0xffff0008`, `ITEM_NOT_FOUND`, with origin 3, the TEE. An image that never gives up a
registration fails this. `tee-supplicant` has to be stopped first, since Linux waits until nobody uses the device. With OP-TEE the unbind did not return within 100 s in our one try,
so there is no control run.

**The second** starts two cores, switches each off and on, reboots, logs in again and powers off. It also does the 260 rounds with core 1 off, with core 0 off, and with both after the reboot. QEMU has to end by itself, and Verusty must have reported exactly
these events, in order. The image is padded with `0xff` (`mkimage.py --dirty`), so that memory which the entry code fails to clear is noticed. A plain run does none of this:
it never enters `cpu_off`, `system_off` or `system_reset`, and with one core not `cpu_on` either.

TF-A itself panics on purpose at the end of each power-off and reset, while it waits for the machine to stop, and part of its message may reach the secure console. The script accepts
one such panic in each boot, after TF-A has announced the end on the normal console. Any other is a failure.

**With `--ffa`** both checks run as well. The driver then sits on the bus of FF-A, and Verusty does not report "system off" and "system reset", as nobody tells it. `--ffa --small-manifest` boots with a manifest that gives the image 256 bytes, and wants Verusty to stop with the message about it.

**The rights in the lower half** are checked at each boot, see above. Before that check existed, they were tried once by hand, for debug and release, in a copy with planted accesses. Each of these ended in the report of an exception:

- a write to code, and to constants
- a read of a guard page, and an overflow into it
- a read of TF-A's memory, of memory after our stacks, of the closed window, and of the device tree after its use
- a jump to data, constants, a stack, the UART, and the device tree while it is mapped

`cpu_suspend` and `cpu_resume` are not reached by Linux or by our tests. TF-A cannot complete a suspend with power down on this platform: from its source, it calls `cpu_suspend` and then stops. Their steps were run once by hand, in a copy that did them before each fast call.

**Not covered by any script:**

- `cpu_suspend` and `cpu_resume`; more than two cores
- secure interrupts. We enable none, and nothing here can raise one. That a secure one is not taken for one of Linux was tried once by hand. With FF-A a copy raised one while Linux ran: it came as `FFA_INTERRUPT`, was reported, and Linux went on
- **x8 to x17 at the `smc` of the loop.** Seen once with a debugger that stopped at each `smc` while two cores ran the client, and went off and on: always 0, and before the clearing nearly always something else
- a missing cache or barrier instruction. In particular, without `write_back` or the invalidation of the TLB before the MMU goes on, all runs pass
- **that a flush of a space happens at all.** With `flush` left out all runs pass: QEMU forgets its whole TLB whenever the ASID changes
- `run_user` without its first barrier, which was tried and passes; an SError at S-EL0; TF-A without `ENABLE_SVE_FOR_SWD`
- the loss of FFR: without its `wrffr` all runs pass, since nothing at S-EL1 or S-EL0 writes it in between. The same with FPSR, ZCR_EL1 or PMUSERENR_EL0 is found by `test-nw.py`
- the registers of Linux on a chip without SVE. The client passes there, but nobody watches V0 to V31
- **that `sync` reaches the TLBs of all cores.** With `tlbi vaae1`, for this core only, all runs pass: each core clears its own before each use, and only one is in a step at a time
- the number of a core other than 0 and 1. The scripts look at those two in the line "core .. on"
