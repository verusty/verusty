# Boot

How TF-A starts Verusty, and how the two pass control to each other. Stage 0: Verusty starts, hands over its entry points, and
answers every SMC with "unknown function". The code is in `crates/image`.

## Memory

| Range (QEMU `virt`) | Use |
|---|---|
| `0x0e000000`, 1 MB | TF-A: mailbox, BL2, BL31 |
| `0x0e100000`, 15 MB | Verusty, all of it. TF-A enters at the first byte |
| `0x09040000` | Secure UART, a PL011: our console, through `arm-pl011-uart` |
| from `0x40000000` | Normal memory. Not used at this stage |

`link.ld` fixes the address, so there is nothing to relocate. The order is code, constants, data, `.bss`, stacks. `.bss` is cleared by the entry code,
and checked before the version is printed. It always holds a small sample, so the loop and the check have something to do.
There are 32 stacks of 16 KB, one for each core that TF-A supports here. They have no guard page: an overflow runs into the next stack,
or into the image. That needs the MMU.

**Image files.** TF-A loads two files, which `scripts/mkimage.py` makes from the ELF file: `bl32.bin`, a header of 28 bytes with load address and size, and
`bl32_extra1.bin`, the image. `bl32_extra2.bin` is for a paged OP-TEE and stays empty. TF-A itself is not rebuilt.

**The MMU is off.** This means for our code:

- Every data access is to device memory. An unaligned one faults, so the target must have `strict-align`, as `aarch64-unknown-none-softfloat` does.
- Exclusive and atomic instructions are not guaranteed to work, so there are none, and no lock. The image has no mutable data shared between cores.
- Nothing stops a write to code or constants.
- Our accesses bypass the caches, while TF-A may have mapped this memory as cached. Before stage 2 turns the caches on, the entry code must invalidate our range.
  QEMU does not model caches and would not show a mistake here.

## Handoff

1. BL31 enters at `0x0e100000`: S-EL1 with SP_EL1, all exceptions masked, MMU off. It passes a device tree address in x2, which we ignore.
2. We set up EL1, the stack, `.bss` and the console, and print the version.
3. We return with `smc`, x0 = `0xbe000000` (entry done), x1 = address of the vector table. BL31 goes on to U-Boot.

From then on BL31 enters through the table. It **jumps to** an entry, so each is one branch instruction. The order is fixed.

| Entry | When | Return code in x0 | x1 |
|---|---|---|---|
| Yielding SMC, fast SMC | Call from the normal world, x0-x7 as given there | `0xbe000005` | Result, `0xffffffff` for now |
| `cpu_on` | A core starts | `0xbe000001` | 0 |
| `cpu_off` | A core stops | `0xbe000002` | 0 |
| `cpu_resume` | After a suspend with power down | `0xbe000004` | 0 |
| `cpu_suspend` | Before it | `0xbe000003` | 0 |
| `fiq` | Secure interrupt while the normal world runs | `0xbe000006` | not used |
| `system_off`, `system_reset` | PSCI calls | `0xbe000007`, `0xbe000008` | 0, ignored |

BL31 panics if a power function returns anything but 0 in x1.

**More than one core.** Each core gets its own stack, chosen by its MPIDR in the same way as in TF-A. A core that has no stack stops without touching memory.
Every entry starts at the top of the stack again, since nothing is kept between entries yet. Two cores that print at once mix their characters.

**Linux's driver** probes only if the device tree has `/firmware/optee`. OP-TEE adds this node, and the reservation of its memory, while it boots. We do not yet, so
Linux says nothing about us. `scripts/run-qemu.py --optee-node` adds the node from outside; Linux then reports "api uid mismatch" and goes on. Stage 1 has to settle who adds it.

## Registers

| | Who keeps the normal world's values | What we do |
|---|---|---|
| x0-x3 after an SMC | Replaced by our x1-x4 | Result in x1, upper half clear; x2-x4 cleared |
| x4-x30, SP_EL0, PMCR_EL0 | BL31 saves and restores | Nothing |
| System registers of EL1 | BL31 saves and restores both worlds. After `fiq` it does **not** save ours, so that entry must leave them as they were | Set SCTLR, CPACR, VBAR and TPIDR on each new core |
| Floating point, SVE, SME, FPCR, FPSR | **Nobody.** This build of TF-A leaves them as they are | Never touch them: the target has no such instructions, and CPACR_EL1 = 0 makes any trap |
| Timers of the normal world (except CNTKCTL_EL1, which BL31 keeps), pointer authentication keys | Nobody | Never touch them |

Once TAs use floating point (stage 2), Verusty itself must save, restore and clear these registers.

## Failures

Exceptions stay masked while we run. A panic or an exception prints a report on the secure console and stops that core for good. There is no recovery, and Linux loses the
core. A failure inside a report stops without a second report. We enable no secure interrupt; if one arrives, it is acknowledged, reported and dropped.

## Trusted

Nothing in this crate is verified. We rely on:

- TF-A: that it loads the whole image, enters as above, keeps the worlds' registers apart as in the table, and gives us one entry at a time on each core
- `entry.S`, the linker script and `mkimage.py`, and the `unsafe` blocks in `arch.rs` and `console.rs`
- the crates `arm-pl011-uart` and `arm-sysregs`, and what they depend on. `Cargo.toml` pins their versions, `Cargo.lock` those of the rest
- that `arm-pl011-uart` works when several cores use the device at once. It asks for a single owner, and without a lock we cannot give it one.
  We rely on it doing nothing but single loads and stores of device registers
- the hardware: that the normal world reaches neither our memory nor the secure UART
- rustc and its `core` library, that they emit no floating-point, atomic or unaligned access for this target

## Try it

    . scripts/env.sh
    cargo build --locked -p verusty --target aarch64-unknown-none-softfloat
    scripts/run-qemu.py target/aarch64-unknown-none-softfloat/debug/verusty
    scripts/run-qemu.py --optee        # the same stack with OP-TEE, as a control

The script succeeds when Verusty's version is on the secure console, and Linux has brought up all cores and shows `login:`. `--help` lists the options.

**The standard check** after a change to this crate, for the debug and the release build:

    scripts/run-qemu.py target/aarch64-unknown-none-softfloat/debug/verusty --power-cycle

It starts two cores, switches each off and on, reboots, logs in again and powers off. QEMU has to end by itself, and Verusty must have reported exactly
these events, in order. The image is padded with `0xff` (`mkimage.py --dirty`), so that memory which the entry code fails to clear is noticed. A plain run does none of this:
it never enters `cpu_off`, `system_off` or `system_reset`, and with one core not `cpu_on` either.

TF-A itself panics on purpose at the end of each power-off and reset, while it waits for the machine to stop, and part of its message may reach the secure console. The script accepts
one such panic in each boot, after TF-A has announced the end on the normal console. Any other is a failure.

**Not covered by any script:** `cpu_suspend` and `cpu_resume`, which none of these runs reaches; secure interrupts; more than two cores.
