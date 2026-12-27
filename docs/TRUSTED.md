# What is trusted

Verusty is at an early stage: a verified core that no kernel uses yet, and a boot image that is not verified. This list covers both, and grows with each stage.
[PROOFS.md](PROOFS.md) explains what is proven.

## For the proofs of `crates/core`

- **The tools:** Verus, its Z3, `vstd`, and rustc. In particular that the compiled code does what the verified source says. Tests check this only by sampling.
- **The statements.** They must say what we want: `model.rs`, the statements in `theorems.rs` with the definitions that they use, and the contracts of the public
  functions of `Table` in `thread.rs`. The proofs cannot tell. Read these to judge the work.
- **For several cores,** the axioms of `vstd` about cells, atomics and ghost state. `vstd` treats atomics as sequentially consistent. That the instructions
  used on Arm give this, and that ordinary memory follows the lock, is trusted.

`crates/core` contains no `assume`, `admit`, `axiom`, `external_body` or `unsafe`. `scripts/verify.sh` rejects them by a search of the text, and the first four also with Verus'
own `--no-cheating`. The search is meant against mistakes, not against somebody who wants to deceive it.

**What the kernel will have to do.** The proofs are about the table, and count only if the kernel:

- makes one table, with at most 1023 threads and 1023 objects. Verus checks this limit only for callers that are verified too
- lets one core at a time call `Table::step`, and passes the number of the core that really runs
- runs the thread that the answer names, with that thread's own registers, and shows it the registers from Linux only if the answer contains them
- states the real reason when a thread stops, and reports every crash with `Kill`
- asks first: pins an object before it uses it, stops using it before `Unpin` or `Release`, and runs a TA only between `EnterTa` and `LeaveTa` or `Kill`
- clears an object only as its last user and before `Release`, and tells Linux that memory is unregistered only after `Release`
- wakes those who wait, as [THREADS.md](THREADS.md) describes

These become proofs of the kernel, or stay on this list.

## For the boot image

Nothing in `crates/image` is verified.

- **Our code:** `entry.S`, the `unsafe` blocks, `link.ld`, and `scripts/mkimage.py`, which writes the load address into the image.
- **Crates in the secure image:**

| Crate | Licence | What we trust it for |
|---|---|---|
| `arm-pl011-uart` 0.6.0 | MIT or Apache 2.0 | Register offsets, baud rate, and order of the set-up of the console |
| `safe-mmio` 0.4.2 | MIT or Apache 2.0 | One aligned load or store of 32 bits for each access |
| `arm-sysregs` 0.6.1 and its parts `-common`, `-el0`, `-el1`, `-aarch32` | MIT or Apache 2.0 | The right registers and fields |
| `bitflags` 2.13.2, `zerocopy` 0.8.66, `thiserror` 2.0.24, `num_enum` 0.7.6 | MIT or Apache 2.0, partly also BSD | Small conversions and types |

  Their macros also run on the build machine, with `syn`, `quote` and others. `Cargo.lock` has all versions; the checks build with `--locked`.
  We read only the parts that we call.
- **One rule of `safe-mmio` that we do not keep:** nothing else may access the device through another pointer. Several cores can print at once, and there is no lock while the MMU is off.
  In this version every access is a single load or store instruction, so the worst that we expect is mixed characters. The crate does not promise that. A lock ends this once the MMU is on.

- **The compiler:** that rustc and `core` emit no floating-point, atomic or unaligned access for this target. With the MMU off, they would fault or not work. We looked at the disassembly.
- **TF-A:** that it loads the whole image, enters it as [BOOT.md](BOOT.md) says, keeps the registers of the two worlds apart, and makes one call at a time on each core. It runs at a higher
  privilege, so a fault there defeats everything here. The same holds for all that starts before it.
- **The hardware:** that the normal world, and devices under its control, reach neither secure memory nor the secure UART. TF-A sets this up, and we do not check it.

## Tested only on QEMU

Nothing has run on real hardware. QEMU does not model caches, so it cannot show a missing cache or barrier instruction. The versions of TF-A, U-Boot and Linux are those of one build of
OP-TEE's QEMU setup. [TESTING.md](TESTING.md) lists what the tests leave out.

## Not covered at all

- Availability. Linux can always stop calling us, or leave its calls unfinished.
- Side channels, and faults that are injected into hardware.
- Overflow of a stack in the boot image, which has no guard page yet.
