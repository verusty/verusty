# What is trusted

Verusty is at an early stage. Two crates are verified, `crates/core` and `crates/adapter`. The boot image uses both, and is not verified itself. This list covers all three, and grows with each stage.
[PROOFS.md](PROOFS.md) explains what is proven.

## For the proofs

- **The tools:** Verus, its Z3, `vstd`, and rustc. In particular that the compiled code does what the verified source says. Tests check this only by sampling.
- **The statements.** They must say what we want: `model.rs`, the statements in `theorems.rs` with the definitions that they use, and the contracts of the public
  functions of `Table` in `thread.rs`. In the adapter: `does` and the theorems in `outcome.rs`, `request` in `message.rs`, `fast_answer` in `smc.rs`, and the contract of
  `Adapter::call`. The proofs cannot tell. Read these to judge the work. `request` and `fast_answer` say what we understand of OP-TEE's interface; tests compare them with the real OP-TEE.
- **The model of the hardware's walk** through the page tables of the window, `window::walk`, and that `set_leaf` is the only place that writes the entry.
- **For the trial with several cores,** `route.rs`, the axioms of `vstd` about cells, atomics and ghost state. `vstd` treats atomics as sequentially consistent. That the instructions
  used on Arm give this, and that ordinary memory follows the lock, is trusted.

Both crates contain no `assume`, `admit`, `axiom`, `external_body` or `unsafe`. `scripts/verify.sh` rejects them by a search of the text, and the first four also with Verus'
own `--no-cheating`. The search is meant against mistakes, not against somebody who wants to deceive it.

**What the image has to do.** The proofs of the adapter count only if the image:

- makes one `Adapter`, starts it once, and lets **one core at a time** use it. A lock from `spin` does this, with exceptions masked. It is not verified, nor is it proven that waiting for it ends
- passes the registers as Linux left them, and the number of the core that really runs
- keeps the contract of `Glue`, which is **assumed**: `read` and `write` move each word once, only through the window, and `sync` makes the page tables visible and empties the TLBs of all cores.
  `example.rs` shows that the contract does not contradict itself, and that `read` may return anything. It does not show that the image keeps it
- tells the adapter the truth about normal memory. That comes from the device tree, and secure memory is a constant in `memory.rs`

**What the kernel has to do for the core.** For registered memory the adapter is proven to: pin before use, `Release` before Linux is told `SUCCESS`, and leave no thread behind. Once there are TAs, the kernel also:
- runs the thread that the answer names, with that thread's own registers, and shows it the registers from Linux only if the answer contains them
- states the real reason when a thread stops, and reports every crash with `Kill`
- runs a TA only between `EnterTa` and `LeaveTa` or `Kill`
- clears an object only as its last user and before `Release`
- wakes those who wait, as [THREADS.md](THREADS.md) describes

These become proofs, or stay on this list.

## For the boot image

Nothing in `crates/image` is verified.

- **Our code:** all of it, above all `entry.S`, the `unsafe` blocks, `link.ld`, and `scripts/mkimage.py`, which writes the load address into the image.
- **The order of cache, TLB and barrier instructions** when the MMU goes on, for the window, for the device tree and around a suspend, and the values of `SCTLR`, `TCR`, `MAIR` and both `TTBR`. QEMU cannot show most mistakes in it.
- **The page tables of the image itself,** the lower half. `aarch64-paging` writes them once at boot, and nothing from Linux gets in. `check.rs` compares each entry with fixed numbers at every boot, and asks the processor
  what it makes of them. That is a test, not a proof.
- **Crates in the secure image:**

| Crate | Licence | What we trust it for |
|---|---|---|
| `arm-pl011-uart` 0.6.0 | MIT or Apache 2.0 | Register offsets, baud rate, and order of the set-up of the console |
| `safe-mmio` 0.4.2 | MIT or Apache 2.0 | One aligned load or store of 32 bits for each access |
| `arm-sysregs` 0.6.1 and its parts `-common`, `-el0`, `-el1`, `-aarch32` | MIT or Apache 2.0 | The right registers and fields |
| `aarch64-paging` 0.12.3 | MIT or Apache 2.0 | The tables of the lower half |
| `dtoolkit` 0.6.0 | Apache 2.0 or MIT | Reading and changing the device tree |
| `spin` 0.12.3 | MIT | The two locks |
| `vstd` and `verus_builtin`, as pinned | MIT | Only names for proofs, as far as we know no code that runs |
| `bitflags` 2.13.2, `zerocopy` 0.8.66, `thiserror` 2.0.24, `num_enum` 0.7.6 | MIT or Apache 2.0, partly also BSD | Small conversions and types; `zerocopy` also the parsing in `dtoolkit` |

  Their macros also run on the build machine, with `syn`, `quote` and others. `Cargo.lock` has all versions; the checks build with `--locked`.
  We read only the parts that we call.
- **One rule of `safe-mmio` that we do not keep:** nothing else may access the device through another pointer. There is a lock, but a core that waits too long for it prints all the same,
  since the holder may have failed. In this version every access is a single load or store instruction, so the worst that we expect is mixed characters. The crate does not promise that.

- **The compiler:** that rustc and `core` emit no floating-point or unaligned access for this target, and no exclusive instruction in the code that runs before the MMU is on. There they would fault or not work. We looked at the disassembly.
- **TF-A:** that it loads the whole image, enters it as [BOOT.md](BOOT.md) says, keeps the registers of the two worlds apart, and makes one call at a time on each core. It runs at a higher
  privilege, so a fault there defeats everything here. The same holds for all that starts before it.
- **The hardware:** that the normal world, and devices under its control, reach neither secure memory nor the secure UART. TF-A sets this up, and we do not check it.

## Tested only on QEMU

Nothing has run on real hardware. QEMU does not model caches, so it cannot show a missing cache or barrier instruction. The versions of TF-A, U-Boot and Linux are those of one build of
OP-TEE's QEMU setup. [TESTING.md](TESTING.md) lists what the tests leave out.

## Not covered at all

- Availability. Linux can always stop calling us, or leave its calls unfinished.
- Side channels, and faults that are injected into hardware.
- A full table of registrations. After a kexec, memory that the old kernel registered stays registered, unless the new one uses the same cookie. OP-TEE keeps it too.
