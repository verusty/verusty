# What is trusted

Verusty is at an early stage. Five crates are verified: `core`, `space`, `calls`, `adapter` and `manager`. The boot image uses them, and is not verified itself. This list covers all of it, and grows with each stage.
The TA and its service in `crates/user` are **not** trusted: the proofs hold whatever they do.
[PROOFS.md](PROOFS.md) explains what is proven.

## For the proofs

- **The tools:** Verus, its Z3, `vstd`, and rustc. In particular that the compiled code does what the verified source says. Tests check this only by sampling.
- **The statements.** They must say what we want: `model.rs`, the statements in `theorems.rs` with the definitions that they use, and the contracts of the public
  functions of `Table` in `thread.rs`. In `space`: `world.rs`. In `calls`: `rules.rs`, the definitions in `calls.rs`, and the contracts of `Tas`.
  In the adapter: the contracts of `Adapter::enter`, `trap` and `start_all`, with `enters`, `trapped` and `leaves` in `step.rs`, `does` in `outcome.rs`, `asks` in `asks.rs`, `request` in `message.rs`, and `fast_answer` in `smc.rs`. The proofs cannot tell. Read these to judge the work. `request` and `fast_answer` say what we understand of OP-TEE's interface; tests compare them with the real OP-TEE.
  In the manager: the contracts of `Spmc::call`, `smc`, `trap` and `start`, with `called`, `managed`, `row_of` and `has_stopped` in `table.rs`, `words_of` in `abi.rs`, and in `shares.rs` what a share does.
  `table.rs` and `abi.rs` say what we understand of FF-A, TF-A and Linux's driver; only tests compare them with the real ones.
- **The trait `Manager`,** in `promise.rs`, says what the endpoint may believe of whoever manages shared memory. For our own manager all of it is proven. For another one, at S-EL2, each of its contracts would be an assumption,
  and one of them does not hold for Hafnium, see [FFA.md](FFA.md#5-the-interface-and-what-we-assume-about-a-manager).
- **The model of the hardware's walk** through the page tables of the window, `window::walk`, and that `set_leaf` is the only place that writes the entry.
- **The model of the tables of TAs,** in `crates/space`: the walk, which rights the bits of an entry give, and a TLB that may keep any old entry until its ASID is flushed. It was written from memory of the architecture
  and compared only with the constants of `aarch64-paging`, not yet with the Arm manual.
- **For the trial with several cores,** `route.rs`, the axioms of `vstd` about cells, atomics and ghost state. `vstd` treats atomics as sequentially consistent. That the instructions
  used on Arm give this, and that ordinary memory follows the lock, is trusted.

The five crates contain no `assume`, `admit`, `axiom`, `external_body` or `unsafe`. `scripts/verify.sh` rejects them by a search of the text, and Verus checks each of them with its
own `--no-cheating`. The search is meant against mistakes, not against somebody who wants to deceive it.

**What the image has to do.** The proofs of the adapter and the manager count only if the image:

- makes one `Spmc`, which holds the one `Adapter`, starts it once, says truly whether TF-A speaks FF-A, and lets **one core at a time** use it. A lock from `spin` does this, with exceptions masked. It is not verified, nor is it proven that waiting for it ends
- passes the registers as TF-A hands them over, puts the answer into them, and the number of the core that really runs
- keeps the contract of `Glue`, which is **assumed**: `read` and `write` move each word once, only through the window, and `sync` makes the page tables visible and empties the TLBs of all cores.
  `example.rs` shows that the contract does not contradict itself, and that `read` may return anything. It does not show that the image keeps it
- keeps the contract of `Hardware`, also **assumed**: `clear`, `fill` and the copies change exactly the page or bytes that they are told, `flush` removes all old entries of that ASID on all cores, and `print` shows the text and nothing else
- tells the verified code the truth about normal memory. That comes from the device tree, and secure memory is a constant in `memory.rs`. Also about the places of tables, pool and programs: the proof says that these are used, not that they are right
- after `User`, runs S-EL0 with exactly the frame and the `TTBR0` that it was given, and calls `trap` next on this core, with the frame and the reason as the processor left them
- puts the vector registers of Linux back before each `Return`, so that nothing of a TA is left in them

What [THREADS.md](THREADS.md) asks of a kernel that uses the core is proven for the verified code: pin before use, run the right thread, state the real reason, report crashes, clear before release, wake those who wait.

## For the boot image

Nothing in `crates/image` is verified.

- **Our code:** all of it, above all `entry.S` with its loop for FF-A, `user.S`, the `unsafe` blocks, `link.ld`, `build.rs`, and `scripts/mkimage.py`, which writes the load address into the image.
- **That x8 to x17 are cleared** before each `smc` by FF-A. No test notices when this is left out. A TF-A with another version of FF-A would hand them to Linux.
- **The manifest** `crates/image/manifest.dts`: our number, version, address and size. The boot stops if the number is wrong or the size too small to hold the entry of the other cores. A wrong version is not noticed.
- **`scripts/pack.py`,** which puts the programs into the image. It refuses `PACGA` and the registers of the activity monitors. At S-EL0 these end in EL3 and stop the machine, so a TA that got past it could do that.
- **The order of cache, TLB and barrier instructions** when the MMU goes on, for the window, for the device tree and around a suspend, and the values of `SCTLR`, `TCR`, `MAIR`, both `TTBR`, `MDSCR`, `CNTKCTL` and `PSTATE.PAN`.
  The same for flushes of spaces and the first barrier in `run_user`: when we left them out, no test on QEMU noticed. QEMU cannot show most mistakes in it.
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
| `smccc` 0.2.3 | MIT or Apache 2.0 | The `smc` instruction and its registers, for our questions to TF-A at the start |
| `vstd` and `verus_builtin`, as pinned | MIT | Only names for proofs, as far as we know no code that runs |
| `bitflags` 2.13.2, `zerocopy` 0.8.66, `thiserror` 2.0.24, `num_enum` 0.7.6 | MIT or Apache 2.0, partly also BSD | Small conversions and types; `zerocopy` also the parsing in `dtoolkit` |

  Their macros also run on the build machine, with `syn`, `quote` and others. `Cargo.lock` has all versions; the checks build with `--locked`.
  We read only the parts that we call.
- **One rule of `safe-mmio` that we do not keep:** nothing else may access the device through another pointer. There is a lock, but a core that waits too long for it prints all the same,
  since the holder may have failed. In this version every access is a single load or store instruction, so the worst that we expect is mixed characters. The crate does not promise that.

- **The compiler:** that rustc and `core` emit no floating-point or unaligned access for this target, and no exclusive instruction in the code that runs before the MMU is on. There they would fault or not work. We looked at the disassembly.
- **TF-A:** that it loads the whole image, enters it as [BOOT.md](BOOT.md) says, keeps the registers of the two worlds apart (but for those in [TA.md](TA.md#3-entry-and-exit), which we keep), is built with `ENABLE_SVE_FOR_SWD=1` if the chip has SVE, and makes one call at a time on each core. By FF-A also that `spmd` says truly who sent a message, and keeps Linux from sending those of TF-A. It runs at a higher
  privilege, so a fault there defeats everything here. The same holds for all that starts before it.
- **A suspend with power-down, by FF-A:** nobody tells us of it, so the processor or TF-A has to leave TLB and instruction cache clean. Not tested.
- **The hardware:** that the normal world, and devices under its control, reach neither secure memory nor the secure UART. TF-A sets this up, and we do not check it.
  Verusty refuses to start on a chip with SME, since it does not keep those registers for Linux.

## Tested only on QEMU

Nothing has run on real hardware. QEMU does not model caches, so it cannot show a missing cache or barrier instruction. The versions of TF-A, U-Boot and Linux are those of one build of
OP-TEE's QEMU setup. [TESTING.md](TESTING.md) lists what the tests leave out.

## Not covered at all

- Availability. Linux can always stop calling us, or leave its calls unfinished.
- A hypervisor in the normal world that keeps guests or Linux apart from each other's memory, such as `kvm-arm.mode=protected`. By both ways Linux can name any page of normal memory. See [FFA.md](FFA.md#9-limits-and-what-we-ask-of-tf-a).
- Side channels, and faults that are injected into hardware.
- A full table of registrations, by SMC. It has 256 places. **Any Linux process that may use the TEE can fill it** with buffers of one page. Then other clients can fail, and a session that Linux closes at that moment can stay open until the next boot. See [ADAPTER.md](ADAPTER.md).
  After a kexec, memory that the old kernel registered stays registered, unless the new one uses the same cookie. OP-TEE keeps it too.
  By FF-A a client can fill the table of shares too, but the driver's own messages need no place there. Other clients can then still open sessions and call, but not share scattered buffers. Calls that wait can also hold all 64 MB that all calls together may use.
- **A kexec while a client is in a call.** The call stays open for good, by both ways, with its thread, its memory and the TA that it is in. Clients of the new kernel then wait for ever, and with enough such calls the new kernel does not finish its boot. So end all clients before a kexec, or reset the machine.
  A kexec after all clients have ended works and is tested.
