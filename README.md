# <img src="docs/logo.svg" height="30" alt=""> Verusty

A TEE operating system for Arm TrustZone in Rust, to be verified with [Verus](https://github.com/verus-lang/verus).

**Status: early.** Verusty boots under TF-A in OP-TEE's place, on QEMU. The unmodified `optee` driver of Linux accepts it, and a client of `libteec` can use
**one small trusted application (TA) that is built into the image.** This works by both ways that the driver knows, OP-TEE's own SMCs and Arm's FF-A, with the same image. The TA runs unprivileged, and interrupts of Linux stop and resume it. No other TA can be loaded yet, and there are no keys, no crypto and no storage.

Five crates are verified: calls that stop in the middle (`core`), address spaces and secure memory (`space`), sessions and the registers of TAs (`calls`), what Linux sends and gets (`adapter`), and the partition manager that FF-A needs (`manager`).
Start-up, the way into and out of a TA, saving registers, and the copying and clearing of bytes are ordinary, tested code. Nothing has run on real hardware.

Verusty is meant to take the place of [OP-TEE OS](https://github.com/OP-TEE/optee_os) in the existing stack. TF-A, U-Boot, Linux with
its `optee` driver, `libteec` and `tee-supplicant` stay as they are. Trusted applications are to be recompiled, not rewritten.

[docs/SCOPE.md](docs/SCOPE.md) has the goals, the design decisions, what is to be proven and what is not, and the stages.

This is a research project, developed in the open and written largely by AI agents. It is not affiliated with OP-TEE.

## Build and test

On x86-64 Linux, with `rustup`, `curl`, `unzip`, `python3`, `dtc` and `qemu-system-aarch64`:

    scripts/install-verus.sh     # the pinned Verus, into ~/.local/opt/verus, and its Rust toolchain
    scripts/verify.sh            # the proofs of the five verified crates and their host tests; needs no QEMU
    scripts/check.sh             # everything: proofs, format, lints, and the image in QEMU

`check.sh` prints one line for each step, and fails if any step fails. It takes about six minutes and starts at most two QEMU guests at once. `VERIFY_JOBS=1` makes `verify.sh` slower, but it then needs less memory.

The client that runs in Linux is written in C. It needs a compiler for aarch64 Linux: `$VERUSTY_CC`, or else `aarch64-linux-gnu-gcc`.

The steps in QEMU need boot images of TF-A, U-Boot, Linux and a root file system. They are not in this repository, and no script makes them yet.
`VERUSTY_STACK` names their folder, which has to hold `bl1.bin`, `bl2.bin`, `bl31.bin`, `bl32_extra2.bin`, `bl33.bin`, `Image` and `rootfs.cpio.gz`
from a build of OP-TEE for QEMU `virt` (Armv8), and for the runs with OP-TEE also its `bl32.bin` and `bl32_extra1.bin`. The root file system must contain `optee_example_hello_world`, as
that build has it: our tests use it as a client. For FF-A the folder needs a second TF-A, in a folder `ffa`. [docs/TESTING.md](docs/TESTING.md) says what belongs there.

[docs/PROOFS.md](docs/PROOFS.md) introduces the proofs for readers new to Verus, [docs/THREADS.md](docs/THREADS.md) has the design of calls that stop,
[docs/TA.md](docs/TA.md) that of trusted applications, [docs/ADAPTER.md](docs/ADAPTER.md) that of the calls from Linux, [docs/FFA.md](docs/FFA.md) that of FF-A, each with its theorems, and [docs/TRUSTED.md](docs/TRUSTED.md) what is taken for granted. [docs/BOOT.md](docs/BOOT.md) says how the image starts, and
[docs/TESTING.md](docs/TESTING.md) how it is tested, with Linux and without.

## Licence

[MIT](LICENSE-MIT) or [Apache 2.0](LICENSE-APACHE), at your option. Contributions are under the same terms.
Files taken from other projects keep their own licence. Should a Linux kernel driver be added, it will be under GPL-2.0.
