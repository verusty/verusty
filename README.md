# Verusty

A TEE operating system for Arm TrustZone in Rust, to be verified with [Verus](https://github.com/verus-lang/verus).

**Status: early.** Verusty boots under TF-A in OP-TEE's place, on QEMU. The unmodified `optee` driver of Linux accepts it, and can register memory and take it back.
**No trusted application runs yet:** every attempt to open a session is refused. Two parts are verified: the code that handles what Linux sends in these calls, and the design and bookkeeping for calls that stop in the middle.
Start-up, the console and the copying of bytes are ordinary, tested code.

Verusty is meant to take the place of [OP-TEE OS](https://github.com/OP-TEE/optee_os) in the existing stack. TF-A, U-Boot, Linux with
its `optee` driver, `libteec` and `tee-supplicant` stay as they are. Trusted applications are to be recompiled, not rewritten.

[docs/SCOPE.md](docs/SCOPE.md) has the goals, the design decisions, what is to be proven and what is not, and the stages.

This is a research project, developed in the open and written largely by AI agents. It is not affiliated with OP-TEE.

## Build and test

On x86-64 Linux, with `rustup`, `curl`, `unzip`, `python3` and `qemu-system-aarch64`:

    scripts/install-verus.sh     # the pinned Verus, into ~/.local/opt/verus, and its Rust toolchain
    scripts/verify.sh            # the proofs of both verified crates and their host tests; needs no QEMU
    scripts/check.sh             # everything: proofs, format, lints, and the image in QEMU

`check.sh` prints one line for each step, and fails if any step fails. It takes a few minutes and starts at most two QEMU guests at once.

The steps in QEMU need boot images of TF-A, U-Boot, Linux and a root file system. They are not in this repository, and no script makes them yet.
`VERUSTY_STACK` names their folder, which has to hold `bl1.bin`, `bl2.bin`, `bl31.bin`, `bl32_extra2.bin`, `bl33.bin`, `Image` and `rootfs.cpio.gz`
from a build of OP-TEE for QEMU `virt` (Armv8), and for the runs with OP-TEE also its `bl32.bin` and `bl32_extra1.bin`. The root file system must contain `optee_example_hello_world`, as
that build has it: our tests use it as a client.

[docs/PROOFS.md](docs/PROOFS.md) introduces the proofs for readers new to Verus, [docs/THREADS.md](docs/THREADS.md) has the design of calls that stop,
[docs/ADAPTER.md](docs/ADAPTER.md) that of the calls from Linux, both with all theorems, and [docs/TRUSTED.md](docs/TRUSTED.md) what is taken for granted. [docs/BOOT.md](docs/BOOT.md) says how the image starts, and
[docs/TESTING.md](docs/TESTING.md) how it is tested without Linux.

## Licence

[MIT](LICENSE-MIT) or [Apache 2.0](LICENSE-APACHE), at your option. Contributions are under the same terms.
Files taken from other projects keep their own licence. Should a Linux kernel driver be added, it will be under GPL-2.0.
