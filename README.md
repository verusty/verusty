# Verusty

A TEE operating system for Arm TrustZone in Rust, to be verified with [Verus](https://github.com/verus-lang/verus).

**Status: planning. There is no code yet.**

Verusty is meant to take the place of [OP-TEE OS](https://github.com/OP-TEE/optee_os) in the existing stack. TF-A, U-Boot, Linux with
its `optee` driver, `libteec` and `tee-supplicant` stay as they are. Trusted applications are to be recompiled, not rewritten.

[docs/SCOPE.md](docs/SCOPE.md) has the goals, the design decisions, what is to be proven and what is not, and the stages.

This is a research project, developed in the open and written largely by AI agents. It is not affiliated with OP-TEE.

## Licence

[MIT](LICENSE-MIT) or [Apache 2.0](LICENSE-APACHE), at your option. Contributions are under the same terms.
Files taken from other projects keep their own licence. Should a Linux kernel driver be added, it will be under GPL-2.0.
