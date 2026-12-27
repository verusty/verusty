# Verusty: scope estimate

2026-12-27. First version, to be reviewed. Marks: **[M]** measured here, **[S]** read in source,
**[E]** estimate or judgement.

## Goal

Verusty is a new TEE OS in Rust, verified with Verus. It takes OP-TEE's place (BL32, S-EL1) in the
existing stack: TF-A, U-Boot, Linux with its `optee` driver, `libteec`, `tee-supplicant`. None of these change.
OP-TEE is the reference for interfaces and tests. Its C code is not what we verify.

## Decisions

| Question | Decision |
|---|---|
| TAs | Compatible at the source level, not the binary level. See [TA support](#ta-support) |
| Keys | Held by a separate unprivileged crypto service |
| First transport | OP-TEE's SMC interface through TF-A's `opteed`. FF-A follows right after the first TA, and shapes the core from the start |
| Kernel | New. Take methods and selected proofs from [verus-kernel](https://github.com/shpark/verus-embedded-os), not its core |
| Linux driver, client library | The existing ones. Our own remain possible later |
| First platform | QEMU `virt`, Armv8, GICv3. Base FVP second |

## What we measured

**OP-TEE master passes its own tests** on QEMU 10.0.11 [M]: OP-TEE 4.11.0-458 (`b124438b5`), Linux 7.3, TF-A 2.14.

| Suite | Cases | Failed |
|---|---|---|
| `regression` | 124 | 0 |
| `pkcs11` | 35 | 0 |

Together 43,928 subtests at the default level, in five parallel guests, in about five minutes. The build of October passed too.

**A green xtest can mislead.** About ten checks reported that they were skipped for a missing feature, and their cases still
count as passed [M]. Eight cases look for OP-TEE's internal test service and skip themselves without it [S]. For Verusty,
count skips as "not supported", never as passed.

**Size of OP-TEE's core** as built in October for QEMU, in raw lines of C and assembly with comments, without headers [M]:

| Part | Lines |
|---|---|
| Kernel, memory, Arm code | 31,000 |
| System calls, storage, message handling (`core/tee`) | 13,000 |
| Crypto library (LibTomCrypt) and glue | 38,000 |

**The interfaces are narrow** [S]:

| Interface | Size |
|---|---|
| Linux to TEE, SMC | about 20 functions, several optional; 12 message commands |
| TEE to Linux, RPC | 18 commands. A first version needs few: load a TA, allocate and free shared memory, wait, time |
| TA to kernel | 67 system calls: 27 crypto, 13 storage, 27 other. The ELF loader has 9 to 11 more |

**OP-TEE's 83 published advisories**, grouped by title only, so approximate:

| Area | Count | In Verusty [E] |
|---|---|---|
| Kernel boundary, memory, concurrency | 22 | Main target of the proofs |
| Crypto code and its system calls | 17 | Out of the kernel |
| Hardware, side channels, platforms | 16 | Mostly not covered by proofs |
| TA loading and signatures | 12 | Parser unprivileged; the decision to accept a TA is proven |
| PKCS#11 TA | 10 | Confined to that TA |
| Storage and rollback | 6 | Specified at that stage |

Several of the recent ones are double fetches from shared memory, or races between open and close of
a session. So shared memory and concurrency must be in the model from the start.

## TA support

| Option | Kernel must provide | Verdict |
|---|---|---|
| Only new, native TAs | Our own small interface | Good first step, but almost no test of xtest can run |
| **Source-compatible** | The same small interface; a port of `libutee` on top, in user space | **Chosen** |
| Binary-compatible | All 67 calls exactly as OP-TEE has them, with crypto and storage in the kernel | Rejected |

Reasons:

1. **Tests.** xtest needs OP-TEE's test TAs. We have their source, so recompiling is enough.
2. **A smaller kernel.** `libutee` is linked into each TA [S], so an existing binary contains OP-TEE's system calls.
   Running it would fix 27 crypto and 13 storage calls in our specification. Behind `libutee` we are free to choose.
3. **Less to trust.** Crypto moves to user space, where 17 of the 83 advisories would not reach the kernel.
4. **Rust TAs too.** The Teaclave SDK in the OP-TEE tree builds on the same API [E: to be tried].

`libutee` is about 8,400 lines of C [M]. Most of it can stay; what changes is the layer below it.

**What this gives up:** TAs that exist only as signed binaries do not run. If one turns out to be required, a compatibility
layer can be added, but that should be a decision and not an accident.

**Where keys live.** In OP-TEE the kernel holds key objects, and enforces that a key marked as not extractable
stays hidden from its own TA. A crypto library inside the TA cannot enforce that. So a separate unprivileged crypto
service holds the keys. It costs a switch of address space for each operation, which we must measure.

## Why a new kernel

`verus-kernel` proves a priority scheduler, where one core runs one indivisible kernel entry at a time. Verusty needs several cores in one
kernel. Linux decides when it runs, and TAs come and go. The central state machine does not carry over.

- **Take:** pinned toolchain, `--no-cheating`, mutation tests, QEMU harness, `TRUSTED.md`, independent audits.
- **Adapt:** save and restore of the arm64 context; the model of the page table walk.
- **Leave:** scheduler, mutexes, queues, RISC-V, PMP, MPU.

## Architecture

    Linux: libteec, tee-supplicant, optee driver        untrusted, hostile in the proofs
    ----------------------------------------------------------------------------------
    adapter: SMC first, then FF-A                       verified: validates and translates
    core: sessions, threads, memory ownership, TAs      verified: does not know OP-TEE's format
    arch: entry, context, page tables, TLB, GIC         verified in part, rest listed as trusted
    ----------------------------------------------------------------------------------
    TAs + libutee | ELF loader | crypto | storage       unprivileged

**To prove:**

- Isolation: no TA and no normal-world caller reaches memory of the kernel or of another TA, except by an explicit grant.
- Shared memory: its content may change at any time. Each value is read once into private memory, then checked and used.
- Ownership: each page has one owner. It is cleared before it changes hands, and out of every TLB before it is reused.
- Sessions: no use after close, for any interleaving of cores.
- The adapter refuses malformed messages, and never panics on input from outside.
- Only an accepted TA runs, under the identity that was accepted.

**Not promised:** availability, since Linux decides when we run; side channels; faults injected into hardware; the
correctness of TF-A, the CPU, or the crypto.

## Stages

Lines are verified executable code, without proofs. Hours are elapsed time of Claude sessions, without the time for human
reviews and decisions.

| | Stage | Done when | Lines [E] | Hours [E] |
|---|---|---|---|---|
| 0 | Boot | TF-A starts Verusty as BL32, and Linux still boots | few | 2-6 |
| 1 | Probe | The unmodified `optee` driver initialises; shared memory can be registered | 1,000 | 4-12 |
| 2 | First TA | A `libteec` client calls a built-in TA; interrupts of Linux are served meanwhile | 1,500 | 8-24 |
| 3 | FF-A | The same client works through the driver's FF-A side, with TF-A and with RF-A on QEMU | 1,000 | 10-40 |
| 4 | Core | Several cores and TAs, dynamic memory, isolation proven | 3,000 | 15-40 |
| 5 | Loading | Test TAs, recompiled, load through `tee-supplicant`. The 17 arithmetic cases and the client API case pass, and those of the 1000 series that need no internal service | 1,500 | 12-50 |
| 6 | Crypto | 4000 series (30 cases) and 8000 series (5) | 500 | 8-30 |
| 7 | Storage | 6000 series (23 cases), without RPMB | 1,500 | 10-40 |
| 8 | Rest | Sockets (4 cases) and PKCS#11 (35) | few | 5-30 |

**Sum: about 10,000 lines of verified code, 30,000 to 50,000 lines of proof, 75 to 270 hours.** Stages 0 to 5 are the
heart of the project: 50 to 170 hours.

**Basis.** `verus-kernel` has 6,100 lines in its core, with about 2 lines of specification and proof for each line of code by a
rough count. Its 77 commits span 10.5 hours [M]. We assume 3 to 5 lines of proof for each line here, since concurrency and changing page
tables are harder. The hours are extrapolated from that one project.

**Where that basis is weak.** `verus-kernel` depends on almost no other system software, and Verusty does at every stage except stage 4: TF-A,
U-Boot, Linux, `tee-supplicant`, the TA toolchain. An error there often shows as silence or a hang, in code that is not
ours. A cycle is longer too: today, after the update, the build took about seven minutes and xtest five [M]. So the upper ends of
those stages are about twice what the code alone would suggest. Stage 4 has few such dependencies, but the hardest proofs, and could
also exceed its range. Measure stages 0 to 2, then estimate again.

**SMC and FF-A.** SMC first, since it is what the tested QEMU stack uses, so only BL32 changes. FF-A second and early, for three reasons:

- It is a second user of the core's memory interface. If only SMC existed for long, its habits would leak into the core.
- RF-A has no dispatcher for OP-TEE, only FF-A [S].
- The QEMU tree can already build it, with `SPMC_AT_EL=1` [S], so it needs no FVP.

What FF-A adds [S]: with no hypervisor in the secure world, Verusty must itself be the SPMC, the secure world's partition manager. That means
version and feature queries, discovery, message buffers, memory share and reclaim with descriptors that may come in
fragments, and direct messages. In OP-TEE that file has 3,200 lines, against 700 for SMC. Much of it is for things we
leave out at first: secure partitions, guests, notifications, and memory lending. The messages of OP-TEE inside are the same.

From stage 1 the core therefore treats shared memory as FF-A does: a grant with a handle, which is shared, used and
reclaimed, and cannot be reclaimed while in use. The SMC adapter maps OP-TEE's registration calls to that.

## Tests

The layers follow RF-A, which has unit tests on the host with a fake platform, and a test framework with one half in each world.

1. **Proofs**, with no `assume` or `admit` in the core, and mutation tests that plant bugs.
2. **Host tests** of the core and adapter, with a fake platform.
3. **Two-world tests:** a small normal-world program sends malformed and racing calls that Linux's driver never would.
4. **xtest**, with a list of cases expected to pass at each stage, and all skips reported.
5. **Reviews** by codex and agy: specifications, trusted parts, and agreement with the driver and TF-A.

## Main risks

| Risk | Answer |
|---|---|
| The concurrency model turns out wrong late | Decide it before stage 1. Prove open against close of a session on two cores as an experiment |
| TLB and memory ordering: the proofs trust a model that is wrong | Small model, compared with the Arm manual; tests on FVP. QEMU hides such bugs |
| Proofs become slow or unstable | Small modules, a time limit for each in CI |
| A separate crypto service is too slow | Measure at stage 6 against OP-TEE |
| Time goes into other software, not into Verusty | A small normal-world program instead of Linux for daily work, booting in seconds; the full stack at the end of a stage. Pinned images of everything else, rebuilt only on purpose |
| OP-TEE's interface moves | Pin versions; update on purpose |

## Platforms

- **QEMU:** ready. OP-TEE's stack builds from master. Signing TAs needs a Python that has the module `cryptography`.
- **FVP:** `FVP_Base_RevC-2xAEMvA` 11.28.23 starts. With glibc 2.41 it needs `GLIBC_TUNABLES=glibc.rtld.execstack=2`. OP-TEE has not been booted on it yet.

## Next

1. Review of this document by codex and agy.
2. The concurrency model, tried on open against close of a session on two cores.
3. Stage 0.
