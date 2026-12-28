# Verusty: scope estimate

2026-12-27. Second version, after reviews by codex and agy. Marks: **[M]** measured here, **[S]** read in source,
**[E]** estimate or judgement.

## Goal

Verusty is a new TEE OS in Rust, verified with Verus. It takes OP-TEE's place (BL32, S-EL1) in the
existing stack: TF-A, U-Boot, Linux with its `optee` driver, `libteec`, `tee-supplicant`. None of these change.
OP-TEE is the reference for interfaces and tests. Its C code is not what we verify.

## Decisions

| Question | Decision |
|---|---|
| TAs | Compatible at the source level, not the binary level. See [TA support](#ta-support) |
| Keys and storage | An unprivileged service outside the kernel, with **one instance per TA**. See [Keys and storage](#keys-and-storage) |
| Algorithms | A reduced set at first. See [Algorithms](#algorithms) |
| First transport | OP-TEE's SMC interface through TF-A's `opteed`. FF-A follows right after the first TA: first with Verusty as its own partition manager, later also as a partition under one at S-EL2 |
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
| TA to kernel | 56 system calls: 27 crypto, 13 storage, 16 other. The ELF loader has 12 of its own |

**OP-TEE's 83 published advisories**, grouped by title only, so approximate:

| Area | Count | In Verusty [E] |
|---|---|---|
| Kernel boundary, memory, concurrency | 22 | Main target of the proofs |
| Crypto code and its system calls | 17 | Out of the kernel, and confined to the instance of one TA |
| Hardware, side channels, platforms | 16 | Mostly not covered by proofs |
| TA loading and signatures | 12 | Parser unprivileged; which bytes may run is decided by a small verifier |
| PKCS#11 TA | 10 | Confined to that TA |
| Storage and rollback | 6 | Specified at that stage |

The counts help to set priorities. They are no evidence that Verusty would have stopped these bugs. Several of the recent ones are double fetches from shared memory, or races between open and close of
a session. So shared memory and concurrency must be in the model from the start.

## TA support

| Option | Kernel must provide | Verdict |
|---|---|---|
| Only new, native TAs | Our own small interface | Good first step, but almost no test of xtest can run |
| **Source-compatible** | The same small interface; a port of OP-TEE's TA libraries on top, in user space | **Chosen** |
| Binary-compatible | All 56 calls exactly as OP-TEE has them | Rejected |

Reasons:

1. **Tests.** xtest needs OP-TEE's test TAs. We have their source.
2. **A smaller kernel.** `libutee` is linked into each TA [S], so an existing binary contains OP-TEE's system calls.
   Running it would fix 27 crypto and 13 storage calls in our kernel's interface. Behind `libutee` we are free to choose.
3. **Less to trust.** Crypto and storage move out of the kernel.

**What has to be ported** [S]. `libutee` alone (8,400 lines) is not enough. TAs also link `libutils`, `libmbedtls` and `libdl`, and use OP-TEE's
linker script and entry code. The Rust SDK (Teaclave) needs the same entry symbols and linker script.

**Not supported at first:** shared libraries and `dlopen`, C++ exceptions, thread-local storage, subkeys, supplicant plugins, attestation, secure
data path, fTPM. Each needs a decision before it is added. The list of supported tests names every excluded case.

**What this gives up:** TAs that exist only as signed binaries do not run. If one turns out to be required, a compatibility
layer can be added, but that should be a decision and not an accident.

## Keys and storage

In OP-TEE the kernel holds the keys. In Verusty an unprivileged service does, and it also does storage, because GlobalPlatform treats
a key in memory and a stored key as the same kind of object: a key can be stored without its bytes ever reaching the TA [S].

**One instance per TA.** With one service for all, a single bug would expose the keys of every TA. So each TA has its own instance. The kernel tells the
instance who calls, gives it only the storage key of its TA, and ends it with the TA.

**What is promised:** the bytes of a key created inside the service, and marked as not extractable from the start, are not given to the TA.

**What is not:** a key that the TA made or imported itself has been in its memory. The PKCS#11 TA generates some keys that way [S]. A bug in the service
can expose the keys of its own TA.

**Cost:** at least two switches of address space for each call, buffers that must be copied or mapped, memory for each instance, and time to start
one. Measured at stage 2, from the TA to a service and back: 3,745 instructions without data, and 13,643 with 4096 bytes each way [M]. An empty system call takes 1,453. These are counts
from QEMU and no times; only hardware can tell whether it is fast enough. Most of it is verified code that copies whole register frames, which can be improved.

### Algorithms

| When | Algorithms |
|---|---|
| First, to get the service working end to end | AES-GCM, SHA-256, HMAC, random numbers |
| Then | ECDSA, ECDH, Ed25519, X25519, RSA; other modes of AES; the rest of SHA-2; SHA-3; SHA-1, for existing users |
| When something needs them | CCM, XTS, SHAKE |
| Left out | SM2, SM3, SM4, DES, 3DES, DSA, finite-field DH, MD5 |

SM2/3/4, DES, 3DES, DSA and DH are about a fifth of OP-TEE's crypto code [M]. The saving in effort is smaller, since algorithms come from existing
libraries. Without MD5, some checks of the PKCS#11 suite cannot pass. We do not claim full GlobalPlatform coverage. For comparisons, OP-TEE is to be
built with the same set. Adding an algorithm must not change the kernel.

## Why a new kernel

`verus-kernel` proves a priority scheduler, where one core runs one indivisible kernel entry at a time. Verusty needs several cores in one
kernel. Linux decides when it runs, and TAs come and go. The central state machine does not carry over.

- **Take:** pinned toolchain, `--no-cheating`, mutation tests, QEMU harness, `TRUSTED.md`, independent audits.
- **Adapt:** save and restore of the arm64 context, extended by the floating-point registers that TAs use.
- **Write new:** the model of page tables and TLB. The old one has no bit for secure and normal memory, no ASIDs, and flushes one core only.
- **Leave:** scheduler, mutexes, queues, RISC-V, PMP, MPU.

## Architecture

Linux: libteec, tee-supplicant, optee driver        untrusted, hostile in the proofs
    ----------------------------------------------------------------------------------
    adapter: SMC first, then FF-A                       verified: validates and translates
    core: threads, sessions, memory, TAs                verified: does not know OP-TEE's format
    verifier: SHA-256, one signature scheme, key derivation   small, trusted
    arch: entry, context, page tables, TLB, GIC         verified in part, rest listed as trusted
    ----------------------------------------------------------------------------------
    TA + libraries | its key and storage service | ELF loader     unprivileged

### Threads

A call can stop in the middle: for an interrupt of Linux, or to ask Linux for something (RPC). Linux resumes it, perhaps on another
core, perhaps never, perhaps twice at once. This is the center of the model, and comes before anything else.

- A thread is free, running on one core, or suspended for one stated reason. Only a suspended thread can be resumed, by one core, for that reason.
- A suspended thread keeps its session, TA, memory and shared memory alive. Closing waits, or finishes later.
- Every answer to an RPC is hostile input.
- Registers of a TA, including floating point, never reach Linux.

### Memory

Secure and normal memory follow different rules:

| | Secure memory | Normal memory shared with us |
|---|---|---|
| Owner | One: kernel, one TA instance, one service, or free | Always Linux, which can write at any time |
| Before it changes hands | Cleared, and out of every TLB and instruction cache | Unmapped, and out of every TLB. Never cleared by us |
| Mapped | By its owner | As normal memory only, while a call or registration uses it |

There are two ways to use normal memory:

- **Registered:** a range with a handle that Verusty chooses. SMC lets Linux choose a number, so the adapter keeps a table from that number to our handle.
  While a call uses the memory, unregistering is refused as busy. Linux's driver never asks for it then, since each call holds a reference [S].
- **Borrowed:** a checked physical range, for one call. SMC needs this: the first registration itself arrives in memory that is not registered [S].

FF-A maps to the first, and also gives memory back in a separate step.

### Existing crates

Outside the verified core we use the crates that RF-A uses, instead of writing our own: first those of
[ArmFirmwareCrates](https://github.com/ArmFirmwareCrates), then the related ones from Google. We write our own only where a crate does not fit, and say why.

| Need | Crate |
|---|---|
| Console | `arm-pl011-uart` |
| System registers | `arm-sysregs` |
| Test program: start-up, SMC, PSCI | `aarch64-rt`, `smccc` (`arm-psci` has only the types of PSCI, and makes no calls) |
| Page tables of the image itself | `aarch64-paging` |
| Device tree | `dtoolkit` |
| Locks | `spin` |
| Interrupts, timer (when needed) | `arm-gic`, `arm-generic-timer` |
| FF-A | None so far. `arm-ffa` 0.6.0 reads only access descriptors of version 1.2, and only whole lists, while Linux sends those of 1.1 in fragments [S]. So a verified parser of our own does it, see [FFA.md](FFA.md) |

A crate that runs in the secure world is trusted code: its version is pinned, and [TRUSTED.md](TRUSTED.md) names it. The core itself depends only on `vstd`. Page tables that show memory of Linux or of TAs, and the checks
of what Linux sends, stay in verified code. Those of the image itself are made once at boot by `aarch64-paging`, and checked at every boot.

## Security goal

*Draft of 2026-12-27, after a comparison with [Komodo](https://doi.org/10.1145/3132747.3132782) (SOSP 2017). The goal is not proven. Since stage 2 some parts are: saved registers come back, freed pages are cleared,
and what the kernel gives to Linux is one function of a short list, see [TA.md](TA.md#8-the-theorems).*

For each TA, against Linux and all other TAs working together, over any order of steps on any number of cores:

- **Integrity:** no step made for somebody else changes the memory or the saved registers of the TA. They reach it only through inputs that it takes:
  parameters, shared memory, answers to RPCs. When it is resumed, its registers are what they were.
- **Confidentiality:** take two executions that differ only in what the TA keeps secret. If the same is released in both, Linux and the other TAs see the same in both.

**What is released** is one function in the specification, never an axiom: what the TA returns or writes to shared memory; that it stops, and why; its RPCs; which TAs, sessions and threads
exist, with tickets and handles; memory sizes; refusals such as "in use". What is not on the list must not depend on a secret.

**What Linux sees** is the result registers, normal memory, and floating-point and SVE registers. TF-A restores the other general registers, and is trusted for that.

**What the proof needs first:** an owner for each thread, session, instance and page, which the model has since stage 2 for its one TA; and a fixed or released choice wherever the model says "any free slot".
We also prove that the assumptions of each top-level theorem can be met, by two executions with different secrets, and that each step gives back what the next one assumes.

**To keep the later proof cheap,** the kernel follows four rules from the first TA on: everything that Linux gets leaves through one place in the code; each page, thread, session and instance
records its owner; secure memory is cleared when it is freed; floating-point and SVE registers are saved and cleared before Linux runs.

This does not cover a TA that gives its own secrets away, nor what is listed below as trusted or not promised.

## To prove

1. **Threads:** the rules above, for any order of events on any number of cores.
2. **Isolation:** no TA, service or caller from Linux reaches secure memory that it does not own. No usable old translation remains after memory changes hands.
   Secure memory is cleared before its next owner can read it.
3. **Sessions:** no use after close, also for suspended threads.
4. **Hostile input:** control data is copied once into private memory, then checked and used. Payload may change under us, and is only ever treated as
   bytes. No input makes the kernel panic, also when memory runs out. Valid requests succeed when resources suffice.
5. **Loading:** the code that runs is exactly the bytes that the verifier accepted, under the UUID that was signed. Bytes are copied before they are checked.
   No page is both writable and executable.
6. **Faults:** a TA that crashes ends alone, and everything it held is released.
7. **Services:** the kernel tells an instance the true caller, and connects it to no other TA.

**Trusted:** the models of the MMU, TLB, caches and exceptions; the assembly around the verified parts; the verifier's crypto; reads of shared memory by a
primitive that may return anything; Verus, Z3 and rustc; TF-A; that TrustZone's memory filter keeps other bus masters out of secure memory.
[TRUSTED.md](TRUSTED.md) lists what applies to the code so far.

**Not promised:** availability; side channels; faults injected into hardware; correctness of the crypto and of the ELF loader; protection of stored data against
being deleted or replaced by an older version, since there is no RPMB; the claimed Linux user of a session, which only Linux vouches for.

## Stages

**One core first, but a model for many.** Until stage 3 only one core at a time is in the kernel, but any core may call. The proofs treat several from the beginning.

| | Stage | Done when |
|---|---|---|
| **P** | Thread proof, beside stage 0 | A small model proves: call, suspend, close at the same time, competing resumes on two cores, clean-up, reuse of the slot |
| **0** | Boot | TF-A starts Verusty as BL32, gets its entry points, and Linux still boots |
| **1** | Probe | The unmodified `optee` driver initialises, also a second time. That already includes opening a session that we refuse, and an empty cache of shared memory. Memory can be registered and released |
| **2** | First TA | A `libteec` client calls a built-in TA that runs unprivileged. It is interrupted and resumed. The cost of a round trip to a second address space is measured |
| | **Estimate again** | |
| **3b** | FF-A, alone | Verusty is the partition manager itself. The same client works through the driver's FF-A side with TF-A (`SPMC_AT_EL=1`): direct calls, sharing in fragments, resuming |
| **3a** | FF-A, as a partition | The same client works with Verusty as a partition under a manager at S-EL2: Hafnium, and Verusium when it is ready. Comes after 3b, at a time still to be chosen. No later stage waits for it |
| **4** | Core | Several cores and TAs at once, dynamic memory, isolation proven, tests that remap memory across cores |
| **5** | Loading | The verifier works. Test TAs, recompiled, load through `tee-supplicant`. Goal: 1005, 1007-1010, 1012, 1016-1018, 1021, 1026, 1032, 1034, 1040, 1043, 5006 and the 17 arithmetic cases |
| **6** | Keys | The service with the first set of algorithms, then the others. Goal: 1004, 1006, 1011, 1013, and the 4000 series as far as the algorithms allow |
| **7** | Storage | In the same service. Goal: 8002 and 22 of the 23 cases of the 6000 series. 6024 needs RPMB |
| **8** | Wider | Sockets, PKCS#11, the mbedTLS cases, Base FVP, RF-A in place of TF-A's BL31 |
| **S** | Security proof, beside the others. No stage waits for it | A small model with owners, saved registers, memory contents and what each party sees proves integrity, then confidentiality. Once the kernel works, its code is proven to follow the model |

The case lists are goals from reading the tests [S], to be confirmed at each stage.

**Effort.** The first estimate covered only the part up to the first TA, in elapsed hours of Claude sessions, without human reviews [E]:

| P | 0 | 1 | 2 | Sum |
|---|---|---|---|---|
| 4-15 | 2-6 | 4-12 | 10-30 | **20-63** |

The first version gave 75 to 270 hours for everything. **That was too low, and is withdrawn.** It extrapolated from `verus-kernel`, which has one core, fixed page
tables and almost no other software around it. It also left out most of the code outside the kernel. OP-TEE has about 5,700 lines for the crypto layer without the
algorithms, 4,200 for storage without RPMB, and 4,000 for the ELF loader [M]. One reviewer guesses 200 to 600 hours for everything. The other sees no
basis for any number.

**What it took** [M], elapsed, with proofs, tests and reviews by agents: P and 0 about 4 hours, stage 1 about 5 and a half, stage 2 about 8. Together **about 18**, a little below the estimate.
Stage 3b took **about 10**, in the middle of its new estimate of 6 to 15.

**New estimate for the rest** [E], made after stage 2, also in elapsed hours and without human reviews:

| 3b | 3a | 4 | 5 | 6 | 7 | Sum |
|---|---|---|---|---|---|---|
| 6-15 | 4-12 | 8-25 | 10-30 | 15-45 | 6-20 | **49-147** |

It is a judgement from three data points, and less certain the later the stage. So far nearly all work was in our own small kernel. Stages 5 to 7 need much more code around it: the libraries for TAs, a loader, crypto, storage.
The first number to check it against was that of 3b, and it fits. Stage 8 and the security proof (S) are not estimated.

**SMC first,** since the tested QEMU stack uses it and only BL32 changes. **FF-A next,** so that the core's memory interface has two users early.
Without a hypervisor in the secure world (3b), Verusty must then be the partition manager (SPMC) itself: discovery, message buffers, sharing with descriptors in
fragments, direct messages. OP-TEE's file for it has 3,200 lines, against 700 for SMC. We leave out secure partitions, guests, notifications and lending at first.
RF-A has no dispatcher for OP-TEE, only FF-A [S].

**Both ways of FF-A, 3b first.** Verusium is our planned partition manager for S-EL2, a separate project that is to take the place of Hafnium. 3b needs no other new project, and also serves chips without S-EL2. So that 3a can be added without a second design, 3b keeps to these rules:

1. **Two parts with one interface between them.** The *endpoint* handles the messages of the driver and calls the core. The *manager* does discovery, message buffers, and the
   record of who shares what. In 3a the manager is another program, and only the endpoint stays.
2. **Shared memory comes to the endpoint as a handle and a list of pages,** with access rights and a mark, normal or secure. It does not ask where the list comes
   from: from our manager, or from the answer to a retrieve request. Under a manager at S-EL2 the addresses are not physical ones, so no theorem of the endpoint
   says "physical". Pages stay reachable with the same rights and mark until the endpoint gives them back. Before that it unmaps them and finishes its TLB
   invalidation, and afterwards it does not touch them. Their content may change at any time, and two handles may overlap.
3. **What we assume about the manager is one named specification,** not spread over the theorems. In 3b we prove it for our manager. In 3a it is trusted, until
   Verusium proves the same statement.
   One part of it is known not to hold for Hafnium: if the list of pages breaks off in the middle, Hafnium counts the memory as ours all the same [S]. 3a has to ask again until the list is complete, or the interface gets a third state.
4. **What the platform decides stays outside the core and the endpoint:** load address, secure ranges, how we start and return, the number of the core, and the interrupt controller.

## Tests

The layers follow RF-A, which has unit tests on the host with a fake platform, and a test framework with one half in each world.

1. **Proofs**, with no `assume` or `admit` in the core, and mutation tests that plant bugs.
2. **Host tests** of the core and adapter, with a fake platform.
3. **Two-world tests:** a small normal-world program sends malformed and racing calls that Linux's driver never would.
4. **xtest**, with a list of cases expected to pass at each stage. Every case is passed, failed, or not supported, down to skipped subcases.
5. **Reviews** by codex and agy: specifications, trusted parts, and agreement with the driver and TF-A.

## Main risks

| Risk | Answer |
|---|---|
| The concurrency model turns out wrong late | Stage P, before stage 1 |
| TLB and memory ordering: the proofs trust a model that is wrong | Small model, compared with the Arm manual; tests on FVP. QEMU hides such bugs |
| Proofs become slow or unstable | Small modules, a time limit for each in CI |
| One service per TA is too slow or too large | Measure the round trip at stage 2, and the whole at stage 6 against OP-TEE |
| Time goes into other software, not into Verusty | A small normal-world program instead of Linux for daily work, booting in seconds; the full stack at the end of a stage. Pinned images of everything else, rebuilt only on purpose |
| Work outside the kernel grows without notice | Count it for each stage, apart from verified code |
| OP-TEE's interface moves | Pin versions; update on purpose |

## Platforms

- **QEMU:** ready. OP-TEE's stack builds from master. Signing TAs needs a Python that has the module `cryptography`.
- **FVP:** `FVP_Base_RevC-2xAEMvA` 11.28.23 starts. With glibc 2.41 it needs `GLIBC_TUNABLES=glibc.rtld.execstack=2`. OP-TEE has not been booted on it yet.

## Next

Stages P, 0 and 1 are done, on QEMU. P and 0 together took about 4 hours [M], where we had estimated 6 to 21. Stage 1 took about 5 and a half [M], against 4 to 12.
Stage 2 is done too, on QEMU, in about 8 hours [M], against 10 to 30. Its limits are in [TA.md](TA.md): one built-in TA, 16 sessions, and a table of registrations that a client can fill.
Stage 3b is done too, on QEMU, in about 10 hours [M], against 6 to 15. The same image works by SMC and by FF-A. [FFA.md](FFA.md) has the design, the theorems and the limits.
Next is stage 3a, with Hafnium.

**Still to decide:** a call that is open during a kexec stays for ever, by both ways. By FF-A we could end it when the new kernel asks for the version. By SMC there is no sign of a new kernel.
