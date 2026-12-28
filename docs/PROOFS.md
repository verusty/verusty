# What is proven: an introduction

A guided tour of the proofs, for readers who know Rust but not Verus. It goes through `crates/core` slowly, and then shows what the others add: [`space` and `calls`](#what-a-ta-can-reach) for trusted applications (TAs), [`adapter`](#what-linux-sends) for Linux, and [`manager`](#shared-memory-by-ff-a) for FF-A.
[THREADS.md](THREADS.md), [TA.md](TA.md), [ADAPTER.md](ADAPTER.md) and [FFA.md](FFA.md) describe the designs and list the theorems. [TRUSTED.md](TRUSTED.md) lists what the proofs take for granted. In doubt, the source decides.

In short: **the code that keeps track of calls does only what a model allows, and in that model nothing is released while a call holds it, whatever Linux
does and in whatever order. A TA reaches only its own memory and what a call shares with it. The code that answers Linux touches only normal memory, writes only its answer, and gives memory back only when no call holds it.** All this rests on the assumptions in TRUSTED.md.

**This is one part of a TEE, not a verified TEE.** There is one built-in TA for tests, with a service that will later hold keys. No other TA can be loaded, and there is no crypto and no storage. That a TA can keep a secret is
a [goal](SCOPE.md#security-goal), and not proven as a whole.

## The problem

A call from Linux into a TA can stop in the middle: because an interrupt for Linux arrives, or because the TA needs something from Linux, such as a file. Linux resumes
it later. Meanwhile it may do anything else, and it may be hostile:

- resume the call on another core, twice at once, or never
- close the session that the call uses, or take back memory that it reads
- start new calls until every slot is taken

A mistake here can become a use after free in the kernel of the secure world.

Some words that we need:

- A **thread** is a call that has begun and is not complete. It occupies one of a fixed number of **slots**.
- A **ticket** is the number that Linux gets when a thread stops, and with which it resumes the thread.
- An **object** is a session, a TA in memory, or registered memory: memory of Linux that TAs may use.
- A **handle** is the number by which Linux names an object.
- A **pin** records that a thread uses an object. The kernel has to ask for it first. We then say that the thread *holds* the object.

## Reading Verus

Verus checks Rust code against annotations, in a run of its own (`cargo verus`). An ordinary build ignores them, and Verus adds no checks to the binary.
The contract of a function has two parts: `requires`, what the caller must provide, and `ensures`, what then holds.

| Kind | Runs? | Purpose |
|---|---|---|
| `fn` | yes | Ordinary code. Verus proves that it meets its contract |
| `spec fn` | no | A mathematical definition |
| `proof fn` | no | A theorem: if `requires` holds, then `ensures` holds. The body is the proof |

- `old(self)` and `final(self)` are the state before and after a `&mut self` method. `self@` is the mathematical value that a structure stands for.
- `int`, `nat` and `Seq` are mathematical and unbounded.
- `a is Resume` says that the enum `a` has this variant, `a->Resume_ticket` is a field of that variant, and `-> (out: Out)` gives the result a name.
- `==>` is "implies", `&&&` and `|||` are "and" and "or" at the start of a line, `forall` and `exists` have their usual meaning.
- `#[trigger]` helps the prover to use a `forall`. It does not change the meaning.

To follow a claim, read its `requires` and `ensures`, and the definitions that they use. The bodies of proofs can be skipped, since Verus checks them.

Without being asked, Verus also proves for all `fn` that arithmetic does not overflow, that no index is out of bounds, and that loops end.

## How the proof is built

| Layer | File | Content |
|---|---|---|
| Model | [`model.rs`](../crates/core/src/model.rs) | What may happen. **Read this one** |
| Invariant | [`invariant.rs`](../crates/core/src/invariant.rs) | What is true in every state that can be reached |
| Theorems | [`theorems.rs`](../crates/core/src/theorems.rs) | What we want to be true. **Read the statements** |
| Runs | [`runs.rs`](../crates/core/src/runs.rs) | That the model can do its work |
| Code | [`thread.rs`](../crates/core/src/thread.rs) | What runs in the kernel |
| Trial | [`route.rs`](../crates/core/src/route.rs) | How the code can go under a lock on real cores |

**1. The model.** `State` holds cores, threads and objects: sessions, TA instances and registered memory. `step(s, e, out, z)` says whether event `e` in state `s` may be
answered with `out` and lead to state `z`. An `Execution` starts with everything free and takes any number of steps. One step is what one core does while it
holds a lock on the table. The boot image provides that lock, which is not verified. Nothing limits which core takes the next step, so **every interleaving is an execution**, on any number of cores.

**2. The theorems** hold for the model. Some speak about every state of an `Execution`. Others speak about one step from any state with the
invariant `inv`, and `reachable_states_are_sound` says that every state that can be reached has it.

**3. The code follows the model.** This is the contract of `Table::step`, the only public function that changes the table:

```rust
pub fn step(&mut self, e: Event) -> (out: Out)
    requires
        old(self).wf(),
    ensures
        final(self).wf(),
        step(old(self)@, e, out, final(self)@),
```

The `step` in the last line is that of the model. `wf` says that the table is sound. `Table::new` establishes it, for at most 1023 threads and 1023 objects, and each step keeps it. There is
no condition on `e`: **the code takes any event with any arguments.** `Table::new` also gives a state from which an `Execution` may start. So the steps of the code, one after the other,
are an `Execution`, and the theorems hold for them.

## One theorem, read slowly

Linux can call "resume" twice with the same ticket, on two cores at the same time. This says what happens then. We left out the
conditions that both cores exist and run nothing:

```rust
pub proof fn competing_resumes_have_one_winner(..)
    requires
        inv(s),
        a is Resume,
        b is Resume,
        a->Resume_ticket == b->Resume_ticket,
        s.ticket_fits(a->Resume_ticket),
        ..
        step(s, a, out_a, y),
        step(y, b, out_b, z),
    ensures
        out_a is Resumed,
        out_b is Refused,
        z == y,
```

In words: take any sound state, and two resumes `a` and `b` with one valid ticket. `a` leads from `s` to `y`, and `b` from there to `z`. Then `a` succeeds, `b` is refused,
and the refusal changes nothing. "At the same time" becomes "one after the other", since a core takes a step only while it holds the lock.

It says nothing about steps of other cores in between. `ticket_works_once` covers that for whole executions: if a ticket works twice, its slot was resumed at least 4,194,304
times from the first use on, that one included. That limit is real, and comes from the 32-bit register that carries the ticket.

## One run, step by step

Theorems of the form "nothing bad happens" would also hold for a system that refuses everything. So `runs.rs` proves that complete runs work. This is
`run_close_while_suspended`, after thread A has started on core 0 and has made a TA, a session and a piece of registered memory, which it holds:

| Core | Event | Answer |
|---|---|---|
| 0 | A stops for an interrupt | Suspended, with ticket *a* |
| 0 | Linux starts another call, thread B | Started |
| 0 | B unregisters the memory | Closing has begun. Nobody new gets in |
| 0 | B wants to release it | **Refused: in use.** A still needs it |
| 0 | B stops, to wait | Suspended, with ticket *b* |
| 1 | Linux resumes A with *a*, on the other core | Resumed. A still has its memory |
| 0 | Linux resumes with *a* again | **Refused: bad ticket** |
| 1 | A stops using the memory | Done, and B is the one to wake |
| 0 | Linux resumes B with *b* | Resumed |
| 0 | B releases the memory | Released. Only now may Linux have it back |
| 0 | B tries the old handle | **Refused: bad handle** |
| 0 | B ends | Its slot is free |

The other runs show a slot that is used again, a TA that crashes while another call waits for it, and a TA that ends with its last session.

## What the theorems give

The theorems behind each answer are listed in [THREADS.md](THREADS.md#the-theorems).

| Question | Answer |
|---|---|
| Can one thread run on two cores? | No |
| Can a resume go wrong? | Only a suspended thread is resumed, and it goes on with all that it held. Every other resume changes nothing |
| Can something be released while a thread holds it? | No, not even while the thread is suspended. It can be closed meanwhile, and a TA can crash while the thread is not inside it |
| Can something be released twice, or used after its release? | Each object is released at most once. An old handle is refused, until 4,194,304 objects were released at its place in the table |
| Can two threads be inside one TA? | No, also not while one of them is suspended |
| What does a crash of a TA do? | Its sessions lose it at once, and nobody enters it again. Its memory stays until the last user has left |
| Can Linux confuse it with strange arguments? | Every event gets an answer. A refused one changes nothing and states a true reason. An accepted one changes only its own core, one thread and one object; a crash also changes the sessions of the TA |
| Does anything leak? | A free slot holds nothing. An object that is being made or closed always has a thread that holds it, and a live TA has such a thread or a session. If Linux never resumes that thread, the object stays |
| Does it do anything useful? | Events that make sense are not refused, and four complete runs are proven to work |

## What a TA can reach

[`crates/space`](../crates/space/src) writes the page tables of TAs and hands out secure memory. [`crates/calls`](../crates/calls/src) decides who gets into the TA, and keeps its registers. Again there is a model, in
`world.rs` and `rules.rs`, and code that is proven to follow it. The model has a walk through the tables, and a TLB that may remember any old entry until it is flushed.

| Theorem | In words |
|---|---|
| `space_reaches_only_its_own` | A TA reaches its program, its own pages, and pages of Linux that are shared with it now. Nothing else, with whatever address it tries |
| `old_entries_are_gone` | That is also true for what the TLB still remembers, after any step |
| `cleared_when_freed` | A page that a TA loses is cleared in the same step |
| `registers_come_back` | A TA that was interrupted goes on with the registers with which it stopped |
| `one_way_out` | What Linux gets in registers and in its message is one function of a short list: interrupted, please wait, please wake, or the answer |

**The last one matters most for later.** To prove that no secret leaves, one has to know all the ways out. What a TA itself writes to shared memory is another way, and the TA's own affair.

[TA.md](TA.md#8-the-theorems) has the others, each with what it does *not* say.

## What Linux sends

[`crates/adapter`](../crates/adapter/src) answers the calls of Linux's driver. Its proof has the same form: a definition of what may happen, code that is proven to follow it, and theorems about the definition.

**The definition** is in [`step.rs`](../crates/adapter/src/step.rs), for the two ways into the kernel: `enters` for a call of Linux, and `trapped` for a TA that stops. Each says which new state, which answer, and which words
moved between us and Linux are allowed. The contracts of `Adapter::enter` and `Adapter::trap` promise it **for all registers, whatever the memory of Linux holds.** Messages that are not for a TA, such as registering memory, are defined by `does` in
[`outcome.rs`](../crates/adapter/src/outcome.rs).

**Linux can change its memory while we look at it.** So the function that reads promises nothing about what it returns, not even that two reads of one place agree. The adapter copies a message once, and decides from the copy.

**Three examples of what follows:**

| Theorem | In words |
|---|---|
| `only_normal_memory_is_touched` | Whatever address Linux passes, the kernel reads and writes no byte outside of normal memory for it |
| `only_the_answer_is_written` | For messages that are not for a TA: an accepted call writes three words, into its own message, at the end. A refused one writes nothing |
| `good_registration_succeeds` | A list of pages as the driver makes it is accepted, if there is room. Without this, a program that refuses everything would do |

**How it reaches memory.** The kernel sees memory of Linux only one page at a time, in a *window*. (Buffers for a TA are mapped in the TA during its call, not in the kernel.) Verified code writes the page table for it, and `window_reaches_only_what_is_shown` says, in a model of the processor's walk
through that table, that every address there leads to the page shown, or nowhere.

**Where the proof ends.** Rust code that is not verified copies the words and executes the instructions for the TLB. The traits `Glue` and `Hardware` state what it has to do, and we assume that it does.
For `Glue`, [`example.rs`](../crates/adapter/src/example.rs) is a verified implementation, with memory that can hold anything. It shows that the assumption does not contradict itself.

## Shared memory by FF-A

With Arm's FF-A, Linux does not name memory by address. It shares pages with a *partition manager*, gets a handle, and puts the handle into its messages. Without a hypervisor in the secure world Verusty is that manager itself, in [`crates/manager`](../crates/manager/src).

**The definition** is one table, `row_of` and `managed` in [`table.rs`](../crates/manager/src/table.rs): for each content of the registers, what happens and what the answer is. The contract of `Spmc::call` promises it for all registers.

**The old proofs stay.** A message by FF-A is three steps: get the memory that it names, the same step as by SMC, give back what no call uses. So everything said above about that step still holds, and only the first and the last part are new.

| Theorem | In words |
|---|---|
| `manager_keeps_its_promise` | Whatever Linux asks of the manager, the memory that a call uses stays with the call. To take it back is refused |
| `mapped_is_held` | Each page of Linux that a TA can reach belongs to a share that a call uses |
| `idle_holds_nothing` | After the end of a call we keep only memory that another open call uses |
| `one_range_always_succeeds` | The kind of share that Linux's driver needs for its own messages succeeds in every state, whatever a client has done |
| `answer_says_only_this` | All eight registers that Linux gets are those of one answer from a short list |

**What the manager promises to the rest** is one trait, `Manager` in [`promise.rs`](../crates/adapter/src/promise.rs). Later another program at S-EL2 can take its place. The trait is then what we assume about that program.

[FFA.md](FFA.md#8-the-theorems) has the others, each with what it does *not* say.

## What is not proven

- **That a TA can keep a secret.** Parts of it are proven, see above. The whole [security goal](SCOPE.md#security-goal) compares two executions with different secrets, and nobody has done that yet.
- **That anything ends.** Linux can leave a call suspended for ever. Its slot and all it holds are then lost until the next start, and whoever waits for them waits on. If it was inside the
  TA, nobody else gets in. Two calls do not wait for each other, since a call that waits holds nothing of the TA.
- **That the right process gets the answer.** Linux can resume a call that belongs to another of its processes. The call is safe, but Linux can deliver the result to anyone.
- **What is in memory.** The models know who may use a page and when it was cleared or filled, not what a TA writes there. Saved registers are in the model.
- **The way into and out of a TA.** The assembly that loads and saves registers is trusted, and so is the code that clears, copies and flushes.
- **Several real cores.** `route.rs` proves this for a small trial: two cores, two threads, and a lock that gives up when it is taken. The lock in the boot image is another one, from the crate `spin`, and is trusted.
- **The boot image.** `crates/image`, with the loop that receives messages by FF-A, is ordinary, tested code, and it has to keep the promises listed in [TRUSTED.md](TRUSTED.md). See [BOOT.md](BOOT.md) and [TESTING.md](TESTING.md).

[THREADS.md](THREADS.md#what-is-not-proven) has the details, and what must be done for real cores.

## Why believe the statements

Verus checks proofs, not whether the statements say the right thing. We did three things about that:

- **Independent reviews** by AI agents that had not written the code. For the core, one found that two calls could have been inside one TA, and that nothing said a
  suspended call is recorded with the reason that it stated. Both are fixed and are theorems now.
  For the adapter, one found that nothing kept the contract of `Glue` from contradicting itself, and that a new kernel after a kexec could be refused. Both are fixed.
  For TAs, one found seven statements that said too little. For example, a kernel that wiped the TA after each call would have met them all. All seven are stronger now.
  For FF-A, one planted four bugs that the proofs let pass: a manager that refuses every good share, one that gives a handle twice, and an endpoint that never fetches the memory of a parameter, or takes the wrong word for its handle. The tests noticed them all. Now the proofs refuse them too.
- **113 planted bugs in the core**, one at a time in a copy: in the code, in the model and in the trial with the lock. For example, a resume of a running thread, a forgotten pin, or
  a release while others use the object. Verification failed for each. This shows that contracts, invariant and theorems notice such mistakes, not that they notice all. The script for this is not in the repository yet.
- **Tests of the compiled code**, among them a million random hostile events for the core, and in QEMU 71 tests by SMC and 55 by FF-A that send malformed calls, some while a second core rewrites the message, and 25 and 26 cases of a client in Linux.

No human expert has reviewed the statements yet. If you read them and find one that says too little, please open an issue.

## Checking it yourself

    scripts/install-verus.sh     # once: the pinned Verus
    scripts/verify.sh            # three to four minutes, with about 4 GB of memory

The script first searches the source for ways around the proof, such as `assume`. It verifies the core together with `vstd`, and then all five crates twice with Verus' own ban on such escapes: for the host and
for the bare-metal target. Then it runs the tests. To see a proof fail, change a line in `thread.rs`, for instance let `Exit` ignore what the thread holds, and run it again.
