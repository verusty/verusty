# FF-A: Verusty as the partition manager at S-EL1

Linux's `optee` driver can reach us in two ways: by OP-TEE's own SMCs ([ADAPTER.md](ADAPTER.md)), or by FF-A, Arm's standard for messages and shared memory between the worlds.
With FF-A, a dispatcher in TF-A (`SPD=spmd`) passes calls on to a *manager* (SPMC). Here the manager is a part of Verusty, at S-EL1. This page describes what exists since stage 3b.

Marks: **[C]** `scripts/check.sh` tests it each time; **[T]** tried by hand and not repeated; **[S]** only read in the sources of Linux 7.3, TF-A 2.14, OP-TEE or Hafnium. What is proven is in section 8. All numbers of registers are in `crates/manager/src/abi.rs`.

## 1. The parts

- **Endpoint** (`crates/adapter`, verified): messages of the driver, calls, resuming. For FF-A it has `promise.rs`, `lend.rs`, `ffa.rs`, and for proofs `room.rs` and `held.rs`.
- **Manager** (`crates/manager`, verified): version, discovery, buffers, shares, fragments. `table.rs` says what each call does, and `Spmc::call` in `spmc.rs` is proven to do it. `shares.rs` has the memory, `descriptor.rs` the lists of Linux, `handle.rs` the handles.
- **Interface** between them: the trait `Manager`.
- **Image** (not verified): a second way in and out, the loop `ffa_loop` in `entry.S` and `ffa_call` in `main.rs`, and `ffa.rs` for the start. See [BOOT.md](BOOT.md).

`space` and `calls` did not change, and `core` only in some proofs. **One image serves both ways** [C]. At boot it asks TF-A for `FFA_VERSION`: without `spmd` the answer is -1 [C]. With FF-A we leave out the node `/firmware/optee` [C], or Linux would log a failed probe: under `spmd` TF-A itself refuses OP-TEE's SMCs [T].

## 2. The sequence

**Start.** We register the entry for other cores and end with `FFA_MSG_WAIT`. If the registration fails the boot stops with a message [C], since other cores would then start at our first instruction [S]. There is no table of entries: **each message arrives behind our own `smc`**, in x0 to x7, so each core runs a loop [C].

| Linux calls, in this order | Who answers | Answer |
|---|---|---|
| `VERSION` | manager, asked by TF-A in a framework message | 1.1, **whatever was asked** |
| `ID_GET`, `SPM_ID_GET` | TF-A | Linux is 0, the manager 0x8000 |
| `FEATURES` | manager | yes for the calls in this table, no for all else |
| `RXTX_MAP` (64 bit), `RXTX_UNMAP` | manager | two different pages of normal memory, one pair |
| `PARTITION_INFO_GET`: count, then list; `RX_RELEASE` | manager | one partition, 0x8001, with OP-TEE's UUID |
| `MSG_SEND_DIRECT_REQ` (32 bit) to 0x8001 | endpoint | `DIRECT_RESP`, results in w3 to w7 |
| `MEM_SHARE` (64 bit), `MEM_FRAG_TX` | manager | `SUCCESS` with a handle, or `MEM_FRAG_RX` with the bytes so far |
| `MEM_RECLAIM` | manager | `SUCCESS`, or `DENIED` while a call uses the memory |

This is all that Linux uses [T]. Without notifications it says so once and goes on. All other calls get `NOT_SUPPORTED` [C]. Every register that has only one sensible value is checked, or the call gets `INVALID_PARAMETERS` [C].

**Why always 1.1.** TF-A stores our answer as our version. A refusal, -1, counts as newer than 1.2, and from then on TF-A hands our x8 to x17 to Linux [T]. So we never refuse. Apart from that, the loop clears x8 to x17 before each `smc` [T], and every answer has a 32-bit number, since Linux expects that and TF-A would touch x8 to x17 otherwise [T].

**`VERSION` is also a new start of Linux.** A kernel that starts after a crash finds the buffers of the old one mapped, and Linux's FF-A driver would give up [S]. So this message forgets the buffers and an unfinished share. Finished shares and calls stay [C].
**A suspended call of the old kernel stays too,** since nobody brings its ticket back: with its thread, its memory, and the TA that it is in. After a **kexec** the calls of the new kernel would then wait for ever. So all clients have to end before it. In the one try with a client in a call, Linux did not even get through its own shutdown [T]. If all have ended, the new kernel can use the TA, and has all places of the table [C]. By SMC calls stay in the same way, see [ADAPTER.md](ADAPTER.md). By FF-A we could end such calls here. We do not yet.

**Messages of TF-A** count only from source 0xffff, which TF-A refuses from Linux [S]. One says that a core goes off [C]. With any other answer than the one in `abi.rs`, TF-A can stop the machine [T].

## 3. OP-TEE's messages

| w3 | Meaning and arguments | Answer in w3 to w7 |
|---|---|---|
| 0, 1 | Version of the interface; of the OS | 1, 0; ours |
| 2 | Capabilities | 0; 4 parameters in an RPC; 1, "a message may start inside a page"; 0 |
| 3 | Unregister handle w4, w5 | 0, or -4 while a call uses it. Nothing else to do |
| 0x80000000 | Call: message at byte w6 of handle w4, w5 | 0; w4 = 0 done, 1 RPC, 2 interrupted; w7 ticket. No free thread: 0xffff000d, and Linux waits and tries again |
| 0x80000001 | Resume ticket w7 | the same |
| other, or a bad ticket or message | | 0xffff0006, bad parameters |

A memory parameter names a handle, an offset of 48 bits, and a second offset inside the first page, which we add. A handle of all ones is NULL. A handle that we do not get gives the client "out of memory". Nothing is named by address, and messages to register memory are refused.

## 4. The manager

**One share is in the making at a time,** since Linux holds a mutex over all its fragments [S]. If Linux gives up it tells nobody, so a new share, `VERSION`, or unmapping the buffers drops an unfinished one. So does any mistake in a fragment, but not a fragment with a wrong handle [C]. Each fragment is copied once, and only the copy counts. We accept the one layout that Linux writes at 1.1 [C]. A fragment has to be full (4096 bytes) or the last one, as Linux sends them. So a list of one range always comes in one piece.

**Handles that need no record.** By SMC a client can fill the table of registrations, and then the driver cannot register its own messages. FF-A has the same problem, as the driver shares messages exactly like buffers of clients [T]. But here *we* choose the handle. For one range of at most 1024 pages it says it all:

| Bit 63 | 62 | 61 to 46 | 45 to 36 | 35 to 0 |
|---|---|---|---|---|
| 0, as FF-A asks | 1 | a counter | pages less 1 | number of the first page |

Nothing is stored, so **such a share always succeeds, whatever a client has done** [C], and the driver's messages are single pages. The counter is there because Linux refuses two equal handles [S].
The price: such a handle works before it was given and after it was taken back, and `MEM_RECLAIM` succeeds for all of them that are not in use. This gives no new power to a Linux that is alone in the normal world, as by SMC it can also name any page. It would be wrong under a hypervisor that checks shares, see section 9.

Other shares go into a table: 216 of them, 16384 pages (64 MB) together. Their handles have bits 63 and 62 clear, a counter of 52 bits, and the place in the table plus one in the lowest 10 bits, so none comes twice.
The pages of a share lie in one piece of the table. After many shares of different sizes a large one can fail although there are enough pages in all. A client can still fill this table. Others then cannot share scattered buffers, but their sessions and calls go on [C].

**`arm-ffa` 0.6.0 does not decode descriptors for us.** It takes only the access descriptors of version 1.2, and wants the whole list in one buffer [S]. Our own parser compares ten words. The numbers are our own as well, since the verified crates use no other crate for them, and `nwtest` has to notice a wrong one.

## 5. The interface, and what we assume about a manager

- `retrieve(handle)` gives the number of pages, if we may write, and if they are secure; or nothing. The endpoint gives back at once what is secure or read-only.
- `more(handle, buffer)` gives the next ranges, or gives up. Only forwards, and only one list is open at a time. Our manager never gives up.
- `relinquish(handle)` gives the memory back, only after its list was read to the end.

**The promise** is one definition, `keeps_promise`: whatever else happens to the manager, the endpoint keeps what it has, the same pages with the same rights and mark, until it gives it back. It does not promise that content stays, that two handles are apart, or what an address means outside. For our manager every step is proven to keep it, and so are the contracts of the three functions.

**Stage 3a** can use the same three functions: a retrieve request, its fragments, and `FFA_MEM_RELINQUISH`. Hafnium demands the order above [S]. For such a manager all of this is assumed, and not proven: `keeps_promise`, and what the contracts of `retrieve`, `more` and `relinquish` say, also that `relinquish` does not fail.
**One of these is not true of Hafnium.** If `more` gives up, our contract says that the endpoint has nothing. Hafnium can answer a request for the next fragment with an error, also with "busy". It still counts the share as retrieved then, and refuses both to relinquish it and Linux's reclaim until the list was read to its end [S]. So 3a has to ask again until the list is complete, or the trait gets a third state: retrieved, but not readable.

## 6. Shared memory during a call

An FF-A message is three steps under one hold of the lock:

1. **Adopt.** The endpoint retrieves the memory of the message and of its parameters, if it does not have it yet, checks each page against its own map, and registers it as if Linux had done so by SMC, with the handle as the cookie.
2. **The step of stage 2, unchanged:** `Adapter::enter` with the handle as the cookie, or `Adapter::trap`.
3. **Sweep.** If the call is over: each registration that no call uses is ended, then relinquished.

So all proofs of stage 2 hold for the middle.

- **Two copies.** Step 1 needs the names before step 2 copies the message. It reads the message once more, only to know what to ask for. Step 2 decides from its own copy alone. If Linux changes the message in between, the call fails, or a share stays with us until some call ends [C].
- **Order.** Before sweep, the step has unmapped the buffers, finished the TLB flush, and closed the window. A page can stay mapped if another call names it by another handle.
- **Two handles for one page** are two shares. A call with the second one waits while the first is in the TA, as any other call does, and then succeeds. Each handle goes back when its own call is over [C].
- **Room.** The endpoint holds memory only for open calls: up to 16384 pages for all, with 40 places kept for single pages, for 8 threads with a message and 4 parameters each. By SMC these are now 40 as well, not 32.
- **Reclaim** during a call gets `DENIED` [C]. Linux's driver reclaims only after the call. If refused, it frees the pages all the same [S].

**What adopt costs.** It copies the lists with interrupts masked and the lock held. Counted in QEMU, as in [TA.md](TA.md), section 7, for a call with four buffers in single pages [T]:

| Pages in all | Instructions from the message to the first of S-EL0, release | Debug |
|---|---|---|
| 4 | 46,000 | 249,000 |
| 1024 | 116,000 | 908,000 |
| 4096 | 314,000 | 2,819,000 |
| 8192 | 577,000 | 5,369,000 |
| 16380 | 1,103,000 | 10,464,000 |

That is about 65 for each page. The test that counts was a copy of one of `nwtest`, and is not in the repository.

From the last resume to the end, with the sweep, it is 34,000 whatever the size. To share these pages takes longer, but that is one step for each fragment of 256 ranges, and between them interrupts are open.
Four buffers of 4095 neighbours each cost as much, since the table has single pages and each is checked. **These are numbers of instructions and no times.** Linux gets its interrupts later by this much only if a client asks for it, and one that shares 64 MB does. If hardware shows that it is too long, adopt can be split, as the manager gives the list in parts anyway.

## 7. Interrupts and registers

While S-EL0 runs, an interrupt of Linux reaches S-EL1 as FIQ, as before [C]. We answer with w4 = 2 and a ticket, as OP-TEE does. A secure interrupt while Linux runs comes as the message `INTERRUPT`: the image calls `report_interrupt`, which takes it from the GIC, and the answer is `NORMAL_WORLD_RESUME` [T].
TF-A keeps the general registers and those of EL1 for each world, but **not** the floating-point and SVE registers, FPCR, FPSR, ZCR_EL1 and PMUSERENR_EL0 [S]. `user.rs` goes on to save and clear them [C].

## 8. The theorems

In `crates/manager/src`, `theorems.rs` if no other file is named. `scripts/verify.sh` checks that all of them are there and proven.

| Name | In plain words | What it does not say |
|---|---|---|
| `handle_says_it_all` | A handle of one range gives back exactly that range, and is never 0 or NULL. In `handle.rs` | That we ever gave it |
| `shares_differ` | Two of them differ if they are less than 65536 shares apart. In `handle.rs` | That the memory differs |
| `listed_share_is_what_was_sent` | A share in the table has the pages of the ranges in our copies, in order, and only after the last fragment. In `shares.rs`, as `what_can_be_retrieved` and `empty_table_has_room` | That Linux meant these |
| `one_range_always_succeeds` | A call with a well-formed share of one range, up to 1024 pages, gets a handle for just these pages, in every state, and uses no place in the table | Several ranges |
| `two_shares_get_two_handles` | Two calls that share get two handles, also for the same pages. The contract of `Spmc::call` counts: only a share moves the counters, by one | Shares of one range that are 65536 or more apart |
| `good_share_succeeds` | Calls that bring any other well-formed share, in fragments, succeed as well, if the table has room: fewer than 216 shares, and enough pages in one piece. An empty table has it, `empty_table_has_room` | That nothing else comes between the fragments and ends the share |
| `what_can_be_retrieved` | A finished share of the table, or any range up to 1024 pages. The endpoint uses only normal memory of it | That Linux has shared the range |
| `manager_keeps_its_promise` | No step of Linux changes what the endpoint has. Reclaim of it is refused | That content stays |
| `endpoint_keeps_the_book` | And no message changes the buffers of Linux, or what it has shared, finished or not | |
| `idle_holds_nothing` | After the end of a call the endpoint has only memory that an open call uses. `end_leaves_nothing_idle` and `last_stop_leaves_nothing_idle` say when that is | Suspended calls |
| `mapped_is_held` | Between two steps, so also when memory goes back, each page of Linux that a space still maps belongs to a share that a call uses | That the hardware obeys |
| `message_has_room` | A message in a page of its own is never refused for lack of room. It needs a free thread | |
| `parameter_has_room` | A parameter that names a share which Linux has gets into the step with all pages of that share, or there is no room for so many. For a single page there always is | Large parameters: waiting calls can hold all 64 MB. A message that Linux changes between our two copies |
| `answer_says_only_this` | All eight registers are those of one `Answer`. The manager writes nothing to Linux but 24 constant bytes | Timing |
| `stop_says_only_this` | The same when S-EL0 stops: one of the answers of a call, or nothing | Timing |
| `refusal_keeps_all` | An error of the manager changes nothing, but an unfinished share may be gone | |
| `refused_call_changes_no_call` | A message that the endpoint refuses, busy or bad, changes no call and no session, and writes nothing | |

**From [ADAPTER.md](ADAPTER.md):** what is said about steps (`one_way_out` and its kin, `reply_arrives`, `only_its_message_is_written`, ...) holds for the middle step of section 6. What is said about cookies and registering is for the way by SMC only. [TA.md](TA.md) and [THREADS.md](THREADS.md) hold for both.
**Not proven:** that `table.rs` and `abi.rs` say what FF-A, TF-A and Linux mean. The tests compare them with the real ones.
**Still trusted:** TF-A, the loop in `entry.S` with its clearing of x8 to x17, `Glue` and `Hardware`, the saving of registers, the device tree, the manifest, and Verus.

## 9. Limits, and what we ask of TF-A

- **Linux alone in the normal world,** at EL1, or at EL2 in the default mode [C]. Not `kvm-arm.mode=protected`: there a hypervisor asks for `MEM_RETRIEVE_REQ` before each reclaim [S], and it needs a record of each share. The handles of section 4 have to go before that is supported.
- **Suspend with power-down:** nobody tells us [S], so we cannot clean TLB and instruction cache afterwards as in [BOOT.md](BOOT.md). We rely on the processor or TF-A for that. QEMU cannot show it.
- **Not to the letter of FF-A:** `RX_RELEASE` always succeeds, a list may be asked for again before it, and see `MEM_RECLAIM` in section 4.
- **TF-A** needs `SPD=spmd`, `SPMD_SPM_AT_SEL2=0`, `ENABLE_SVE_FOR_SWD=1`, the device tree in x2 (`SPMC_OPTEE=1` on QEMU), and our manifest, which says version 1.1 and our true size, 15 MB [C]. A manifest with version 1.0 is not noticed, see [BOOT.md](BOOT.md).

## 10. How it is tested

[TESTING.md](TESTING.md) describes the programs. `scripts/check.sh` runs all of this in debug and release builds, but for the client on one core and with Linux at EL2, which run in release only there. In debug they were tried once and pass as well.

| What | Where |
|---|---|
| Manager against a second model, written from this page: 60000 random calls of `Spmc`, 48000 random steps of the shares, descriptors recorded from Linux, each bit of them flipped, all lengths, a full table, all 256 places of the endpoint, the counter from its end to its start | Host tests of `crates/manager` |
| `VERSION` with other versions, and then the calls of 1.2; map, `VERSION`, map; a fragment, `VERSION`, the next fragment | `ffa_version`, `ffa_buffers`, `ffa_version_is_a_new_start` |
| Buffers: calls before `RXTX_MAP`, mapped twice, secure, not aligned, unmapped during a share | `ffa_buffers`, `ffa_bad_registers` |
| Descriptors: each field and each register wrong once, all lengths, sums that overflow, ranges outside normal memory or in ours; changed by the second core while we copy | `ffa_bad_descriptors`, `ffa_bad_ranges`, `ffa_every_length`, `ffa_every_bit_of_a_descriptor`, `ffa_share_race` |
| Fragments: short, not full, wrong handle, from two cores, another share or a message in between | `ffa_fragments` |
| Handles: made up, bits flipped, taken back twice, during a suspended call, a full table and then calls that have to succeed, two for one page | `ffa_handles`, `ffa_reclaim_during_a_call`, `ffa_full_table`, `ffa_two_handles_for_one_page` |
| Large calls that wait, then a small message of somebody else, which has to pass | `ffa_large_calls_wait` |
| The second core: a call there with all registers checked, system instructions of a TA there, and a core that goes off while a call that began there is open. Another core ends it | `interrupted_call_on_the_second_core`, `system_instructions_on_the_second_core`, `core_off_during_a_call` |
| Messages: wrong source and destination, framework bits from Linux, every number of FF-A, old tickets, handles that change during the call. After each call x8 to x30 and the vector registers are as before | `ffa_messages`, `ffa_unknown_functions`, `forged_tickets`, `race_parameters`, and all others |
| Linux: all 26 cases of the client on one and two cores and at EL2, 260 rounds of unbind and bind, a core off and on, reboot, a kexec after the clients have ended. `many_small_buffers` cannot pass by SMC | `run-qemu.py --ffa` |
| A manifest that is too small stops the boot with a message | `run-qemu.py --ffa --small-manifest` |

**Control:** 38 of the 55 tests of `nwtest` and 16 cases of the client also run with OP-TEE as manager. They passed on the state that this page describes, but `check.sh` does not repeat them.

**Planted bugs,** one at a time in a copy, in a release build. "Linux" is the client on two cores, `--power-cycle` and `--rebind`, all by FF-A. They were run only if `nwtest` had passed.

| Bug | Noticed by |
|---|---|
| Head: the last word is not compared | The proof, and `ffa_bad_descriptors` |
| Handle: the number of pages read with 9 bits, not 10 | The proof, and `bad_parameters_for_a_ta` |
| Reclaim of memory that a call uses | The proof, and `ffa_reclaim_during_a_call` |
| No sweep after a message | The proof, and `ffa_buffers` |
| No sweep after the last stop | The proof, and `ffa_reclaim_during_a_call` |
| Memory given back before the step, so before the flush | The proof, and `ffa_reclaim_during_a_call` |
| Memory given back although another call uses it | The proof, and `ffa_two_handles_for_one_page` |
| A share of one range refused for lack of memory, or its counter left out of the handle | The proof, and the host tests |
| Parameters not adopted, or only the first three; the size taken for the handle; only the first 20 words of the message copied to find the handles | The proof. The host tests notice the first and the third, not the other two |
| Unregister (message 3) says "free" for memory in use, or "in use" for free memory | The proof, the host tests, and `ffa_reclaim_during_a_call` or `ffa_messages` |
| Registers of Linux not restored | `ffa_buffers` |
| The same only on the second core | `interrupted_call_on_the_second_core` |
| `MDSCR_EL1`, `CNTKCTL_EL1` or `TPIDRRO_EL0` with another value on the second core | The check of that core when it starts, so `ffa_fragments`. Without this check `system_instructions_on_the_second_core`, tried for the first two |
| The last word of a page of data of the TA not copied | `ffa_buffers`: the TA finds it |
| Lock held while S-EL0 runs | `race_two_clients` |
| Another core does not turn on its window | `ffa_fragments` |
| Stack not set anew for each message | `ffa_bad_ranges` |
| The kernel is told SMC although it is FF-A | `ffa_buffers` |
| `/firmware/optee` left in | `run-qemu.py --ffa`, which looks for the failed probe since this was tried. `nwtest` does not notice |
| **The glue does not flush a space, or not the window** | **Nothing** on QEMU, as by SMC, see [TA.md](TA.md), section 10. That the verified code asks for the flush is proven |
| **x8 to x17 not cleared** | **Nothing.** TF-A does not hand them on at version 1.1. Only a debugger shows it [T] |
| **A secure interrupt not taken from the GIC** | **Nothing,** as we enable none. By hand it was tried once with one that the image raised itself |
| **The number that TF-A gives us is not checked** | **Nothing,** as TF-A gives the right one. By hand a manifest with another number stopped the boot |

Before the parts were joined, 54 more in the verified crates were tried against the proofs, and 18 against `nwtest` and Linux. All were noticed.
**Left out on the second core,** `start_core` in `user.rs` changes nothing on QEMU, where all cores are the same: it only refuses a core with registers that we do not keep.

**Not tested:** real hardware, more than two cores, a TF-A with another version of FF-A, a missing device tree, a suspend with power-down, a kexec while calls are open (tried once by hand, see section 2), `kvm-arm.mode=protected`, a table with 2^52 handles given.
