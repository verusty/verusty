# Adapter: between Linux and the TA

`crates/adapter` is verified, and decides all that Linux can influence. What a step does is one definition, `step::enters` for a yielding call of Linux and `step::trapped` for a stop of S-EL0, and the code is proven to do it. For a message that needs no TA, `enters` leads to `outcome::does`.
What a TA is, how it is entered and what it gets is in [TA.md](TA.md), and proven in `crates/calls` and `crates/space`. The adapter uses only their contracts.

Linux reaches us by SMC or, if TF-A has the dispatcher `spmd`, by FF-A. This page is about both, and speaks of SMC where it does not say otherwise. By FF-A the same steps are used, with other shares of memory around them, see "By FF-A" below. The manager of FF-A is `crates/manager`, see [FFA.md](FFA.md).
Its `Spmc` holds the adapter and is all that the image calls, for both ways.

## What Linux gets

**Fast calls,** exactly as in `smc::fast_answer`. All 32 bits of the function count, and of each register the low half. What has no meaning in w0 to w3 is 0.

| Function | Answer |
|---|---|
| Count, UID, revision | 13; OP-TEE's UID, since that names the interface; 2.0 |
| UUID and revision of the OS | A UUID of our own; 0.1, build 0 |
| Exchange capabilities | OK, `0x54`: `DYNAMIC_SHM`, `MEMREF_NULL` and `RPC_ARG`; 0; 4 RPC parameters. With any bit but 0 in w1: `ENOTAVAIL` |
| Disable, enable the cache of shared memory | `ENOTAVAIL`, which means empty; OK. We never cache, so there is no state |
| Thread count | OK, 8 |
| All others, also reserved memory, notifications, protected memory, guests | `0xffffffff`, unknown |

`RPC_ARG`: we accept a second message after the first, and need no RPC to get one. With it Linux registers the page for its messages, so each boot uses registration.
The driver does not say if that fails, see [BOOT.md](BOOT.md) for the test that notices.
`MEMREF_NULL`: a parameter without a buffer arrives at the TA as NULL.

**Yielding calls** end in one of these ways. w1 and w2 are always 0.

| w0 | w3 | |
|---|---|---|
| 0, OK | 0 | The answer is in the message |
| `0xffff0004` | Ticket | An interrupt of Linux stopped the call. Nothing was written. Resume it, on any core |
| `0xffff0005` | Ticket | An RPC. The second message says: command 4 with one value, 0 to wait or 1 to send, then the key, and no time limit. The key is the number of a thread and 1 |
| Another code | 0 | Refused: nothing was written, and nothing has changed |

| Function | Refused, and nothing written |
|---|---|
| `CALL_WITH_ARG`, `CALL_WITH_RPC_ARG` | `EBADADDR` if the address (w1, w2) is not the start of a page of normal memory |
| `CALL_WITH_REGD_ARG` | `EBADADDR` if no memory has this cookie (w1, w2), or the message at offset w3 is not aligned to 8, or its header does not fit |
| All three | `EBADADDR` with more than 127 parameters, or if the message, with the second one if there is one, does not fit into **one page** and the registration. `EBADCMD` for an unknown command. `EBUSY` if the number of the core is wrong. `ETHREAD_LIMIT` if all 8 threads have a call |
| `RETURN_FROM_RPC` | `ERESUME` if the ticket in w3 is not the one that was given last for a suspended call. All else that Linux brings is not looked at, so it cannot say how an RPC went |
| Others | `0xffffffff`. OP-TEE says `EBADCMD` here, against its own interface file |

Otherwise the message is taken. `message::request` says what it is, and for a TA `asks::asks` what it asks.

| Command | `ret` |
|---|---|
| Open session | `BAD_PARAMETERS` if the two parameters for the session are wrong, for more than 4 others, or for one with an unknown type. `ITEM_NOT_FOUND` for an unknown UUID. Else the TA answers |
| Invoke | `BAD_PARAMETERS` without such a session, for more than 4 parameters, or an unknown type. Else the TA answers |
| Close session | `ITEM_NOT_FOUND` without such a session, with parameters `BAD_PARAMETERS`. Else `SUCCESS`: a TA cannot refuse |
| Buffers of these | `BAD_PARAMETERS` for an unknown cookie, or an address without registration. `SECURITY` if the buffer is not inside of the registration. NULL is fine. The first parameter that is wrong decides |
| Cancel | `BAD_PARAMETERS`: no call can be cancelled yet |
| Register | `SUCCESS`; `BUSY` if another call uses memory with this cookie; `OUT_OF_MEMORY` if entries or pages run out; else `BAD_PARAMETERS`, see below |
| Unregister | `SUCCESS`; `BAD_PARAMETERS` for an unknown cookie, wrong parameters, or the memory in which this very message lies; `BUSY` if another call uses the memory |

**A limit:** Linux with pages of 64 KB can place a message across two of our pages, which we refuse.

**What is written:** a short answer is three words of the header: `ret`, `ret_origin` = TEE, and after an open `session` = 0. An answer that goes through `crates/calls` is one write from word 1 to the end of the message (`step::reply_words`). It has the reply, and in all other places what we copied when the call began.
So Linux may write to its message during the call, but the answer goes over it.

## The path of a call

The glue takes the lock for each step, with interrupts masked. `enter` and `trap` return `Next`: go to Linux with four words, or to S-EL0 with the frame. At S-EL0 the lock is free. `Glue` moves the bytes, with a `sync` before each action. That gets the window as well, so that the compiler finishes the tables first. For the proofs
`Glue::past` names all that was moved; the image does not define it.

**A new message,** `enter`:

1. Look at the registers. With `REGD_ARG` find the cookie and the place in the memory. Then `Table::step(Enter)`, and `Pin` for that memory.
2. `fetch`: open the window read-only, one copy of at most 28 words, the header and 6 parameters, close the window.
3. `read_message` decides, from the copy only.
4. **No TA:** act, answer with `put`, `Unpin`, `Exit`. Between two pages a `sync` separates closing from opening. The proof counts each write of the window's entry (`Window::changes`).
5. **A TA:** `read_asked` makes a `Request` for `crates/calls`: numbers of registrations instead of cookies, places inside of them, nothing of the format. `Pin` the memory of each parameter. The copy, the place of the message and these numbers stay in `Waiting`, one for each thread. Then `Tas::begin`.

**A resume,** `enter` with `RETURN_FROM_RPC`: `Table::step(Resume)` checks the ticket and gives the thread to this core. Then `Tas::go_on`. A ticket counts once, since the core gives a new number after each resume.

**S-EL0 stopped,** `trap`: the thread is the one that runs on this core. Then `Tas::trap`. The frame may hold anything.

**All three end in `leave`,** the one place where something of a call goes to Linux. It does what `Tas` says:

| `Todo` | |
|---|---|
| `Run` | Go to S-EL0, with the root of this space |
| `Interrupted` | `Suspend`, and return the ticket |
| `Wait`, `Wake` | Write the message of the RPC, `Suspend`, and return the ticket. Its room was checked in step 3. `CALL_WITH_ARG` has none, so such a call gets `NOT_SUPPORTED` instead of the TA |
| `Finish` | Write the answer, `Unpin` all, `Exit` |

**Between two steps** `between_steps` holds: each call in `Tas` has its thread, suspended or at S-EL0, exactly the memory of its message and parameters is pinned, and the window is closed. The longest step copies 33 pages of a list. If the glue panics, later calls hang.

## By FF-A

Linux registers nothing then. It gives memory to the manager, which gives us a *handle* for it, and messages name handles. So the registry holds what we have from the manager, with the handle in place of the cookie, and only for as long as a call uses it. The two messages to register and unregister get `BAD_PARAMETERS`.

| | What happens, all under one hold of the lock |
|---|---|
| `message` | `adopt` the share of the message. `look_ahead`: one copy, only to find the handles in it. `adopt` each of them. Then the step of a `CALL_WITH_REGD_ARG`, with **a second copy**, and only this one counts. If the call is over, `sweep` |
| `go_on` | The step of a `RETURN_FROM_RPC`. If the call is over, `sweep` |
| `stopped` | The step of `trap`. If the call is over, `sweep` |

- **`adopt`** does nothing if we have the share. Else it asks the manager (`retrieve`, `more`), copies the addresses and checks each as in the list of a registration. A share that we cannot use, or have no room for, goes back at once, and the step then finds no memory with this name.
- **`sweep`** ends each registration that no call uses, and only then gives it back (`relinquish`). It needs a thread for this, and the call that has just ended leaves one. The step before has taken the pages out of the space of the TA and flushed them.
- **Without a free thread** a message gets `ETHREAD_LIMIT` before anything is copied or taken.
- **If Linux changes the message between the two copies** and names another handle there, the step does not find it, and the client gets `OUT_OF_MEMORY`. That is its own doing.
- **Room:** a call has at most five shares, that of its message and one for each parameter. So 7 open calls have at most 35, and a message in one page always finds one of the 40 places that are kept for single pages.
- **The answer** is made of the four words by `tell`: 0, a kind (0 done, 1 RPC, 2 interrupted), and the ticket, or one of two codes, busy and bad parameters.

What the adapter believes of the manager is the trait `Manager`: what we have stays as it is until `relinquish`, and each function does what its contract says. Our own manager is proven to keep this.

## Registered memory

Linux chooses the cookie, the core the handle. An entry of `Registry` has the index of the core's object, and holds cookie, handle, offset, size, and the page addresses in secure memory.

- **Register:** `Create`, `reserve`, then `take_list` for each page of the list, `Publish`, `Unpin`. On failure `forget`, `Unpin` (which says `Last`), `Release`.
- **Room:** the pages of one registration lie in a row in one pool, in the first gap that is large enough. Many registrations and ends can leave gaps that are too small.
- **The page list** lies in normal memory. Each of its pages is copied once, as a whole, then checked. The size that Linux gave fixes the number of pages, so a list that runs in a circle ends
  as well, with pages that repeat. The last word, the address of the next page of the list, counts only if pages are missing.
- **Limits:** 256 registrations, of which 216 may have more than one page, and 16384 pages (64 MB) for all together. 40 entries and 40 more pages are kept for registrations of a single page. The driver registers the memory for its own messages like that of any client, a page at a time, and if it cannot, it loses sessions that it has to close.
  So a client with large buffers cannot take the last entry from it. One with many buffers of a single page can, see [TA.md](TA.md), section 6.
- **Refused:** cookie 0, the cookie of the memory in which the message lies, size 0, any page that is not normal memory or not aligned. One bad page refuses all.
- **Allowed:** the same memory in two registrations, or twice in one. It belongs to Linux, and we only move bytes.
- **Unregister:** `find`, `Pin`, `Look`, `Unpin`, and if no other call uses the memory `Close`, `Release`, `forget`, and only then `SUCCESS`. Else `BUSY`, and nothing has changed. The same if its cookie is registered anew. Linux's driver never gets there, since each call holds a reference to its memory.
- **A cookie in use** gets the new memory, and the old registration ends first, also if the new one then fails. Linux takes the address of its own record as the cookie, so it no longer has the old one.
  This happens after a **kexec**: with `RPC_ARG` the driver unregisters nothing when it shuts down, and the next kernel often gets the same address. OP-TEE keeps both, and finds the newer one.
- **A limit:** registrations of an old kernel under other cookies stay, as with OP-TEE. A kexec leaves one or more, and only those whose cookie comes again are replaced. With 256 of them no entry is left. Then the driver still says "initialized", but no client
  can register memory until the next reboot.
- **A limit: suspended calls of an old kernel stay as well.** We cannot see by SMC that a new kernel has started, and nobody brings the ticket of such a call back. So it keeps its thread, its memory and the TA that it is in, and each new call of that TA waits for ever. We tried it once by hand: the driver of the new kernel starts, and its first client hangs. If calls hold all 8 threads,
  the probe of the new driver hangs. So end all clients before a kexec, or reset the machine. After clients that have ended, a kexec works. For FF-A see [FFA.md](FFA.md), section 2.

## Normal memory

The `/memory` nodes of the device tree, read once before the normal world runs. **Only enabled nodes:** on QEMU `secram@e000000` also has `device_type = "memory"`, with `status = "disabled"`. In addition
`RamMap` refuses a range that touches secure memory, `0x0e000000` to `0x0f000000`, a constant of the image. A refusal is a panic at boot.

## Page tables

| | Lower half, TTBR0 | Upper half, TTBR1 |
|---|---|---|
| Maps | Our image, page by page, and the UART. Identity. The pages of a TA have tables of their own, from `0x4000_0000` on, see [TA.md](TA.md) | The window: one page, or none |
| Written | At boot, by `aarch64-paging`, from symbols of the linker script | By `window.rs`, verified, for each borrow |
| Depends on Linux | No | Yes |

**This is the line:** no value from Linux gets into the kernel's part of the lower half, and that does not change once Linux runs. While we edit the device tree it also maps that memory, non-secure and not executable, until just before the
first return to TF-A. That no page is both writable and executable there, and that stacks have guard pages, is checked at each boot, not proven, see [BOOT.md](BOOT.md).

**Proven for the upper half,** in a model of the hardware's walk (`window::walk`): every address leads nowhere, or from the window to the page shown, non-secure, cached, not executable, not for EL0.
The page shown is always normal memory, and between two steps, so also at S-EL0, there is none.

**Trusted:** that the model of the walk is right; TCR (T1SZ 34, 4 KB, inner shareable, write-back walks), `MAIR` and TTBR; that a `sync` works: `dsb ishst`, `tlbi vaae1is` for the window, `dsb ish`, `isb`;
that when the MMU goes on, our memory has no stale lines in the caches, and each core uses the same tables;
that the changed device tree is written back from the caches, since U-Boot starts without them.

## The files

`smc.rs` has the fast calls, `message.rs` what a message asks for, `asks.rs` what it asks of a TA, `ram.rs` normal memory, `window.rs` the page tables, `registry.rs` the registrations, `machine.rs` the data, copies and what is done with registrations, `serve.rs` the steps.
For FF-A: `promise.rs` has the trait `Manager`, `lend.rs` has `adopt` and `sweep`, `ffa.rs` the three steps with them, and what a manager needs of the window to copy its own messages.
Only for proofs: `step.rs` says what a step does, `outcome.rs` what a message without a TA does and what follows, `facts.rs` what follows for steps, `turn.rs` how a call uses the table of the core, and `example.rs` is a verified `Glue` whose memory holds anything, with the loop of the image around `enter` and `trap`, and a `Manager` of two shares. For FF-A, `room.rs` counts the shares of calls, and `held.rs` says what follows for a message and for the memory that we have.
The proofs assume the contracts of `Glue` and `Hardware`, so a contradiction there, or a promise about what Linux writes, would make them worthless. `example.rs` would then fail. `lib.rs` shows how the image uses the crate.

## The theorems

For every value of the registers, of all that is read, and of the frame, on every core, and with other calls suspended or at S-EL0. Linux can write at any time, so nothing is assumed about what `Glue::read` returns: not even that two reads of one place agree.

| Name | Statement |
|---|---|
| contracts of Adapter::enter and Adapter::trap | They end without a panic, do what `enters` and `trapped` say, and leave the adapter as `between_steps` needs it. What is moved goes through the page that the last `sync` saw in the window, and the next `sync` sees the window closed (`synced`). Each change of the window's entry is seen by a `sync` before the next change and before the end, also if nothing was moved (`in_step`) |
| contracts of fast_call, read_message and read_asked | The answers are `fast_answer`, `request` and `asks` |
| contracts of Adapter::message, Adapter::go_on and Adapter::stopped | By FF-A. They end without a panic and do what `messaged`, `resumed_by` and `stopped_by` say: shares come, one step as `enters` or `trapped`, and if the call is over, all shares go that no call uses. What `synced`, `in_step`, `step_keeps` and `moves_nothing` say of a step holds for the whole |
| contract of image_loop | The loop of the image can always call `enter` and `trap`, whatever S-EL0 does |
| `other_messages_are_as_before` | A message that needs no TA does what `does` says, whoever is suspended, and changes no call and no thread. Only memory in use gets another answer. So all that is said about `does` below holds for steps |
| `one_way_out`, `one_way_out_after_a_resume`, `one_way_out_of_a_new_call` | All that Linux gets from a call: one `Released`. Registers and words are a function of it, of our copy of Linux's own message, and of the ticket. The answer of a TA has its result and what it put into its outputs |
| `interrupt_releases_a_ticket`, `crash_releases_one_code` | An interrupt writes nothing. A crash gives `TARGET_DEAD`, and all outputs as Linux sent them |
| `refused_step_changes_nothing` | A code other than OK and the two with a ticket: nothing was written, no call, thread or registration has changed, w1 to w3 are 0 |
| `only_its_message_is_written`, `trap_writes_only_its_message`, `writes_stay_inside` | A step writes at most once, at its end, and only inside the message of its own call |
| `step_touches_only_normal_memory` | The same as `only_normal_memory_is_touched`, for each step of Linux, also with a TA |
| `memory_in_use_stays` | Memory that a call uses stays registered with the same pages, whatever Linux asks |
| `good_open_is_accepted`, `good_invoke_is_accepted`, `good_close_is_accepted` | A well-formed message gets into the TA with just these parameters, or waits if somebody else is there. The first needs a free session |
| `reply_arrives` | The result, its origin, the new session and each output stand where Linux looks for them, all else is as it was |
| `open_session_is_answered` | An open with an unknown UUID gets `ITEM_NOT_FOUND`, with session 0 |
| `window_reaches_only_what_is_shown` | See above |
| `normal_is_never_secure` | No byte of a normal page is in secure memory |
| `only_normal_memory_is_touched` | No byte outside of normal memory is read or written |
| `refusal_writes_nothing` | For `does`. A code other than OK: nothing was written, no registration has changed, w1 to w3 are 0 |
| `only_the_answer_is_written` | For `does`. With OK: one write, at the end, of three words in the header of the message. They hold what Linux had put there, the result, and constants |
| `only_the_copy_counts` | Words that were not copied change nothing |
| `success_means_done` | `SUCCESS` if and only if the request was carried out. Otherwise nothing has changed, with one exception: a registration that fails under a used cookie has ended the old one |
| `registered_means_done` | Then it has the cookie, the range, and exactly the pages of the list as it was read. An older one with this cookie is gone, and no other has changed |
| `unregistered_means_gone` | Then the one with this cookie is gone, and only this one |
| `others_keep_their_memory` | A registration ends only by a message with its cookie, to unregister it or to register that cookie anew, and not while the message lies in it |
| `linux_registration_is_read`, `linux_unregistration_is_read` | The two messages of Linux's driver, written with the numbers of the interface, are taken for what they are |
| `address_is_high_then_low` | How w1 and w2 give an address or a cookie |
| `good_registration_succeeds` | A free entry, room, and a list as the driver of Linux makes it: `SUCCESS`, with these pages. What a used cookie frees counts |
| `used_cookie_has_room` | A cookie in use is never refused for want of an entry, nor of room if the new memory is not larger |
| `single_page_has_room` | Whatever else is registered, a registration of one page finds an entry and room while fewer than 40 of one page are there |
| `registered_message_stays_inside` | A message in registered memory ends before that memory does, together with the second one |
| `good_unregistration_succeeds` | A cookie in use that is not the message's own memory: `SUCCESS` |
| `registry_is_sound`, `cookie_names_one` | A cookie names one registration |
| `pieces_are_sound` | No two registrations share a place in the pool |
| `empty_registry_has_room`, `forgotten_piece_is_free` | There is room for a registration of up to 16384 pages at first, and for what was there once after it is gone |
| `registration_is_bounded` | What `request` lets through, the registry can hold |
| `message_is_a_step`, `resume_is_a_step` | By FF-A. The middle of a message is a step as by SMC, from a state in which all theorems about steps hold, and before and after it only shares come and go |
| `message_touches_only_normal_memory` | Both copies of a message, and all that its step moves, are in normal memory. At most one write, the last, inside the message. New shares are only those that the message names |
| `message_says_only`, `resume_says_only` | All that Linux hears: nothing, since the TA runs; a code; a result in the header; or one `Released` of this call |
| `told_is_little`, `told_code_is_little` | As `tell` puts it, that is one of five forms, and the only number in it is a ticket |
| `refused_message_changes_no_call` | Busy or bad parameters: nothing was written, and no call, thread or session has changed |
| `message_has_room` | A message in a page of its own, with a free thread: it is read, whatever others share or keep in open calls. It needs a manager that lends this page |
| `parameter_has_room` | If Linux leaves the message alone between the two copies, the step finds the share that a parameter names, if the manager lends it, with all its pages; or there is no room for so many. For a single page there always is |
| `few_are_left`, `page_has_room`, `fewer_than_kept` | How that is counted: five for each open call, fewer than 40 with a free thread |
| `kept_is_used` | After the end of a call we have only shares that an open call uses, for its message or for a parameter |
| `mapped_is_registered` | Each page of Linux that a space maps, between two steps and so also when shares go back, belongs to a share that we have and a call uses |

**Which way:** all of these hold by SMC, except the last ten rows. By FF-A those about steps, `one_way_out` and its kin, `only_its_message_is_written`, `step_touches_only_normal_memory`, `reply_arrives`, `good_open_is_accepted` and so on, hold for the step in the middle, with the message in the memory of its handle.
Those about registering, unregistering, and used cookies are for SMC only: `linux_registration_is_read`, `good_registration_succeeds`, `used_cookie_has_room`, `good_unregistration_succeeds`, `others_keep_their_memory` and the like. `memory_in_use_stays` holds by both. For the whole of a call by FF-A, with the registers, see [FFA.md](FFA.md), section 8, and `crates/manager/src/theorems.rs`.

**Not proven:** the glue (`example.rs` shows only that its contract can be met), that the image runs S-EL0 with the root and the frame that it got, the lower half, and the code for the device tree; that there is one adapter, used under the lock with the true core number; that `fast_answer`, `request` and `walk` say what
OP-TEE's interface and the Arm manual say. The last is for reviews, and for `nwtest` against OP-TEE. `tests/` run the compiled code with malformed messages, with memory that changes under it, and with a TA whose registers are garbage, in any order of steps on six cores.

**Not said:** that a call ends, since a TA can run for ever and Linux need not resume it. What a TA writes into buffers that Linux shares does not pass the adapter, see [TA.md](TA.md).
