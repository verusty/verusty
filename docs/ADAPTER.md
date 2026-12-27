# Adapter: the driver of Linux finds us

Design of stage 1. `crates/adapter` is verified, and decides all that Linux can influence. What a whole call does is one definition, `outcome::does`, and the code is proven to do it.

## What Linux gets

**Fast calls,** exactly as in `smc::fast_answer`. All 32 bits of the function count, and of each register the low half. What has no meaning in w0 to w3 is 0.

| Function | Answer |
|---|---|
| Count, UID, revision | 13; OP-TEE's UID, since that names the interface; 2.0 |
| UUID and revision of the OS | A UUID of our own; 0.1, build 0 |
| Exchange capabilities | OK, `DYNAMIC_SHM` and `RPC_ARG`, 0, 4 RPC parameters. With any bit but 0 in w1: `ENOTAVAIL` |
| Disable, enable the cache of shared memory | `ENOTAVAIL`, which means empty; OK. We never cache, so there is no state |
| Thread count | OK, 8 |
| All others, also reserved memory, notifications, protected memory, guests | `0xffffffff`, unknown |

`RPC_ARG`: we accept a second message after the first, and need no RPC to get one. With it Linux registers the page for its messages, so each boot uses registration.
The driver does not say if that fails, see [BOOT.md](BOOT.md) for the test that notices.
`MEMREF_NULL` has to wait for TAs.

**Yielding calls:** w0 is the result, w1 to w3 are 0.

| Function | Refused, and nothing written |
|---|---|
| `CALL_WITH_ARG`, `CALL_WITH_RPC_ARG` | `EBADADDR` if the address (w1, w2) is not the start of a page of normal memory |
| `CALL_WITH_REGD_ARG` | `EBADADDR` if no memory has this cookie (w1, w2), or the message at offset w3 is not aligned to 8, or its header does not fit |
| All three | `EBADADDR` with more than 127 parameters, or if the message, with the second one if there is one, does not fit into **one page** and the registration. `EBADCMD` for an unknown command. `EBUSY` if the number of the core is wrong. `ETHREAD_LIMIT` without a free thread: proven not to happen as long as a call holds the lock |
| `RETURN_FROM_RPC` | `ERESUME`, always: no thread is ever suspended |
| Others | `0xffffffff`. OP-TEE says `EBADCMD` here, against its own interface file |

Otherwise w0 is OK, and the message gets `ret`, `ret_origin` = TEE, and after an open `session` = 0. `message::request` is the exact definition.

| Command | `ret` |
|---|---|
| Open session | `ITEM_NOT_FOUND` for every UUID. `BAD_PARAMETERS` if the two parameters for the session are wrong, for more than 4 others, or for one with an unknown type. Memory in parameters is not looked at |
| Close session | `ITEM_NOT_FOUND`, with parameters `BAD_PARAMETERS` |
| Invoke, cancel | `BAD_PARAMETERS`: there is no such session |
| Register | `SUCCESS`; `OUT_OF_MEMORY` if entries or pages run out; else `BAD_PARAMETERS`, see below |
| Unregister | `SUCCESS`; `BAD_PARAMETERS` for an unknown cookie, wrong parameters, or the memory in which this very message lies |

**A limit:** Linux with pages of 64 KB can place a message across two of our pages, which we refuse.

## The path of a call

The glue takes the lock and runs `Adapter::call`. `begin` and `next` say what to do, `Glue` does it, with a `sync` before each action. That gets the window as well, so that the compiler finishes the tables first. For the proofs `Glue::past` names all that was moved; the image does not define it.

1. `begin` looks at the registers. With `REGD_ARG` it finds the cookie and the place in the memory. Then `Table::step(Enter)`, and `Pin` for that memory.
2. Open the window read-only, `Read`: one copy of at most 28 words, the header and 6 parameters. Close the window.
3. `read_message` decides, from the copy only. Keep the header, since `copy` is used again for page lists.
4. Act. Between two pages lies `Again`, so that a `sync` separates closing from opening. The proof counts each write of the window's entry (`Window::changes`).
5. Open the window for writing, `Write` three words: `answer_words`. Close it.
6. `Unpin` if pinned, `Exit`, `Return`. A refusal goes from 3 to 6.

**The lock is held from start to end,** with interrupts masked. So a thread is always free, and other calls wait at the lock. The longest call copies 33 pages of a list. If the glue panics, later calls hang.

**Stage 1 needs no RPC:** nothing is loaded, and nobody waits. **At stage 2** a suspended thread keeps the state of its call. It is one value already, `Call`, and needs a place for each thread. `Return` then also carries
`0xffff0004` (interrupt) or `0xffff0005` (command), with the ticket in w3, where Linux gives it back. `RETURN_FROM_RPC` becomes `Table::step(Resume)`. The request goes into the second message, whose
room is checked already. `call` gets one more way to end, "run the TA", and `idle` has to allow suspended threads.

## Registered memory

Linux chooses the cookie, the core the handle. An entry of `Registry` has the index of the core's object, and holds cookie, handle, offset, size, and the page addresses in secure memory.

- **Register:** `Create`, `reserve`, then `take_list` for each page of the list, `Publish`, `Unpin`. On failure `forget`, `Unpin` (which says `Last`), `Release`.
- **Room:** the pages of one registration lie in a row in one pool, in the first gap that is large enough. Many registrations and ends can leave gaps that are too small.
- **The page list** lies in normal memory. Each of its pages is copied once, as a whole, then checked. The size that Linux gave fixes the number of pages, so a list that runs in a circle ends
  as well, with pages that repeat. The last word, the address of the next page of the list, counts only if pages are missing.
- **Limits:** 64 registrations, 16384 pages (64 MB) for all together.
- **Refused:** cookie 0, the cookie of the memory in which the message lies, size 0, any page that is not normal memory or not aligned. One bad page refuses all.
- **Allowed:** the same memory in two registrations, or twice in one. It belongs to Linux, and we only move bytes.
- **Unregister:** `find`, `Close`, `Release`, `forget`, and only then `SUCCESS`. While the lock covers a whole call, nobody else can use the memory. From stage 2 on `Release` can say `InUse`, and the thread waits by RPC.
- **A cookie in use** gets the new memory, and the old registration ends first, also if the new one then fails. Linux takes the address of its own record as the cookie, so it no longer has the old one.
  This happens after a **kexec**: with `RPC_ARG` the driver unregisters nothing when it shuts down, and the next kernel often gets the same address. OP-TEE keeps both, and finds the newer one.
- **A limit:** registrations of an old kernel under other cookies stay, as with OP-TEE. A kexec leaves one or more, and only those whose cookie comes again are replaced. With 64 of them no entry is left. Then the driver still says "initialized", but no client
  can register memory until the next reboot.

## Normal memory

The `/memory` nodes of the device tree, read once before the normal world runs. **Only enabled nodes:** on QEMU `secram@e000000` also has `device_type = "memory"`, with `status = "disabled"`. In addition
`RamMap` refuses a range that touches secure memory, `0x0e000000` to `0x0f000000`, a constant of the image. A refusal is a panic at boot.

## Page tables

| | Lower half, TTBR0 | Upper half, TTBR1 |
|---|---|---|
| Maps | Our image, page by page, and the UART. Identity | The window: one page, or none |
| Written | At boot, by `aarch64-paging`, from symbols of the linker script | By `window.rs`, verified, for each borrow |
| Depends on Linux | No | Yes |

**This is the line:** no value from Linux gets into the lower half, and it does not change once Linux runs. While we edit the device tree it also maps that memory, non-secure and not executable, until just before the
first return to TF-A. That no page is both writable and executable there, and that stacks have guard pages, is checked at each boot, not proven, see [BOOT.md](BOOT.md).

**Proven for the upper half,** in a model of the hardware's walk (`window::walk`): every address leads nowhere, or from the window to the page shown, non-secure, cached, not executable, not for EL0.
The page shown is always normal memory, and between two calls there is none.

**Trusted:** that the model of the walk is right; TCR (T1SZ 34, 4 KB, inner shareable, write-back walks), `MAIR` and TTBR; that a `sync` works: `dsb ishst`, `tlbi vaae1is` for the window, `dsb ish`, `isb`;
that when the MMU goes on, our memory has no stale lines in the caches, and each core uses the same tables;
that the changed device tree is written back from the caches, since U-Boot starts without them.

## The files

`smc.rs` has the fast calls, `message.rs` what a message asks for, `ram.rs` normal memory, `window.rs` the page tables, `registry.rs` the registrations, `machine.rs` the call.
Only for proofs: `outcome.rs` says what a call does and what follows, `turn.rs` how a call uses the table of the core, and `example.rs` is a verified `Glue` whose memory holds anything.
The proofs assume the contract of `Glue`, so a contradiction there, or a promise about what Linux writes, would make them worthless. `example.rs` would then fail. `lib.rs` shows how the image uses the crate.

## The theorems

For every value of the registers and of all that is read, on every core. Linux can write at any time, so nothing is assumed about what `Glue::read` returns: not even that two reads of one place agree.

| Name | Statement |
|---|---|
| contract of Adapter::call | It ends without a panic, does what `does` says, and leaves the adapter as `between_calls` needs it. What is moved goes through the page that the last `sync` saw in the window, and the next `sync` sees the window closed (`synced`). Each change of the window's entry is seen by a `sync` before the next change and before the end, also if nothing was moved (`in_step`) |
| contracts of fast_call and read_message | The answers are `fast_answer` and `request` |
| `between_calls` | No thread is left, exactly the live objects of the core are registered, all with complete lists of normal pages, and the window leads nowhere |
| `window_reaches_only_what_is_shown` | See above |
| `normal_is_never_secure` | No byte of a normal page is in secure memory |
| `only_normal_memory_is_touched` | No byte outside of normal memory is read or written |
| `refusal_writes_nothing` | A code other than OK: nothing was written, no registration has changed, w1 to w3 are 0 |
| `only_the_answer_is_written` | With OK: one write, at the end, of three words in the header of the message. They hold what Linux had put there, the result, and constants |
| `only_the_copy_counts` | Words that were not copied change nothing |
| `success_means_done` | `SUCCESS` if and only if the request was carried out. Otherwise nothing has changed, with one exception: a registration that fails under a used cookie has ended the old one |
| `registered_means_done` | Then it has the cookie, the range, and exactly the pages of the list as it was read. An older one with this cookie is gone, and no other has changed |
| `unregistered_means_gone` | Then the one with this cookie is gone, and only this one |
| `others_keep_their_memory` | A registration ends only by a message with its cookie, to unregister it or to register that cookie anew, and not while the message lies in it |
| `linux_registration_is_read`, `linux_unregistration_is_read` | The two messages of Linux's driver, written with the numbers of the interface, are taken for what they are |
| `address_is_high_then_low` | How w1 and w2 give an address or a cookie |
| `good_registration_succeeds` | A free entry, room, and a list as the driver of Linux makes it: `SUCCESS`, with these pages. What a used cookie frees counts |
| `used_cookie_has_room` | A cookie in use is never refused for want of an entry, nor of room if the new memory is not larger |
| `registered_message_stays_inside` | A message in registered memory ends before that memory does, together with the second one |
| `good_unregistration_succeeds` | A cookie in use that is not the message's own memory: `SUCCESS` |
| `registry_is_sound`, `cookie_names_one` | A cookie names one registration |
| `pieces_are_sound` | No two registrations share a place in the pool |
| `empty_registry_has_room`, `forgotten_piece_is_free` | There is room for up to 16384 pages at first, and for what was there once after it is gone |
| `registration_is_bounded` | What `request` lets through, the registry can hold |
| `no_session_opens` | No message is answered as if a session were open |
| `well_formed_open_is_not_found`, `open_session_is_answered` | The first message of the driver of Linux gets `ITEM_NOT_FOUND`, with session 0 |

**Not proven:** the glue (`example.rs` shows only that its contract can be met), the lower half, and the code for the device tree; that there is one adapter, used under the lock with the true core number; that `fast_answer`, `request` and `walk` say what
OP-TEE's interface and the Arm manual say. The last is for reviews, and for `nwtest` against OP-TEE. `tests/` run the compiled code with malformed messages, and with memory that changes under it.
