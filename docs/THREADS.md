# Threads: calls that stop in the middle

Stage P of [SCOPE.md](SCOPE.md). The proofs are in `crates/core/src`. Check them with `scripts/verify.sh`.

## The model

**One step is one event on one core, done under one lock.** `model::step` says which answer and which next state an event may have. An execution is
any sequence of steps, so every interleaving on any number of cores is covered. Linux causes `Enter` and `Resume`. All other events come from the
kernel for the thread on its core, but with arguments that may come from Linux.

**A thread slot** is free, running on a core, or suspended for one reason: an interrupt of Linux, or an RPC with a number. Waiting is an RPC like others.

**A ticket** is what Linux gets when a thread stops, and must return to resume it: the slot and a serial number. Each successful resume changes the serial
number, so **a ticket works once**. It fits in the 32-bit register that Linux passes back unchanged, in the SMC interface as in FF-A.

**Objects** are sessions, TA instances and registered memory. All have the same life:

| Phase | Meaning | Who gets in |
|---|---|---|
| New | Being made | Only its maker |
| Live | In use | Any thread with the handle |
| Closing | Closed, unregistered, ended or crashed | Nobody new. Users can only leave |
| Free | Released. The index can be used again, with a new handle | |

**A pin** says that a thread uses an object. Only `Unpin` and `Release` of that thread remove it, so a suspended thread keeps its pins. There is no reference
count: who is the last user is read from the pins. A session also keeps its instance alive, until the instance crashes.

**One call at a time inside a TA.** `EnterTa` records which thread is inside an instance. While it is, running or suspended, every other thread gets
`Occupied` and must wait. The maker of an instance can enter it before `Publish`. A suspended call finds its TA as it left it: nobody else was inside, and it did not crash meanwhile. OP-TEE has the same rule for
every TA that runs in user mode. It also lets only one call at a time use a session. Here calls in one session may overlap in the kernel, but not in the TA.

**Closing a session or unregistering memory:**

1. `Close` marks the object and gives the closing thread a pin.
2. While others use the object, `Release` answers `InUse`, and `Look` says that the thread is not `sole`. The thread then suspends with an RPC to wait, and asks again later.
3. As the only user of a closing object it stays the only one. So it can clear the object's own data outside of the lock.
4. **Being the only user of a session says nothing about the TA**, where a call of another session may be. To tell the TA that the session ends, the thread needs
   `PinInstance` and `EnterTa` like any other call, and perhaps has to wait. It leaves with `LeaveTa`.
5. `Release` the session while still holding the instance, and only then `Unpin` the instance. The other order is refused with `BadInstance`, so that
   an instance never loses its last session with nobody there to clear it away. After a crash the session has no instance, and `Release` needs none.

If the closing thread leaves early, the last user learns from `Unpin` that it is the `Last`, keeps its pin, and must do the rest.

**The end of an instance.** When its last thread leaves and no session is left, that thread gets `Last` too. If the TA was live, the thread is now `inside`, for the last call
into it. It then leaves the TA, clears its memory, and releases it. Nobody can enter in between.

**A crash** (`Kill`) can only be reported by the thread inside, which is then outside. The instance is closing, and all its sessions lose it. These stay, and answer
`TargetDead` until their clients close them. Nobody enters a crashed TA again: `EnterTa` answers `Ended`, and `Last` says that the thread is not inside. The memory stays
until each thread that uses the instance has left.

**Waking those who wait.** Linux's driver has a request to wait for a number, which returns only after another call sends that number. So whoever leaves must do that,
with one number for each thread:

- `Unpin` of a closing object names the thread to `wake` if one is left.
- After `LeaveTa` or `Kill`, and before its own `Unpin`, a thread goes through `Others` and wakes every other user of the instance. Some may not be waiting.

A wake-up that comes too early is not lost, since the driver remembers it, and one too many does no harm, since whoever wakes up asks again.

**Stale and hostile resumes.** A resume with an old, reused, wrong or repeated ticket is refused and changes nothing. There are two limits:

- 22 bits of serial number repeat. An old ticket fits again after 4,194,304 further resumes of the slot. The same holds for handles and releases.
- **Linux can resume any suspended thread, also one that belongs to another of its processes.** We cannot tell. Then the thread goes on with its own session, TA and
  memory, and for its own reason. Linux does not even state a reason: its driver resumes with the same call after an interrupt as after an RPC, with
  SMC and with FF-A. So only the recorded one counts. What Linux passes reaches it only as an answer to an RPC, which is hostile input in any case. The result may go to
  the wrong process, which Linux could arrange anyway.

## The theorems

In `theorems.rs`. "Always" means: in every reachable state, or at every step from one.

| Name | Statement |
|---|---|
| `reachable_states_are_sound` | The invariant always holds |
| **1** `one_core_one_thread` | A thread runs on at most one core, a core runs at most one thread |
| **2** `only_suspended_threads_resume` | A resume succeeds only for a suspended thread, with its current ticket. The thread keeps all it held, and gets the reason with which it stopped |
| `competing_resumes_have_one_winner` | Of two resumes with one valid ticket, one directly after the other, the first succeeds and the second changes nothing |
| `ticket_works_once` | If a ticket works twice in one execution, its slot was resumed at least 2^22 times from the first use on, that one included |
| `serial_counts_resumes` | The serial number of a slot is the number of its resumes |
| `numbers_fill_the_register` | Index and serial number use all 32 bits, so 2^22 is the most that the register allows |
| **3** `held_objects_exist` | What a thread uses is not free, and only running or suspended threads use anything |
| `release_only_by_last_user` | Only `Release` ends an object, by a running thread that is its only user, and only if it was closing |
| `held_object_stays_the_same` | While a thread uses an object, it is not released, nor replaced by another at the same index |
| `suspended_thread_is_untouched` | Until it is resumed, no event changes a suspended thread, and all it uses stays |
| `session_keeps_instance` | The instance that a session names is live |
| `live_object_stays` | A live session or registration ends only by `Close`. A live instance ends only by a crash, or when its last user leaves and no session is left |
| **4** `closing_admits_nobody` | From close to release, no thread becomes a user |
| `closing_step` | A closing object always has a user, until the last one releases it |
| `released_exactly_once` | The serial number of an object is the number of releases at its index, so no object is released twice |
| `sole_user_stays_sole` | The only user of a closing object stays the only one until it releases it |
| `closing_object_refuses`, `stale_handle_is_refused` | A second close, a use after close, and an old handle are refused (old handles within the limit above) |
| `waiting_closer_is_woken` | When all others have left a closing object, the answer to the last of them names the one who is left |
| `new_objects_are_private` | An object that is not complete has exactly one user |
| `crash_cuts_all_sessions` | After a crash no session leads to the instance |
| **One call in a TA** `one_call_inside_a_ta` | If one thread is inside a TA and later another, the first left or crashed in between |
| `ta_belongs_to_the_call_inside` | While a thread is inside, only its own `LeaveTa`, `Kill` or `Publish` changes anything about the instance |
| `thread_inside_holds_the_ta` | Whoever is inside has a pin, and is running or suspended |
| `ended_ta_is_never_entered`, `ta_is_released_from_outside` | Nobody enters a TA after its crash or its last call, and it is released only with nobody inside |
| `waiting_caller_is_found` | `Others` skips no user of the instance |
| **5** `every_event_is_answered` | Every event with any arguments has an answer |
| `refused_changes_nothing` | A refusal changes nothing |
| `events_change_only_their_own` | An event changes only its core, one thread and one object. A crash also changes the sessions of the instance |
| `answers_are_true` | Each answer says what happened. A suspended thread is recorded with the reason it stated. Only a user can change an object by its index. Tickets and handles work, and are never 0 |
| `refusals_have_a_cause` | Each refusal states a true cause, and each event has only a few that it can get. `Suspend` on a core with a thread has none |
| `interrupted_thread_sees_no_answer` | After an interrupt, the registers from Linux do not reach the thread |
| **6** `free_slot_holds_nothing` | A free slot has no pin |
| `nothing_is_forgotten` | A new or closing object has a user, and a live instance has a user or a session |
| `idle_system_holds_no_remains` | When no call is open, only live objects are left, and no instance without a session |
| **7** `run_close_while_suspended`, `run_slot_is_used_again`, `run_crash_while_another_waits`, `run_ta_ends_with_its_last_session` | In `runs.rs`: complete runs with the answers they must get, for any large enough system. The second is for exactly two threads, so that the slot must be used again |
| `call_starts_if_a_slot_is_free`, `valid_resume_succeeds`, `thread_can_always_stop`, `call_can_end`, `object_can_be_made`, `new_object_can_be_completed`, `live_object_can_be_used`, `instance_of_session_can_be_used`, `free_ta_can_be_entered`, `ta_can_be_left`, `crash_is_accepted`, `user_can_leave`, `live_object_can_be_closed`, `last_user_can_release` | Valid events are not refused: one theorem for each event that changes something |

**The code** is `Table::step` in `thread.rs`: fixed arrays, no allocation, no waiting. It accepts every event in every state that it can reach itself, does exactly
what `model::step` allows, and cannot panic. Nothing in the crate is assumed. The proofs are
checked for the host and for the bare-metal target. Verus, Z3, rustc and `vstd` are trusted.

## What is not proven

**That the kernel uses the table well** is not proven here, but in the crates that use it: in [ADAPTER.md](ADAPTER.md) for messages and registered memory, in [TA.md](TA.md) for sessions and the TA. They ask for the right events: pin before use, run a TA only between `EnterTa` and `LeaveTa` or `Kill`, wake those who wait as described above,
tell Linux that memory is unregistered only after `Release`, and clear the memory of a TA only as its sole user. That the image runs S-EL0 when and with what it is told is trusted.

**That anything ends.** If Linux never resumes a thread, its slot and objects stay in use, and whoever waits for them waits on. Two threads that each close
what the other uses wait forever, so a call from Linux should close while it uses nothing else. The same holds for two threads that are each inside a TA and want to enter the
other's: a thread that is inside a TA should not wait for another one, but give up. OP-TEE does this for TAs with a single instance.

**Not modelled:**

- Who waits. The table does not know it, so it cannot serve them in order, and a thread can be overtaken again and again.
- Instances that stay without a session (keep-alive), cancelling, time limits, and FF-A's own rules for giving memory back. Those are in the endpoint and the manager, see [FFA.md](FFA.md).
- What is in objects and registers. For the TA of stage 2 see [TA.md](TA.md), storage belongs to stage 4.

## Several cores

`Table::step` needs the table for itself. `route.rs` tries the way to real cores on a small system, and **it works with the pinned Verus**, without any escape:

- **Lock:** an `AtomicBool` of `vstd::atomic_ghost`, whose atomic invariant holds the permission for the table, a `PCell`, while the lock is free.
- **Tokens:** each core owns the entry for itself in a ghost map (`GhostMapAuth`, `GhostPointsTo`). So it still knows which thread it runs after it gave back
  the lock, and its `Suspend` cannot be refused.
- **One execution:** the lock holds a log to which steps can only be added. Each core keeps a copy that it can prove to be the beginning of the log. So the steps of
  all cores are one execution, in one order and with all answers: of what two cores remember, one is always the beginning of the other (`one_history`).
- **Registers:** the permission for the saved registers of a thread lies in the lock, and goes to the core that resumes the thread. Two winners would need the
  same permission twice. The core then writes them without the lock.

The state machine macros were not needed. They come with a crate of their own, and the ghost map does the same here.

The boot image has a waiting lock since stage 1, `spin`, with interrupts masked. It is trusted, not proven, and [TRUSTED.md](TRUSTED.md) lists it.

**Still to be done** to replace it by a proven one:

1. A lock that waits. The trial gives up when the lock is taken. That a waiting loop ends cannot be proven without a fair lock, so this needs an exception, listed
   in `TRUSTED.md`, or a lock with a queue. Interrupts must be masked while a core holds the lock.
2. Tokens for pins. As with registers, a pin should be a permission to read the object, and the only user of a closing object should get the full one.
3. That registers have the same value after a resume as before. The trial proves only who may touch them. For the table behind one lock this is `registers_come_back` in [TA.md](TA.md).
4. The start: `Table::new` and the lock in static memory, and one token for each core, given out once. That core `c` passes its own number is trusted to the entry code.
5. `vstd` treats atomics as sequentially consistent. That the instructions used on Arm give this, and that normal memory follows the lock, is trusted.
