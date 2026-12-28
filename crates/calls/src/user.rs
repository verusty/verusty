//! The interface, used as the adapter uses it. Nothing calls this. It shows that the contracts fit together: a step of
//! `Tas`, an event of the core, another step, and so on, with nothing assumed in between.
use crate::calls::*;
use crate::rules::*;
use crate::tas::*;
use verusty_core::invariant::inv;
use verusty_core::model::*;
use verusty_space::hardware::Hardware;
use verusty_space::spaces::*;
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

/// What the adapter does to the table for a thread that stops, ends or goes on.
proof fn stopping_keeps_fits(s: State, e: Event, out: Out, z: State, v: Calls)
    requires
        inv(s),
        inv(z),
        fits(s, v),
        step(s, e, out, z),
        e is Suspend || e is Resume || e is Enter || e is Exit && (s.cores[e.core()] matches Some(t) ==> v.work[t as int] is None),
    ensures
        fits(z, v),
{
    assert forall|u: int| 0 <= u < THREADS && #[trigger] v.work[u] is Some implies z.threads[u].run != Run::Free by {
        assert(thread_fits(s, v, u));
    }
    transport_keeps_fits(s, z, v);
}

/// Thread `a` runs in the TA on core 0 and is interrupted. The core takes a new call, which asks to close a session. Then
/// Linux resumes `a`. It finds its registers, and is still in the TA.
#[verifier::rlimit(60)]
fn interrupted_call_goes_on<L: PageList, H: Hardware>(s: &mut Tas, table: &mut Threads, a: usize, lists: &[Option<L>; PARAMS],
    none: &[Option<L>; PARAMS], session: u32, answer: Answer, frame: &mut Frame, other: &mut Frame, hw: &mut H)
    requires
        old(s).wf() && old(table).wf() && fits(old(table)@, old(s)@),
        free_pages_are_clear(old(s)@.world, old(hw).log()),
        a < THREADS && old(table)@.cores[0] == Some(a),
        old(s)@.work[a as int] matches Some(w) && lists_are(w.request, w.pages, lists@) && (w.stage matches Stage::Inside { stopped, .. } && stopped is None),
{
    let ghost before = *frame;
    let ghost work = s@.work[a as int]->0;
    proof {
        table.wf_gives_inv();
    }
    let todo = s.trap(table, 0, a, Trap::Foreign, lists, frame, hw);
    assert(todo is Interrupted);
    let ghost t1 = table@;
    proof {
        table.wf_gives_inv();
    }
    let out = table.step(Event::Suspend { core: 0, reason: Reason::Interrupt });
    let ticket = match out {
        Out::Suspended { ticket } => ticket,
        _ => {
            assert(false);
            return;
        },
    };
    proof {
        table.wf_gives_inv();
        stopping_keeps_fits(t1, Event::Suspend { core: 0, reason: Reason::Interrupt }, out, table@, s@);
    }
    let ghost t2 = table@;
    let ghost v2 = s@;
    let out = table.step(Event::Enter { core: 0 });
    proof {
        table.wf_gives_inv();
        stopping_keeps_fits(t2, Event::Enter { core: 0 }, out, table@, s@);
    }
    let b = match out {
        Out::Started { thread } => thread,
        _ => return,
    };
    proof {
        assert(thread_fits(t2, v2, b as int));
        assert(v2.work[b as int] is None);
        assert(b != a);
    }
    let ghost t3 = table@;
    let request = Request::Close { session };
    let ghost pages = Seq::new(PARAMS as nat, |i: int| Seq::<u64>::empty());
    let todo = s.begin(table, 0, b, request, none, Ghost(pages), true, other, hw);
    let ghost t4 = table@;
    let ghost v4 = s@;
    proof {
        // `a` is in the TA, so `b` does not get in.
        assert(thread_fits(t3, v2, a as int));
        assert(!(todo is Run));
        assert(same_or_told(v2, v4, a as int));
        assert(v4.work[a as int] == v2.work[a as int]);
        table.wf_gives_inv();
    }
    let e = match todo {
        Todo::Finish(_) => {
            // Without parameters `b` pinned nothing, but this example does not track that.
            Event::Suspend { core: 0, reason: Reason::Rpc(0) }
        },
        _ => Event::Suspend { core: 0, reason: Reason::Rpc(0) },
    };
    let out = table.step(e);
    proof {
        table.wf_gives_inv();
        stopping_keeps_fits(t4, e, out, table@, s@);
    }
    let ghost t5 = table@;
    assert(t5.cores[0] is None);
    let e = Event::Resume { core: 0, ticket, answer };
    let out = table.step(e);
    proof {
        table.wf_gives_inv();
        stopping_keeps_fits(t5, e, out, table@, s@);
        let serial = t1.threads[a as int].serial;
        assert(index_of(ticket) == a) by {
            let high = serial % (SERIALS as nat);
            assert((high * 1024 + a + 1) % 1024 == a + 1);
        }
        assert(t5.threads[a as int].run is Suspended);
        assert(t5.ticket_fits(ticket));
        assert(out is Resumed);
        assert(table@.cores[0] == Some(a));
    }
    let todo = s.go_on(table, 0, a, lists, frame, hw);
    assert(todo is Run);
    assert(*frame == cleaned(before));
    assert(s@.work[a as int]->0.request == work.request);
}

/// A TA crashes while `u` waits for it. No page, no table entry and no session of it is left, and `u` will be woken.
fn crash_leaves_nothing<L: PageList, H: Hardware>(s: &mut Tas, table: &mut Threads, a: usize, u: usize, esr: u64, lists: &[Option<L>; PARAMS],
    frame: &mut Frame, hw: &mut H, page: Ghost<int>, va: Ghost<u64>)
    requires
        old(s).wf() && old(table).wf() && fits(old(table)@, old(s)@),
        free_pages_are_clear(old(s)@.world, old(hw).log()),
        a < THREADS && old(table)@.cores[0] == Some(a),
        old(s)@.work[a as int] matches Some(w) && lists_are(w.request, w.pages, lists@) && (w.stage matches Stage::Inside { stopped, end, .. } && stopped is None
            && end is None),
        !is_system_call(esr),
        u < THREADS && u != a,
        old(s)@.work[u as int] matches Some(w) && w.stage == (Stage::Waits { told: false }),
        0 <= page@ < SECURE_PAGES,
{
    let ghost v = s@;
    let ghost w = v.work[a as int]->0;
    let todo = s.trap(table, 0, a, Trap::Synchronous { esr }, lists, frame, hw);
    proof {
        table.wf_gives_inv();
        free_instance_has_nothing(table@, s@, TA as int, va@);
        free_instance_has_nothing(table@, s@, SERVICE as int, va@);
        assert(s@.world.is_free(page@));
        assert(waiting(v).contains(u as int));
        assert(todo is Wake);
        assert(s@.work[a as int]->0.stage->Tells_end is Crashed);
        assert(is_clear(hw.log(), page@));
        assert(only_this(old(table)@, v, table@, s@, a as int));
        assert(same_or_told(v, s@, u as int));
        if s@.work[u as int] == v.work[u as int] {
            waiters_are_not_forgotten(table@, s@, u as int);
        }
    }
}

} // verus!
