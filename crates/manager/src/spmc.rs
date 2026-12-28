//! The top of the verified code: one `Spmc`, in static memory, behind the lock, for both ways to Linux.
//!
//! `table` says what a call does, and here is the code. Whatever is not for the endpoint goes through `manage`.
use crate::abi::*;
#[cfg(verus_only)]
use crate::descriptor::head_of;
#[cfg(verus_only)]
use crate::handle::*;
use crate::shares::*;
use crate::table::*;
use verusty_adapter::config::*;
use verusty_adapter::ffa::*;
#[cfg(verus_only)]
use verusty_adapter::lend::*;
use verusty_adapter::machine::*;
#[cfg(verus_only)]
use verusty_adapter::outcome::*;
#[cfg(verus_only)]
use verusty_adapter::promise::*;
use verusty_adapter::ram::RamMap;
#[cfg(verus_only)]
use verusty_adapter::registry::has_cookie;
#[cfg(verus_only)]
use verusty_adapter::room::*;
#[cfg(verus_only)]
use verusty_adapter::smc::{high, low};
use verusty_adapter::smc::{high_half, low_half};
use verusty_adapter::step::*;
use verusty_calls::calls::BuiltIn;
#[cfg(verus_only)]
use verusty_calls::calls::PARAMS;
#[cfg(verus_only)]
use verusty_calls::rules::moves_nothing;
#[cfg(verus_only)]
use verusty_space::hardware::Done;
use verusty_space::hardware::Hardware;
#[cfg(verus_only)]
use verusty_space::spaces::{free_pages_are_clear, Spaces};
use verusty_space::user::{Frame, Trap};
use vstd::prelude::*;

verus! {

/// Two pages of Linux: from there to us, and from us to there.
#[derive(Clone, Copy)]
pub struct Boxes {
    pub tx: u64,
    pub rx: u64,
}

pub struct Spmc {
    endpoint: Adapter,
    shares: Shares,
    boxes: Option<Boxes>,
}

pub ghost struct Whole {
    pub kernel: Kernel,
    pub book: Book,
    pub boxes: Option<Boxes>,
}

pub enum Step {
    /// To Linux, with these registers. Load Linux's registers first.
    Return([u64; 8]),
    /// To S-EL0 with the frame, and with this in TTBR0_EL1. Then `trap`.
    User { ttbr: u64 },
}

pub open spec fn no_shares() -> Book {
    Book { table: Map::empty(), part: None, held: Map::empty() }
}

/// How words move: see `machine`. `first` and `last` count the changes of the window's entry.
pub open spec fn in_order(a: Past, b: Past, first: nat, last: nat) -> bool {
    goes_on_from(a, b) && synced(a, b) && in_step(a, b, first, last)
}

/// Fixed at the start.
pub open spec fn keeps_way(a: Kernel, z: Kernel) -> bool {
    z.known.started == a.known.started && z.known.ffa == a.known.ffa && z.known.ram == a.known.ram
}

/// `lend::agrees`, of the book.
pub open spec fn held_agrees(k: Known, held: Map<u64, Held>) -> bool {
    &&& forall|o: int| 0 <= o < k.all.len() ==> (#[trigger] k.all[o] matches Some(r) ==> held.contains_key(r.cookie) && is_lent(r, Some(held[r.cookie])))
    &&& forall|id: u64| #[trigger] held.contains_key(id) ==> exists|o: int| has_cookie(k.all, o, id)
}

proof fn agreement_is_of_the_book(k: Known, s: &Shares)
    requires
        agrees(k, s),
    ensures
        held_agrees(k, s@.held),
{
    assert forall|o: int| 0 <= o < k.all.len() implies (#[trigger] k.all[o] matches Some(r) ==> s@.held.contains_key(r.cookie) && is_lent(r, Some(s@.held[r.cookie]))) by {
        assert(k.all[o] matches Some(r) ==> is_lent(r, s.held(r.cookie)));
    }
    assert forall|id: u64| #[trigger] s@.held.contains_key(id) implies exists|o: int| has_cookie(k.all, o, id) by {
        assert(s.held(id) is Some);
    }
}

/// What the endpoint does not touch.
proof fn rest_is_the_book(a: &Shares, z: &Shares)
    requires
        z.rest() == a.rest(),
    ensures
        z@ == (Book { held: z@.held, ..a@ }),
        z.given() == a.given(),
{
    assert(a.rest().0.table == a@.table && z.rest().0.table == z@.table && a.rest().0.part == a@.part && z.rest().0.part == z@.part);
}

/// With the same registrations the endpoint has the same shares.
proof fn held_follows_the_registry(k: Known, a: &Shares, z: &Shares)
    requires
        agrees(k, a),
        agrees(k, z),
    ensures
        z@.held == a@.held,
{
    assert forall|id: u64| #[trigger] z.held(id) == a.held(id) by {
        if a.held(id) is Some || z.held(id) is Some {
            let o = choose|o: int| has_cookie(k.all, o, id);
            assert(has_cookie(k.all, o, id));
            assert(k.all[o] is Some);
        }
    }
    assert forall|id: u64| #[trigger] z@.held.contains_key(id) == a@.held.contains_key(id) && (a@.held.contains_key(id) ==> z@.held[id] == a@.held[id]) by {
        assert(z.held(id) == a.held(id));
    }
    assert(z@.held =~= a@.held);
}

/// What the manager does for Linux does not touch what the endpoint has.
proof fn promise_keeps_agreement(k: Known, a: &Shares, z: &Shares)
    requires
        a.wf(),
        agrees(k, a),
        keeps_promise(a, z),
    ensures
        z.wf(),
        agrees(k, z),
{
    assert forall|o: int| 0 <= o < k.all.len() implies (#[trigger] k.all[o] matches Some(r) ==> is_lent(r, z.held(r.cookie))) by {}
    assert forall|id: u64| #[trigger] z.held(id) is Some implies exists|o: int| has_cookie(k.all, o, id) by {
        assert(a.held(id) is Some);
    }
}

proof fn nothing_done(a: Kernel, core: usize, f: Frame, log: Seq<Done>)
    requires
        between_steps(a),
        free_pages_are_clear(a.calls.world, log),
    ensures
        forall|r: Step| r is Return ==> step_keeps(a, a, core, #[trigger] way_of(r), f, log, log),
        moves_nothing(added_log(log, log)),
{
    quiet_step(a, core, f, log);
}

/// `step_keeps` asks only which way it goes.
proof fn way_does_not_matter(a: Kernel, z: Kernel, core: usize, next: Next, f: Frame, before: Seq<Done>, now: Seq<Done>)
    requires
        step_keeps(a, z, core, next, f, before, now),
    ensures
        forall|r: Step| (r is User <==> next is User) ==> step_keeps(a, z, core, #[trigger] way_of(r), f, before, now),
{
}

proof fn enters_keeps_way(a: Kernel, core: usize, x: [u64; 8], f: Frame, z: Kernel, m: Seq<Moved>, next: Next, spaces: Spaces)
    requires
        enters(a, core, x, f, z, m, next, spaces),
    ensures
        keeps_way(a, z),
{
}

fn name(low_word: u64, high_word: u64) -> (r: u64)
    ensures
        r == name_in(low_word, high_word),
{
    low_half(low_word) as u64 + low_half(high_word) as u64 * 0x1_0000_0000
}

fn offers(f: u32) -> (r: bool)
    ensures
        r == is_offered(f),
{
    f == ERROR || f == SUCCESS || f == VERSION || f == FEATURES || f == RXTX_MAP || f == RXTX_UNMAP || f == RX_RELEASE || f == PARTITION_INFO_GET || f
        == ID_GET || f == SPM_ID_GET || f == DIRECT_REQ || f == DIRECT_RESP || f == MEM_SHARE || f == MEM_RECLAIM || f == MEM_FRAG_RX || f == MEM_FRAG_TX
}

fn is_for_us(x: &[u64; 8]) -> (r: bool)
    ensures
        r == asks_for_us(x@),
{
    let (a, b, c, d) = (low_half(x[1]), low_half(x[2]), low_half(x[3]), low_half(x[4]));
    a == 0 && b == 0 && c == 0 && d == 0 || a == low_half(PARTITIONS[1]) && b == high_half(PARTITIONS[1]) && c == low_half(PARTITIONS[2]) && d
        == high_half(PARTITIONS[2])
}

impl Spmc {
    pub closed spec fn kernel(&self) -> Kernel {
        self.endpoint.kernel()
    }

    pub closed spec fn whole(&self) -> Whole {
        Whole { kernel: self.endpoint.kernel(), book: self.shares@, boxes: self.boxes }
    }

    pub closed spec fn tables(&self) -> Spaces {
        self.endpoint.tables()
    }

    /// How often the entry of the window was written, see `machine::in_step`.
    pub closed spec fn changes(&self) -> nat {
        self.endpoint.window_spec().changes()
    }

    /// The shares that the endpoint can count on, with their pages.
    pub closed spec fn sure(&self) -> Sure {
        sure_shares(self.endpoint.kernel(), &self.shares)
    }

    /// The shares, for what the book does not say: counters and room.
    pub closed spec fn table(&self) -> Shares {
        self.shares
    }

    /// The same in two ways.
    pub proof fn table_has_the_book(&self)
        ensures
            self.table()@ == self.whole().book,
            self.whole().kernel == self.kernel(),
    {
    }

    /// Between two steps, for the caller.
    pub closed spec fn ready<H: Hardware>(&self, hw: &H) -> bool {
        let k = self.endpoint.kernel().known;
        &&& self.endpoint.ready(hw) && self.shares.wf()
        &&& k.started && k.ffa ==> self.endpoint.is_ready_with(hw, &self.shares)
        &&& !k.started ==> self.shares@ == no_shares() && self.boxes is None
        &&& self.boxes matches Some(b) ==> k.ram.normal(b.tx) && k.ram.normal(b.rx) && b.tx != b.rx
    }

    /// As it lies in static memory before `start`.
    pub closed spec fn is_empty(&self) -> bool {
        self.endpoint.whole() && !self.endpoint.kernel().known.started && self.shares.wf() && self.shares@ == no_shares() && self.boxes is None
    }

    pub const fn empty() -> (r: Self)
        ensures
            r.is_empty(),
    {
        Spmc { endpoint: Adapter::empty(), shares: Shares::empty(), boxes: None }
    }

    /// So `start` can be called, whatever the hardware did before.
    pub proof fn empty_is_ready<H: Hardware>(&self, hw: &H)
        requires
            self.is_empty(),
        ensures
            self.ready(hw),
            !self.kernel().known.started,
    {
    }

    /// `ready` for others.
    pub proof fn ready_is_between_steps<H: Hardware>(&self, hw: &H)
        requires
            self.ready(hw),
            self.kernel().known.started,
        ensures
            self.whole().kernel == self.kernel(),
            between_steps(self.kernel()),
            free_pages_are_clear(self.kernel().calls.world, hw.log()),
            self.whole().boxes matches Some(b) ==> self.kernel().known.ram.normal(b.tx) && self.kernel().known.ram.normal(b.rx) && b.tx != b.rx,
            self.kernel().known.ffa ==> held_agrees(self.kernel().known, self.whole().book.held) && few_shares(self.kernel()),
    {
        if self.kernel().known.ffa {
            agreement_is_of_the_book(self.kernel().known, &self.shares);
        }
    }

    /// With a free thread there is always room for the shares of one more message. So the endpoint can count on each share that
    /// Linux has, or that a handle makes up, if it is normal memory. For `message_has_room` and `parameter_has_room`.
    pub proof fn share_is_sure<H: Hardware>(&self, hw: &H, core: usize, id: u64)
        requires
            self.ready(hw),
            self.kernel().known.started && self.kernel().known.ffa,
            can_sweep(self.kernel(), core),
            pages_of(self.whole().book, id) matches Some(p) && p.len() <= MOST_PAGES && forall|i: int| 0 <= i < p.len() ==> self.kernel().known.ram.normal(#[trigger] p[i]),
        ensures
            self.sure()(id) == pages_of(self.whole().book, id),
    {
        let k = self.endpoint.kernel();
        self.shares.what_can_be_retrieved(id);
        agreement_is_of_the_book(k.known, &self.shares);
        fewer_than_kept(k, self.shares@.held.dom());
        self.shares.room_is_what_is_left();
        assert(self.sure()(id) == sure_share(k, &self.shares, id));
        self.shares.names_are_no_zero(id);
    }

    /// For the addresses that `start` and TTBR1_EL1 need.
    pub fn endpoint(&self) -> &Adapter {
        &self.endpoint
    }

    /// `ffa` says which dispatcher TF-A has. It counts for ever.
    pub fn start<H: Hardware>(
        &mut self,
        ffa: bool,
        map: RamMap,
        leaf_at: u64,
        built_in: BuiltIn,
        tables: u64,
        pool: u64,
        kernel: u64,
        image: (u64, u64),
        hw: &mut H,
    ) -> (r: bool)
        requires
            old(self).ready(old(hw)),
            !old(self).kernel().known.started,
            map.wf(),
        ensures
            final(self).ready(final(hw)),
            r == final(self).kernel().known.started,
            r ==> final(self).kernel().known.ffa == ffa && final(self).kernel().known.ram == map@ && final(self).kernel().calls.built_in == built_in,
            // No share and no buffers.
            final(self).whole().book == no_shares() && final(self).whole().boxes is None,
    {
        // The shares are empty already. To make new ones here would put a large value on the stack.
        let r = self.endpoint.start_all(ffa, map, leaf_at, built_in, tables, pool, kernel, image, hw);
        proof {
            if r {
                none_taken(self.endpoint.kernel());
            }
        }
        r
    }

    /// By SMC: a yielding call. The first four registers go into x1 to x4 for TF-A.
    pub fn smc<G: Glue, H: Hardware>(&mut self, core: usize, x: [u64; 8], frame: &mut Frame, glue: &mut G, hw: &mut H) -> (r: Step)
        requires
            old(self).ready(old(hw)),
            !old(self).kernel().known.ffa,
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).ready(final(hw)),
            keeps_way(old(self).kernel(), final(self).kernel()),
            final(self).whole() == (Whole { kernel: final(self).kernel(), ..old(self).whole() }),
            final(self).table().given() == old(self).table().given(),
            exists|next: Next| #[trigger] passes_on_four(r, next) && enters(
                old(self).kernel(),
                core,
                x,
                *final(frame),
                final(self).kernel(),
                since(old(glue).past(), final(glue).past()),
                next,
                final(self).tables(),
            ),
            step_keeps(old(self).kernel(), final(self).kernel(), core, way_of(r), *final(frame), old(hw).log(), final(hw).log()),
            moves_nothing(added_log(old(hw).log(), final(hw).log())),
            in_order(old(glue).past(), final(glue).past(), old(self).changes(), final(self).changes()),
    {
        let ghost a = self.kernel();
        let next = self.endpoint.enter(core, x, frame, glue, hw);
        proof {
            enters_keeps_way(a, core, x, *frame, self.kernel(), since(old(glue).past(), glue.past()), next, self.tables());
        }
        Self::four(next)
    }

    /// By FF-A: whatever TF-A brings behind our `smc`, also its own messages.
    pub fn call<G: Glue, H: Hardware>(&mut self, core: usize, x: [u64; 8], frame: &mut Frame, glue: &mut G, hw: &mut H) -> (r: Step)
        requires
            old(self).ready(old(hw)),
            old(self).kernel().known.started && old(self).kernel().known.ffa,
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).ready(final(hw)),
            keeps_way(old(self).kernel(), final(self).kernel()),
            called(
                old(self).whole(),
                old(self).sure(),
                core,
                x@,
                *final(frame),
                since(old(glue).past(), final(glue).past()),
                final(self).whole(),
                r,
                final(self).tables(),
            ),
            step_keeps(old(self).kernel(), final(self).kernel(), core, way_of(r), *final(frame), old(hw).log(), final(hw).log()),
            moves_nothing(added_log(old(hw).log(), final(hw).log())),
            in_order(old(glue).past(), final(glue).past(), old(self).changes(), final(self).changes()),
            numbers_well(old(self), final(self), x@, since(old(glue).past(), final(glue).past()), r),
    {
        let direct = low_half(x[0]) == DIRECT_REQ && low_half(x[1]) == FROM_LINUX && low_half(x[2]) == 0;
        if direct && low_half(x[3]) == CALLS {
            return self.message(core, x, frame, glue, hw);
        }
        if direct && low_half(x[3]) == RESUMES {
            return self.resume(core, x, frame, glue, hw);
        }
        let ghost a = self.kernel();
        let q = self.manage::<G, H>(x, glue, Ghost(hw));
        proof {
            nothing_done(a, core, *frame, hw.log());
            assert(managed(old(self).whole(), x@, since(old(glue).past(), glue.past()), self.whole(), q));
        }
        let r = Step::Return(answer(q));
        assert(is_answer(r, q));
        r
    }

    /// A call of a client.
    fn message<G: Glue, H: Hardware>(&mut self, core: usize, x: [u64; 8], frame: &mut Frame, glue: &mut G, hw: &mut H) -> (r: Step)
        requires
            old(self).ready(old(hw)),
            old(self).kernel().known.started && old(self).kernel().known.ffa,
            old(glue).past().when.len() == old(glue).past().moved.len(),
            row_of(old(self).whole(), x@) is Calls,
        ensures
            final(self).table().given() == old(self).table().given(),
            final(self).ready(final(hw)),
            keeps_way(old(self).kernel(), final(self).kernel()),
            called(
                old(self).whole(),
                old(self).sure(),
                core,
                x@,
                *final(frame),
                since(old(glue).past(), final(glue).past()),
                final(self).whole(),
                r,
                final(self).tables(),
            ),
            step_keeps(old(self).kernel(), final(self).kernel(), core, way_of(r), *final(frame), old(hw).log(), final(hw).log()),
            moves_nothing(added_log(old(hw).log(), final(hw).log())),
            in_order(old(glue).past(), final(glue).past(), old(self).changes(), final(self).changes()),
    {
        hide(messaged);
        hide(step_keeps);
        let ghost before = self.shares;
        let ghost a = self.kernel();
        let next = self.endpoint.message(core, name(x[4], x[5]), low_half(x[6]), frame, glue, hw, &mut self.shares);
        proof {
            rest_is_the_book(&before, &self.shares);
            way_does_not_matter(a, self.kernel(), core, next, *frame, old(hw).log(), hw.log());
            if !can_sweep(a, core) {
                held_follows_the_registry(a.known, &before, &self.shares);
            }
        }
        Self::reply(next)
    }

    /// Linux resumes a call.
    fn resume<G: Glue, H: Hardware>(&mut self, core: usize, x: [u64; 8], frame: &mut Frame, glue: &mut G, hw: &mut H) -> (r: Step)
        requires
            old(self).ready(old(hw)),
            old(self).kernel().known.started && old(self).kernel().known.ffa,
            old(glue).past().when.len() == old(glue).past().moved.len(),
            row_of(old(self).whole(), x@) is Resumes,
        ensures
            final(self).table().given() == old(self).table().given(),
            final(self).ready(final(hw)),
            keeps_way(old(self).kernel(), final(self).kernel()),
            called(
                old(self).whole(),
                old(self).sure(),
                core,
                x@,
                *final(frame),
                since(old(glue).past(), final(glue).past()),
                final(self).whole(),
                r,
                final(self).tables(),
            ),
            step_keeps(old(self).kernel(), final(self).kernel(), core, way_of(r), *final(frame), old(hw).log(), final(hw).log()),
            moves_nothing(added_log(old(hw).log(), final(hw).log())),
            in_order(old(glue).past(), final(glue).past(), old(self).changes(), final(self).changes()),
    {
        hide(resumed_by);
        hide(step_keeps);
        let ghost before = self.shares;
        let ghost a = self.kernel();
        let next = self.endpoint.go_on(core, low_half(x[7]), frame, glue, hw, &mut self.shares);
        proof {
            rest_is_the_book(&before, &self.shares);
            way_does_not_matter(a, self.kernel(), core, next, *frame, old(hw).log(), hw.log());
        }
        Self::reply(next)
    }

    /// S-EL0 has stopped, by either way.
    pub fn trap<G: Glue, H: Hardware>(&mut self, core: usize, trap: Trap, frame: &mut Frame, glue: &mut G, hw: &mut H) -> (r: Step)
        requires
            old(self).ready(old(hw)),
            old(self).kernel().known.started,
            in_user(old(self).kernel(), core),
            old(glue).past().when.len() == old(glue).past().moved.len(),
        ensures
            final(self).ready(final(hw)),
            keeps_way(old(self).kernel(), final(self).kernel()),
            final(self).table().given() == old(self).table().given(),
            has_stopped(old(self).whole(), core, trap, *old(frame), *final(frame), final(self).whole(), since(old(glue).past(), final(glue).past()),
                added_log(old(hw).log(), final(hw).log()), r, final(self).tables()),
            step_keeps(old(self).kernel(), final(self).kernel(), core, way_of(r), *final(frame), old(hw).log(), final(hw).log()),
            in_order(old(glue).past(), final(glue).past(), old(self).changes(), final(self).changes()),
    {
        hide(stopped_by);
        hide(trapped);
        hide(step_keeps);
        let ghost before = self.shares;
        let ghost a = self.kernel();
        let ghost f = *frame;
        if !self.endpoint.by_ffa() {
            let next = self.endpoint.trap(core, trap, frame, glue, hw);
            proof {
                trap_keeps_shares(a, core, trap, f, *frame, self.kernel(), since(old(glue).past(), glue.past()), added_log(old(hw).log(), hw.log()), next, self.tables());
                assert(step_keeps(a, self.kernel(), core, next, *frame, old(hw).log(), hw.log()));
                way_does_not_matter(a, self.kernel(), core, next, *frame, old(hw).log(), hw.log());
            }
            return Self::four(next);
        }
        let next = self.endpoint.stopped(core, trap, frame, glue, hw, &mut self.shares);
        proof {
            rest_is_the_book(&before, &self.shares);
            way_does_not_matter(a, self.kernel(), core, next, *frame, old(hw).log(), hw.log());
        }
        Self::reply(next)
    }

    fn reply(next: Next) -> (r: Step)
        ensures
            passes_on(r, next),
            r is User <==> next is User,
    {
        match next {
            Next::Return(w) => {
                let v = tell(w);
                let r = Step::Return(answer(Answer::Reply { w: v }));
                assert(is_answer(r, Answer::Reply { w: v }));
                r
            },
            Next::User { ttbr } => Step::User { ttbr },
        }
    }

    fn four(next: Next) -> (r: Step)
        ensures
            passes_on_four(r, next),
            r is User <==> next is User,
            next is User ==> way_of(r) == next,
    {
        match next {
            Next::Return(w) => {
                let y = [w[0] as u64, w[1] as u64, w[2] as u64, w[3] as u64, 0, 0, 0, 0];
                assert(y@ =~= seq![w[0] as u64, w[1] as u64, w[2] as u64, w[3] as u64, 0, 0, 0, 0]);
                Step::Return(y)
            },
            Next::User { ttbr } => Step::User { ttbr },
        }
    }
}

/// What is not for the endpoint. All of these keep the kernel as it is.
impl Spmc {
    /// `managed`, and the rest of the contract of `call`.
    spec fn manages<H: Hardware>(&self, z: &Self, x: [u64; 8], start: Past, now: Past, hw: &H, q: Answer) -> bool {
        &&& z.ready(hw) && z.kernel() == self.kernel() && z.tables() == self.tables()
        &&& managed(self.whole(), x@, since(start, now), z.whole(), q)
        &&& if row_of(self.whole(), x@) is Shares { shared_well(self, z, x@, since(start, now), q) } else { z.table().given() == self.table().given() }
        &&& in_order(start, now, self.changes(), z.changes())
    }

    spec fn can_manage<H: Hardware>(&self, hw: &H, past: Past) -> bool {
        &&& self.ready(hw) && self.kernel().known.started && self.kernel().known.ffa
        &&& past.when.len() == past.moved.len()
    }

    fn manage<G: Glue, H: Hardware>(&mut self, x: [u64; 8], glue: &mut G, hw: Ghost<&H>) -> (q: Answer)
        requires
            old(self).can_manage(hw@, old(glue).past()),
            !(row_of(old(self).whole(), x@) is Calls) && !(row_of(old(self).whole(), x@) is Resumes),
        ensures
            old(self).manages(final(self), x, old(glue).past(), final(glue).past(), hw@, q),
    {
        let f = low_half(x[0]);
        if f == RXTX_MAP {
            self.map_boxes::<G, H>(x, glue, hw)
        } else if f == RXTX_UNMAP {
            self.unmap_boxes::<G, H>(x, glue, hw)
        } else if f == PARTITION_INFO_GET {
            self.list_partitions::<G, H>(x, glue, hw)
        } else if f == MEM_SHARE {
            self.share::<G, H>(x, glue, hw)
        } else if f == MEM_FRAG_TX {
            self.share_more::<G, H>(x, glue, hw)
        } else if f == MEM_RECLAIM {
            self.reclaim::<G, H>(x, glue, hw)
        } else if f == DIRECT_REQ && low_half(x[1]) == FROM_TF_A && low_half(x[2]) == ASKS_VERSION {
            // A new start of Linux. The buffers of the old one would be in its way.
            self.forget::<G, H>(x, glue, hw);
            Answer::Version
        } else {
            let q = if f == DIRECT_REQ { self.answer_direct(x) } else { self.answer_plain(x) };
            proof {
                nothing_moved(glue.past(), self.changes());
            }
            q
        }
    }

    /// The buffers, and a share of which fragments are missing.
    fn forget<G: Glue, H: Hardware>(&mut self, x: [u64; 8], glue: &G, hw: Ghost<&H>)
        requires
            old(self).can_manage(hw@, glue.past()),
        ensures
            final(self).ready(hw@) && final(self).kernel() == old(self).kernel() && final(self).tables() == old(self).tables(),
            final(self).whole() == (Whole { boxes: None, book: Book { part: None, ..old(self).whole().book }, ..old(self).whole() }),
            final(self).table().given() == old(self).table().given(),
            in_order(glue.past(), glue.past(), old(self).changes(), final(self).changes()),
            since(glue.past(), glue.past()).len() == 0,
    {
        let ghost before = self.shares;
        self.boxes = None;
        self.shares.drop_unfinished();
        proof {
            promise_keeps_agreement(self.endpoint.kernel().known, &before, &self.shares);
            nothing_moved(glue.past(), self.changes());
        }
    }

    fn answer_direct(&self, x: [u64; 8]) -> (q: Answer)
        requires
            self.shape(),
            direct_row(self.whole(), x@) is Says,
        ensures
            direct_row(self.whole(), x@) == Row::Says(q),
    {
        let w3 = low_half(x[3]);
        if low_half(x[1]) == FROM_TF_A {
            return if low_half(x[2]) == ASKS_POWER { Answer::PowerDone } else { Answer::Failed { code: NOT_SUPPORTED } };
        }
        if low_half(x[1]) != FROM_LINUX || low_half(x[2]) != 0 {
            return Answer::Failed { code: INVALID_PARAMETERS };
        }
        let w = if w3 == ASKS_API {
            [1, 0, 0, 0, 0]
        } else if w3 == ASKS_OS {
            [0, 1, 0, 0, 0]
        } else if w3 == ASKS_CAPABILITIES {
            [0, 4, 1, 0, 0]
        } else if w3 == UNREGISTERS {
            if self.endpoint.uses(name(x[4], x[5])) { [0xffff_fffc, 0, 0, 0, 0] } else { [0, 0, 0, 0, 0] }
        } else {
            [0xffff_0006, 0, 0, 0, 0]
        };
        Answer::Reply { w }
    }

    fn answer_plain(&self, x: [u64; 8]) -> (q: Answer)
        requires
            row_of(self.whole(), x@) is Says,
            ![DIRECT_REQ, RXTX_MAP, RXTX_UNMAP, PARTITION_INFO_GET, MEM_SHARE, MEM_FRAG_TX, MEM_RECLAIM]@.contains(low(x[0])),
        ensures
            row_of(self.whole(), x@) == Row::Says(q),
    {
        let f = low_half(x[0]);
        if f == INTERRUPT {
            Answer::Resume
        } else if f == FEATURES && offers(low_half(x[1])) || f == RX_RELEASE && self.boxes.is_some() {
            Answer::Done
        } else if f == RX_RELEASE {
            Answer::Failed { code: DENIED }
        } else {
            Answer::Failed { code: NOT_SUPPORTED }
        }
    }

    fn map_boxes<G: Glue, H: Hardware>(&mut self, x: [u64; 8], glue: &G, hw: Ghost<&H>) -> (q: Answer)
        requires
            old(self).can_manage(hw@, glue.past()),
            low(x[0]) == RXTX_MAP,
        ensures
            old(self).manages(final(self), x, glue.past(), glue.past(), hw@, q),
    {
        proof {
            nothing_moved(glue.past(), self.changes());
        }
        let (tx, rx) = (x[1], x[2]);
        if self.boxes.is_some() {
            return Answer::Failed { code: DENIED };
        }
        let map = self.endpoint.memory();
        if !map.is_normal(tx) || !map.is_normal(rx) || tx == rx || low_half(x[3]) != 1 {
            return Answer::Failed { code: INVALID_PARAMETERS };
        }
        self.boxes = Some(Boxes { tx, rx });
        Answer::Done
    }

    fn unmap_boxes<G: Glue, H: Hardware>(&mut self, x: [u64; 8], glue: &G, hw: Ghost<&H>) -> (q: Answer)
        requires
            old(self).can_manage(hw@, glue.past()),
            low(x[0]) == RXTX_UNMAP,
        ensures
            old(self).manages(final(self), x, glue.past(), glue.past(), hw@, q),
    {
        proof {
            nothing_moved(glue.past(), self.changes());
        }
        if self.boxes.is_none() {
            return Answer::Failed { code: INVALID_PARAMETERS };
        }
        self.forget::<G, H>(x, glue, hw);
        Answer::Done
    }

    fn list_partitions<G: Glue, H: Hardware>(&mut self, x: [u64; 8], glue: &mut G, hw: Ghost<&H>) -> (q: Answer)
        requires
            old(self).can_manage(hw@, old(glue).past()),
            low(x[0]) == PARTITION_INFO_GET,
        ensures
            old(self).manages(final(self), x, old(glue).past(), final(glue).past(), hw@, q),
    {
        proof {
            nothing_moved(glue.past(), self.changes());
        }
        let w5 = low_half(x[5]);
        if !is_for_us(&x) || w5 > 1 {
            return Answer::Failed { code: INVALID_PARAMETERS };
        }
        if w5 == 1 {
            return Answer::Count;
        }
        let rx = match self.boxes {
            Some(b) => b.rx,
            None => return Answer::Failed { code: INVALID_PARAMETERS },
        };
        let ghost start = glue.past();
        self.endpoint.write_page(rx, &PARTITIONS, glue, hw);
        assert(since(start, glue.past()) =~= seq![Moved::Write { page: rx, offset: 0, words: PARTITIONS@ }]);
        Answer::Listed
    }

    fn share<G: Glue, H: Hardware>(&mut self, x: [u64; 8], glue: &mut G, hw: Ghost<&H>) -> (q: Answer)
        requires
            old(self).can_manage(hw@, old(glue).past()),
            low(x[0]) == MEM_SHARE,
        ensures
            old(self).manages(final(self), x, old(glue).past(), final(glue).past(), hw@, q),
    {
        proof {
            nothing_moved(glue.past(), self.changes());
        }
        let (total, here) = (low_half(x[1]), low_half(x[2]));
        let tx = match self.boxes {
            Some(b) if x[3] == 0 && low_half(x[4]) == 0 && here <= PAGE as u32 && here % 16 == 0 && here <= total => b.tx,
            _ => return Answer::Failed { code: INVALID_PARAMETERS },
        };
        let ghost start = glue.past();
        let _read = self.endpoint.read_page(tx, here as usize / 8, glue, hw);
        let ghost before = self.shares;
        let ghost w = self.endpoint.copy_spec();
        let s = self.shares.begin(self.endpoint.copied(), total, here, self.endpoint.memory());
        proof {
            assert(since(start, glue.past()) =~= seq![Moved::Read { page: tx, offset: 0, words: w.take(here as int / 8) }]);
            promise_keeps_agreement(self.endpoint.kernel().known, &before, &self.shares);
            assert(copied_from(tx, here, w, since(start, glue.past())));
            let (a, z) = (old(self).whole(), self.whole());
            assert(z == Whole { book: z.book, ..a });
            assert(begun(a.book, w, total, here, a.kernel.known.ram, z.book, s));
            share_is_managed(a, x@, since(start, glue.past()), z, w, s);
            assert(shared_well(old(self), self, x@, since(start, glue.past()), answer_to(s)));
        }
        Self::hears(s)
    }

    fn share_more<G: Glue, H: Hardware>(&mut self, x: [u64; 8], glue: &mut G, hw: Ghost<&H>) -> (q: Answer)
        requires
            old(self).can_manage(hw@, old(glue).past()),
            low(x[0]) == MEM_FRAG_TX,
        ensures
            old(self).manages(final(self), x, old(glue).past(), final(glue).past(), hw@, q),
    {
        proof {
            nothing_moved(glue.past(), self.changes());
        }
        let here = low_half(x[3]);
        let tx = match self.boxes {
            Some(b) if low_half(x[4]) == 0 && 16 <= here && here <= PAGE as u32 && here % 16 == 0 => b.tx,
            _ => return Answer::Failed { code: INVALID_PARAMETERS },
        };
        let id = name(x[1], x[2]);
        let ghost start = glue.past();
        let _read = self.endpoint.read_page(tx, here as usize / 8, glue, hw);
        let ghost before = self.shares;
        let ghost w = self.endpoint.copy_spec();
        let s = self.shares.go_on(id, self.endpoint.copied(), here, self.endpoint.memory());
        proof {
            assert(since(start, glue.past()) =~= seq![Moved::Read { page: tx, offset: 0, words: w.take(here as int / 8) }]);
            promise_keeps_agreement(self.endpoint.kernel().known, &before, &self.shares);
            assert(copied_from(tx, here, w, since(start, glue.past())));
            let (a, z) = (old(self).whole(), self.whole());
            assert(z == Whole { book: z.book, ..a });
            assert(went_on(a.book, id, w, here, a.kernel.known.ram, z.book, s));
            fragment_is_managed(a, x@, since(start, glue.past()), z, w, s);
        }
        Self::hears(s)
    }

    fn reclaim<G: Glue, H: Hardware>(&mut self, x: [u64; 8], glue: &G, hw: Ghost<&H>) -> (q: Answer)
        requires
            old(self).can_manage(hw@, glue.past()),
            low(x[0]) == MEM_RECLAIM,
        ensures
            old(self).manages(final(self), x, glue.past(), glue.past(), hw@, q),
    {
        proof {
            nothing_moved(glue.past(), self.changes());
        }
        if low_half(x[3]) != 0 {
            return Answer::Failed { code: INVALID_PARAMETERS };
        }
        let id = name(x[1], x[2]);
        let ghost before = self.shares;
        let r = self.shares.reclaim(id);
        proof {
            promise_keeps_agreement(self.endpoint.kernel().known, &before, &self.shares);
            let (a, z) = (old(self).whole(), self.whole());
            assert(z == Whole { book: z.book, ..a });
            assert(reclaimed(a.book, id, z.book, r));
            reclaim_is_managed(a, x@, since(glue.past(), glue.past()), z, r);
        }
        match r {
            Ok(_) => Answer::Done,
            Err(code) => Answer::Failed { code },
        }
    }

    fn hears(s: Shared) -> (q: Answer)
        ensures
            q == answer_to(s),
    {
        match s {
            Shared::Done { id } => Answer::Shared { id },
            Shared::More { id, sent } => Answer::More { id, sent },
            Shared::Refused { code } => Answer::Failed { code },
        }
    }

    /// What `uses` needs.
    spec fn shape(&self) -> bool {
        self.endpoint.whole()
    }
}

/// What the book does not say of a share: it is refused for want of memory only if the table is full, and its handle has the next
/// number.
pub open spec fn shared_well(a: &Spmc, z: &Spmc, x: Seq<u64>, m: Seq<Moved>, q: Answer) -> bool {
    row_of(a.whole(), x) matches Row::Shares { tx, total, here } && exists|w: Seq<u64>, s: Shared|
        copied_from(tx, here, w, m) && #[trigger] begun(a.whole().book, w, total, here, a.whole().kernel.known.ram, z.whole().book, s) && q == answer_to(s)
            && refused_only_if_full(&a.table(), w, total, here, s) && numbered(a.table().given(), z.table().given(), s)
}

/// The counters for handles move only when Linux shares, and then as `shared_well` says.
pub open spec fn numbers_well(a: &Spmc, z: &Spmc, x: Seq<u64>, m: Seq<Moved>, r: Step) -> bool {
    if row_of(a.whole(), x) is Shares {
        exists|q: Answer| #[trigger] is_answer(r, q) && shared_well(a, z, x, m, q)
    } else {
        z.table().given() == a.table().given()
    }
}

proof fn share_is_managed(a: Whole, x: Seq<u64>, m: Seq<Moved>, z: Whole, w: Seq<u64>, s: Shared)
    requires
        z == (Whole { book: z.book, ..a }),
        row_of(a, x) matches Row::Shares { tx, total, here } && copied_from(tx, here, w, m) && begun(a.book, w, total, here, a.kernel.known.ram, z.book, s),
    ensures
        managed(a, x, m, z, answer_to(s)),
{
}

proof fn fragment_is_managed(a: Whole, x: Seq<u64>, m: Seq<Moved>, z: Whole, w: Seq<u64>, s: Shared)
    requires
        z == (Whole { book: z.book, ..a }),
        row_of(a, x) matches Row::SendsMore { tx, id, here } && copied_from(tx, here, w, m) && went_on(a.book, id, w, here, a.kernel.known.ram, z.book, s),
    ensures
        managed(a, x, m, z, answer_to(s)),
{
}

proof fn reclaim_is_managed(a: Whole, x: Seq<u64>, m: Seq<Moved>, z: Whole, r: Result<(), i32>)
    requires
        z == (Whole { book: z.book, ..a }) && m.len() == 0,
        row_of(a, x) matches Row::Reclaims { id } && reclaimed(a.book, id, z.book, r),
    ensures
        managed(a, x, m, z, match r {
            Ok(_) => Answer::Done,
            Err(code) => Answer::Failed { code },
        }),
{
}

proof fn nothing_moved(a: Past, n: nat)
    requires
        a.when.len() == a.moved.len(),
    ensures
        in_order(a, a, n, n),
        since(a, a).len() == 0,
{
    nothing_moves(a, n);
}

} // verus!
