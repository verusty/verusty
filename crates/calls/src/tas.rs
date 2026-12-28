//! The TA, its service, their sessions, and what each thread does in them.
//!
//! `begin`, `go_on` and `trap` find out what has to be done. Then one function does it: events of the core, spaces,
//! what is kept of the call, registers, in this order. Each of them ends with the proof that `fits` holds again.
use crate::calls::*;
use crate::events::*;
use crate::jobs::*;
#[cfg(verus_only)]
use crate::proofs::*;
use crate::registers::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use verusty_core::invariant::inv;
use verusty_core::model::*;
use verusty_space::hardware::{Done, Hardware};
use verusty_space::spaces::*;
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

/// What is kept of a session, which always belongs to the built-in TA.
#[derive(Clone, Copy)]
struct Kept {
    word: u64,
    handle: u32,
}

pub struct Tas {
    built_in: BuiltIn,
    spaces: Spaces,
    jobs: Jobs,
    sessions: [Option<Kept>; SESSIONS],
    instance: Option<u32>,
}

/// What a step added to the log.
pub open spec fn added(a: Seq<Done>, b: Seq<Done>) -> Seq<Done> {
    b.skip(a.len() as int)
}

spec fn sessions_of(s: Seq<Option<Kept>>, owner: [u64; 2]) -> Seq<Option<Session>> {
    Seq::new(
        SESSIONS as nat,
        |o: int| match s[o] {
            Some(k) => Some(Session { owner, word: k.word, handle: k.handle }),
            None => None,
        },
    )
}

/// Nothing but the spaces changed.
spec fn only_spaces(a: Tas, b: Tas) -> bool {
    b.built_in == a.built_in && b.jobs == a.jobs && b.sessions == a.sessions && b.instance == a.instance
}

/// What a thread in the TA relies on in later steps, besides `fits`.
spec fn work_is_good(v: Calls, u: int) -> bool {
    match v.work[u] {
        Some(Work { request, stage: Stage::Inside { entry, calling, .. }, .. }) => {
            &&& !too_large(request)
            // An open that makes the TA finds a session afterwards: nobody else can take one meanwhile.
            &&& entry == ENTER_CREATE ==> exists|o: int| 0 <= o < SESSIONS && #[trigger] v.sessions[o] is None
            // The room for the output of the service was checked when the TA called it.
            &&& calling matches Some(c) ==> c.x@[7] <= PAGE && v.world.allows(TA as int, c.x@[6], c.x@[7] as int, true)
        },
        _ => true,
    }
}

/// What the first look at a request says, see `First`.
#[derive(Clone, Copy)]
enum Way {
    Refuse { code: u32 },
    CloseDead { session: usize },
    Wait,
    Create,
    Open,
    Invoke { session: usize },
    Close { session: usize },
}

impl Way {
    spec fn view(self) -> First {
        match self {
            Way::Refuse { code } => First::Refuse { code },
            Way::CloseDead { session } => First::CloseDead { session: session as int },
            Way::Wait => First::Wait,
            Way::Create => First::Go { entry: ENTER_CREATE, session: None },
            Way::Open => First::Go { entry: ENTER_OPEN, session: None },
            Way::Invoke { session } => First::Go { entry: ENTER_INVOKE, session: Some(session as int) },
            Way::Close { session } => First::Go { entry: ENTER_CLOSE, session: Some(session as int) },
        }
    }
}

fn is_too_large(q: &Request) -> (r: bool)
    ensures
        r == too_large(*q),
{
    let mut i: usize = 0;
    while i < PARAMS
        invariant
            i <= PARAMS,
            forall|k: int| 0 <= k < i ==> !(#[trigger] q.param(k) matches Param::Memory { offset, size, .. } && offset % PAGE + size > REGION),
        decreases PARAMS - i,
    {
        if let Param::Memory { offset, size, .. } = param(q, i) {
            if size > REGION || offset % PAGE + size > REGION {
                return true;
            }
        }
        i += 1;
    }
    false
}

impl Tas {
    pub closed spec fn view(&self) -> Calls {
        Calls {
            built_in: self.built_in,
            work: self.jobs@,
            sessions: sessions_of(self.sessions@, self.built_in.uuid),
            instance: self.instance,
            world: self.spaces@,
        }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.spaces.wf()
        &&& self.jobs.wf()
        &&& !self.spaces@.ready ==> forall|u: int| 0 <= u < THREADS ==> #[trigger] self@.work[u] is None
        &&& forall|u: int| 0 <= u < THREADS ==> #[trigger] work_is_good(self@, u)
    }

    proof fn no_work(&self)
        requires
            self.jobs@ == Seq::new(THREADS as nat, |u: int| None::<Work>),
        ensures
            forall|u: int| 0 <= u < THREADS ==> #[trigger] self@.work[u] is None,
            forall|u: int| 0 <= u < THREADS ==> #[trigger] work_is_good(self@, u),
    {
        assert forall|u: int| 0 <= u < THREADS implies #[trigger] work_is_good(self@, u) by {
            assert(self@.work[u] is None);
        }
    }

    /// For static memory.
    pub const fn empty() -> (r: Self)
        ensures
            r.wf(),
            !r@.world.ready,
    {
        let p = Program { image: 0, code: 0, constants: 0, data: 0, zero: 0, stack: 0, entry: 0 };
        let r = Tas {
            built_in: BuiltIn { uuid: [0, 0], ta: p, service: p },
            spaces: Spaces::empty(),
            jobs: Jobs::empty(),
            sessions: [None; SESSIONS],
            instance: None,
        };
        proof {
            r.no_work();
        }
        r
    }

    /// Once, at boot. See `Spaces::start`. False if an address or a program is bad. Then the boot has failed.
    pub fn start<H: Hardware>(&mut self, built_in: BuiltIn, tables: u64, pool: u64, kernel: u64, image: (u64, u64), hw: &mut H) -> (r: bool)
        requires
            old(self).wf(),
            !old(self)@.world.ready,
        ensures
            final(self).wf(),
            // What `start_fits` asks for.
            r ==> {
                &&& final(self)@.built_in == built_in
                &&& final(self)@.work == Seq::new(THREADS as nat, |u: int| None::<Work>)
                &&& final(self)@.sessions == Seq::new(SESSIONS as nat, |o: int| None::<Session>)
                &&& final(self)@.instance is None
                &&& final(self)@.world.sound() && final(self)@.world.ready
                &&& final(self)@.world.pool == pool && final(self)@.world.tables == tables && final(self)@.world.image == image
                &&& forall|s: int| 0 <= s < SPACES ==> #[trigger] final(self)@.world.program[s] is None
                &&& built_in.ta.fits(final(self)@.world.image) && built_in.service.fits(final(self)@.world.image) && built_in.service.zero >= 2
                &&& built_in.ta.own() + built_in.service.own() <= SECURE_PAGES
                &&& free_pages_are_clear(final(self)@.world, final(hw).log())
            },
    {
        let (a, b) = (&built_in.ta, &built_in.service);
        if !program_fits(a, image) || !program_fits(b, image) || b.zero < 2 {
            return false;
        }
        if a.data + a.zero + a.stack + b.data + b.zero + b.stack > SECURE_PAGES {
            return false;
        }
        proof {
            self.spaces.tables_say_the_same();
        }
        let ghost before = self.spaces@;
        if !self.spaces.start(tables, pool, kernel, image, hw) {
            return false;
        }
        self.built_in = built_in;
        self.jobs.forget_all();
        self.sessions = [None; SESSIONS];
        self.instance = None;
        proof {
            self.spaces.tables_say_the_same();
            assert(self@.sessions =~= Seq::new(SESSIONS as nat, |o: int| None::<Session>));
            assert forall|s: int| 0 <= s < SPACES implies #[trigger] self@.world.program[s] is None by {
                assert(before.space_is_sound(s));
            }
            self.no_work();
        }
        true
    }

    /// The tables, for `start` and for the glue.
    pub closed spec fn spaces_view(&self) -> Spaces {
        self.spaces
    }

    pub fn spaces(&self) -> (r: &Spaces)
        ensures
            *r == self.spaces_view(),
            self.wf() ==> r.wf() && r@ == self@.world,
    {
        &self.spaces
    }

    // ---- Spaces and registers, without the table

    /// Both programs get their pages and tables.
    fn build<H: Hardware>(&mut self, hw: &mut H)
        requires
            old(self).spaces.wf(),
            old(self).spaces@.ready,
            old(self).spaces@.program[TA as int] is None && old(self).spaces@.program[SERVICE as int] is None,
            old(self).built_in.ta.fits(old(self).spaces@.image) && old(self).built_in.service.fits(old(self).spaces@.image),
            old(self).built_in.ta.own() + old(self).built_in.service.own() <= SECURE_PAGES,
            free_pages_are_clear(old(self).spaces@, old(hw).log()),
        ensures
            only_spaces(*old(self), *final(self)),
            final(self).spaces.wf(),
            final(self).spaces@ == old(self).spaces@.built(TA as int, old(self).built_in.ta).built(SERVICE as int, old(self).built_in.service),
            final(hw).log() == old(hw).log() + old(self).spaces@.start_of(TA as int, old(self).built_in.ta) + old(self).spaces@.built(
                TA as int,
                old(self).built_in.ta,
            ).start_of(SERVICE as int, old(self).built_in.service),
            final(self).spaces@.sound(),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            hw_good(old(self).spaces@, final(self).spaces@, old(hw).log(), final(hw).log()),
    {
        let ghost a = self.spaces@;
        let ghost log = hw.log();
        proof {
            self.spaces.tables_say_the_same();
            enough_pages(a, self.built_in.ta, self.built_in.service);
        }
        let first = self.spaces.build(TA, &self.built_in.ta, hw);
        let second = self.spaces.build(SERVICE, &self.built_in.service, hw);
        proof {
            self.spaces.tables_say_the_same();
            assert(added(log, hw.log()) =~= a.start_of(TA as int, self.built_in.ta) + a.built(TA as int, self.built_in.ta).start_of(
                SERVICE as int,
                self.built_in.service,
            ));
            built_grows(a, self.built_in.ta, self.built_in.service);
            grown_is_good(a, self.spaces@, log, hw.log());
        }
    }

    /// Both programs are gone: no table entry, no TLB entry, no page, and the pages are clear.
    fn end<H: Hardware>(&mut self, hw: &mut H)
        requires
            old(self).spaces.wf(),
            free_pages_are_clear(old(self).spaces@, old(hw).log()),
        ensures
            only_spaces(*old(self), *final(self)),
            final(self).spaces.wf(),
            final(self).spaces@ == old(self).spaces@.ended(TA as int).ended(SERVICE as int),
            final(self).spaces@.sound(),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            hw_good(old(self).spaces@, final(self).spaces@, old(hw).log(), final(hw).log()),
    {
        let ghost a = self.spaces@;
        let ghost log = hw.log();
        proof {
            self.spaces.tables_say_the_same();
        }
        self.spaces.end(TA, hw);
        self.spaces.end(SERVICE, hw);
        proof {
            self.spaces.tables_say_the_same();
            assert(added(log, hw.log()) =~= a.end_of(TA as int) + a.ended(TA as int).end_of(SERVICE as int));
            both_end(a, log);
        }
    }

    /// Memory of Linux is gone from the TA.
    fn unshare<H: Hardware>(&mut self, hw: &mut H)
        requires
            old(self).spaces.wf(),
            free_pages_are_clear(old(self).spaces@, old(hw).log()),
        ensures
            only_spaces(*old(self), *final(self)),
            final(self).spaces.wf(),
            final(self).spaces@ == old(self).spaces@.unshared(TA as int),
            final(self).spaces@.sound(),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            hw_good(old(self).spaces@, final(self).spaces@, old(hw).log(), final(hw).log()),
    {
        let ghost a = self.spaces@;
        let ghost log = hw.log();
        proof {
            self.spaces.tables_say_the_same();
        }
        self.spaces.unshare(TA, hw);
        proof {
            self.spaces.tables_say_the_same();
            assert(added(log, hw.log()) =~= seq![self.spaces@.flush_of(TA as int)]);
            unshare_is_good(a, log);
        }
    }

    /// The TA sees the memory of its parameters.
    fn share<L: PageList>(&mut self, request: &Request, lists: &[Option<L>; PARAMS], Ghost(w): Ghost<Work>)
        requires
            old(self).spaces.wf(),
            old(self).spaces@.program[TA as int] is Some,
            nothing_shared(old(self).spaces@),
            w.request == *request,
            !too_large(*request),
            lists_are(*request, w.pages, lists@),
            sizes_ready(*request, w.pages),
        ensures
            only_spaces(*old(self), *final(self)),
            final(self).spaces.wf(),
            final(self).spaces@ == shown(old(self).spaces@, w, PLACES as int),
            final(self).spaces@.sound(),
    {
        let ghost a = self.spaces@;
        let ghost before = *self;
        proof {
            self.spaces.tables_say_the_same();
            nothing_shown(a, w);
            assert(a.space_is_sound(TA as int));
        }
        let mut i: usize = 0;
        while i < PARAMS
            invariant
                i <= PARAMS,
                self.spaces.wf(),
                a.program.len() == SPACES && a.shared.len() == SPACES,
                a.program[TA as int] is Some,
                only_spaces(before, *self),
                self.spaces@ == shown(a, w, i as int),
                w.request == *request,
                !too_large(*request),
                lists_are(*request, w.pages, lists@),
                sizes_ready(*request, w.pages),
            decreases PARAMS - i,
        {
            let ghost b = self.spaces@;
            let p = param(request, i);
            if let Param::Memory { obj, offset, size, output, .. } = p {
                if size > 0 {
                    assert(request.param(i as int) is Memory);
                    if let Some(list) = &lists[i] {
                        self.spaces.share(TA, i, list, Ghost(obj as int), offset, size, output);
                    }
                    proof {
                        assert(lists@[i as int] is Some);
                        assert(self.spaces@.shared[TA as int] =~= shown(a, w, i + 1).shared[TA as int]);
                        assert(self.spaces@.shared =~= shown(a, w, i + 1).shared);
                    }
                }
            }
            proof {
                if share_of(w, i as int) is None {
                    assert(self.spaces@.shared[TA as int] =~= shown(a, w, i + 1).shared[TA as int]);
                    assert(self.spaces@.shared =~= shown(a, w, i + 1).shared);
                }
            }
            i += 1;
        }
        proof {
            self.spaces.tables_say_the_same();
        }
    }

    /// The TA is entered: what it may see, what is kept, and its registers.
    fn run<L: PageList>(&mut self, me: usize, request: Request, pages: Ghost<Seq<Seq<u64>>>, lists: &[Option<L>; PARAMS], entry: u64, session: Option<usize>,
        end: Option<(Reply, Ghost<(End, u32)>)>, frame: &mut Frame) -> (r: Todo)
        requires
            old(self).spaces.wf() && old(self).jobs.wf(),
            old(self).spaces@.program[TA as int] is Some,
            old(self).built_in.ta.fits(old(self).spaces@.image),
            nothing_shared(old(self).spaces@),
            me < THREADS,
            end matches Some(e) ==> e.0 == reply_of(request, e.1@.0, e.1@.1),
            !too_large(request),
            lists_are(request, pages@, lists@),
            sizes_ready(request, pages@),
            entry == ENTER_INVOKE || entry == ENTER_CLOSE ==> (session matches Some(o) && MEMORIES <= o < INSTANCE && old(self)@.sessions[o - MEMORIES] is Some),
            entry == ENTER_INVOKE ==> request is Invoke,
        ensures
            r == (Todo::Run { space: TA }),
            final(self).spaces.wf() && final(self).jobs.wf(),
            final(self).built_in == old(self).built_in && final(self).sessions == old(self).sessions && final(self).instance == old(self).instance,
            ({
                let w = entered(request, pages@, entry, as_obj(session), as_end(end));
                &&& final(self)@.work == old(self)@.work.update(me as int, Some(w))
                &&& final(self).spaces@ == if has_params(entry) { shown(old(self).spaces@, w, PLACES as int) } else { old(self).spaces@ }
            }),
            forall|s: int| 0 <= s < SPACES ==> #[trigger] grows(old(self).spaces@, final(self).spaces@, s),
            final(self).spaces@.sound(),
            ta_entered(final(self)@, me as int, *final(frame)),
            is_user(final(frame).pstate),
    {
        let ghost a = self.spaces@;
        let ghost w = entered(request, pages@, entry, as_obj(session), as_end(end));
        proof {
            self.spaces.tables_say_the_same();
            shown_grows(a, w, PLACES as int);
            assert forall|s: int| 0 <= s < SPACES implies #[trigger] grows(a, a, s) by {}
        }
        if entry == ENTER_OPEN || entry == ENTER_INVOKE {
            self.share(&request, lists, Ghost(w));
        }
        let mut word = 0;
        if entry == ENTER_INVOKE || entry == ENTER_CLOSE {
            if let Some(o) = session {
                if let Some(k) = self.sessions[o - MEMORIES] {
                    word = k.word;
                }
            }
        }
        *frame = enter_frame(&self.built_in.ta, Ghost(self.spaces@.image), &request, entry, word);
        self.jobs.enter(me, request, pages, entry, session, end);
        proof {
            assert(self@.work[me as int] == Some(w));
            assert(entry_words(self@, w, entry, as_obj(session)) == words_with(request, entry, word));
        }
        Todo::Run { space: TA }
    }

    /// The thread is out of the TA already. It wakes the next who waits, or answers.
    fn tell(&mut self, Ghost(t): Ghost<State>, me: usize) -> (r: Todo)
        requires
            old(self).wf(),
            fits(t, old(self)@),
            me < THREADS,
            old(self)@.work[me as int] matches Some(w) && w.stage is Tells,
        ensures
            final(self).wf(),
            fits(t, final(self)@),
            final(self)@ == (Calls { work: final(self)@.work, ..old(self)@ }),
            tells(final(self)@, me as int, old(self)@.work[me as int]->0, r),
            forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] same_or_told(old(self)@, final(self)@, u) && (final(self)@.work[u] != old(self)@.work[u]
                ==> r == (Todo::Wake { thread: u as usize })),
            r is Wake || r is Finish,
    {
        let ghost v = self@;
        assert(thread_fits(t, v, me as int));
        let r = self.jobs.tell(me);
        proof {
            assert forall|u: int| 0 <= u < THREADS && u != me implies #[trigger] same_or_told(v, self@, u) && (self@.work[u] != v.work[u] ==> r == (
            Todo::Wake { thread: u as usize })) by {
                assert(self.jobs@[u] == self@.work[u]);
            }
            assert(tells(self@, me as int, v.work[me as int]->0, r));
            telling_fits(t, v, self@, me as int, r);
            assert forall|u: int| 0 <= u < THREADS implies #[trigger] work_is_good(self@, u) by {
                assert(work_is_good(v, u));
                if u != me {
                    assert(same_or_told(v, self@, u));
                } else {
                    assert(!self@.is_inside(u));
                }
            }
        }
        r
    }

    // ---- The start of a call

    /// What becomes of the request. Changes nothing.
    fn look(&self, table: &mut Threads, core: usize, me: usize, request: &Request) -> (way: Way)
        requires
            self.wf() && old(table).wf() && fits(old(table)@, self@),
            runs(old(table)@, core, me),
            self@.work[me as int] is None,
        ensures
            final(table).wf(),
            final(table)@ == old(table)@,
            way.view() == first(old(table)@, self@, *request),
    {
        let ghost t = table@;
        let ghost v = self@;
        let occupied = self.jobs.is_occupied();
        proof {
            assert(thread_fits(t, v, me as int));
            assert(occupied == (t.objs[INSTANCE as int].inside is Some)) by {
                if occupied {
                    let u = choose|u: int| #[trigger] is_at(self.jobs@, u);
                    assert(thread_fits(t, v, u));
                }
                if let Some(u) = t.objs[INSTANCE as int].inside {
                    assert(is_at(self.jobs@, u as int));
                }
            }
        }
        match request {
            Request::Open { uuid, .. } => {
                if uuid[0] != self.built_in.uuid[0] || uuid[1] != self.built_in.uuid[1] {
                    return Way::Refuse { code: ITEM_NOT_FOUND };
                }
                assert(*uuid =~= v.built_in.uuid);
                if is_too_large(request) {
                    return Way::Refuse { code: OUT_OF_MEMORY };
                }
                if occupied {
                    return Way::Wait;
                }
                let mut k: usize = 0;
                while k < SESSIONS && self.sessions[k].is_some()
                    invariant
                        k <= SESSIONS,
                        v == self@,
                        forall|i: int| 0 <= i < k ==> #[trigger] v.sessions[i] is Some,
                    decreases SESSIONS - k,
                {
                    k += 1;
                }
                proof {
                    if k == SESSIONS {
                        assert forall|o: int| MEMORIES <= o < INSTANCE implies #[trigger] t.objs[o].phase != Phase::Free by {
                            assert(session_fits(t, v, o));
                        }
                    } else {
                        assert(session_fits(t, v, k + MEMORIES));
                        assert(t.objs[k + MEMORIES].phase == Phase::Free);
                    }
                }
                if k == SESSIONS {
                    Way::Refuse { code: OUT_OF_MEMORY }
                } else if self.instance.is_none() {
                    Way::Create
                } else {
                    Way::Open
                }
            },
            Request::Invoke { session, .. } => match find_session(table, core, me, *session) {
                None => Way::Refuse { code: BAD_PARAMETERS },
                Some((o, alive)) => if !alive {
                    Way::Refuse { code: TARGET_DEAD }
                } else if is_too_large(request) {
                    Way::Refuse { code: OUT_OF_MEMORY }
                } else if occupied {
                    Way::Wait
                } else {
                    Way::Invoke { session: o }
                },
            },
            Request::Close { session } => match find_session(table, core, me, *session) {
                None => Way::Refuse { code: ITEM_NOT_FOUND },
                Some((o, alive)) => if !alive {
                    Way::CloseDead { session: o }
                } else if occupied {
                    Way::Wait
                } else {
                    Way::Close { session: o }
                },
            },
        }
    }

    /// Before a request goes into the TA, where nobody is.
    spec fn may_go<L: PageList>(&self, table: &Threads, core: usize, me: usize, request: Request, lists: Seq<Option<L>>, pages: Seq<Seq<u64>>, log: Seq<Done>) -> bool {
        &&& self.wf() && table.wf() && fits(table@, self@)
        &&& runs(table@, core, me)
        &&& self@.work[me as int] is None
        &&& table@.objs[INSTANCE as int].inside is None
        &&& !too_large(request)
        &&& params_ready(table@, me as int, request, pages)
        &&& lists_are(request, pages, lists)
        &&& free_pages_are_clear(self@.world, log)
    }

    /// The first open makes the TA, and then runs its `create`.
    fn go_create<L: PageList, H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, request: Request, lists: &[Option<L>; PARAMS],
        pages: Ghost<Seq<Seq<u64>>>, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).may_go(old(table), core, me, request, lists@, pages@, old(hw).log()),
            request is Open,
            old(table)@.objs[INSTANCE as int].phase == Phase::Free,
            some_free(old(table)@),
        ensures
            final(self).wf() && final(table).wf(),
            goes_in(final(self)@, me as int, request, pages@, ENTER_CREATE, None, r, *final(frame)),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost t = table@;
        let ghost v = self@;
        let ghost log = hw.log();
        proof {
            empty_ta(t, v);
            empty_is_alone(t, v, me as int);
            assert(thread_fits(t, v, me as int));
        }
        let handle = create_instance(table, core, me);
        enter_ta(table, core, me);
        self.instance = Some(handle);
        self.build(hw);
        let ghost b = self.spaces@;
        let r = self.run(me, request, pages, lists, ENTER_CREATE, None, None, frame);
        proof {
            let z = table@;
            let y = self@;
            assert(v.world.space_is_sound(SERVICE as int));
            grows_twice(v.world, b, y.world);
            grown_is_good(v.world, y.world, log, hw.log());
            assert forall|o: int| MEMORIES <= o < INSTANCE implies #[trigger] session_fits(z, y, o) by {
                assert(session_fits(t, v, o));
            }
            inside_fits(t, v, z, y, me as int);
            step_from_parts(t, v, z, y, me as int, r, *frame, log, hw.log());
            let o = choose|o: int| MEMORIES <= o < INSTANCE && #[trigger] t.objs[o].phase == Phase::Free;
            assert(session_fits(t, v, o));
            assert(y.sessions[o - MEMORIES] is None);
            self.only_me(v, me as int);
        }
        r
    }

    /// The others are not in the TA, and so rely on nothing.
    proof fn only_me(&self, v: Calls, me: int)
        requires
            forall|u: int| 0 <= u < THREADS && u != me ==> !#[trigger] v.is_inside(u),
            forall|u: int| 0 <= u < THREADS && u != me ==> #[trigger] same_or_told(v, self@, u),
            work_is_good(self@, me),
        ensures
            forall|u: int| 0 <= u < THREADS ==> #[trigger] work_is_good(self@, u),
    {
        assert forall|u: int| 0 <= u < THREADS implies #[trigger] work_is_good(self@, u) by {
            if u != me {
                assert(same_or_told(v, self@, u));
                assert(!v.is_inside(u));
            }
        }
    }

    /// The rest of an open: the thread holds the instance, which is live, and is in it. It gets a session.
    fn open_session<L: PageList>(&mut self, table: &mut Threads, core: usize, me: usize, request: Request, lists: &[Option<L>; PARAMS],
        pages: Ghost<Seq<Seq<u64>>>, frame: &mut Frame) -> (r: (Todo, usize))
        requires
            old(self).spaces.wf() && old(self).jobs.wf(),
            old(self).spaces@.program[TA as int] is Some,
            old(self).built_in.ta.fits(old(self).spaces@.image),
            nothing_shared(old(self).spaces@),
            ready(old(table), core, me),
            some_free(old(table)@),
            old(table)@.objs[INSTANCE as int].phase == Phase::Live,
            old(table)@.threads[me as int].pins[INSTANCE as int],
            request is Open && !too_large(request),
            lists_are(request, pages@, lists@),
            sizes_ready(request, pages@),
        ensures
            final(self).spaces.wf() && final(self).jobs.wf(),
            MEMORIES <= r.1 < INSTANCE,
            old(table)@.objs[r.1 as int].phase == Phase::Free,
            becomes(old(table), final(table), core, me, made(old(table)@, me as int, r.1 as int, Some(INSTANCE))),
            ({
                let (t, v, z, y) = (old(table)@, old(self)@, final(table)@, final(self)@);
                let w = entered(request, pages@, ENTER_OPEN, Some(r.1 as int), None);
                &&& goes_in(y, me as int, request, pages@, ENTER_OPEN, Some(r.1 as int), r.0, *final(frame))
                &&& y.built_in == v.built_in && y.instance == v.instance
                &&& y.work == v.work.update(me as int, Some(w))
                &&& y.world == shown(v.world, w, PLACES as int) && y.world.sound()
                &&& y.sessions.len() == SESSIONS
                &&& y.sessions[r.1 - MEMORIES] matches Some(s) && s.owner == v.built_in.uuid && z.names(s.handle, Kind::Session) && index_of(s.handle) == r.1
                &&& forall|o: int| 0 <= o < SESSIONS && o != r.1 - MEMORIES ==> #[trigger] y.sessions[o] == v.sessions[o]
            }),
            forall|s: int| 0 <= s < SPACES ==> #[trigger] grows(old(self)@.world, final(self)@.world, s),
            is_user(final(frame).pstate),
    {
        let (o, handle) = create_session(table, core, me);
        self.sessions[o - MEMORIES] = Some(Kept { word: 0, handle });
        let r = self.run(me, request, pages, lists, ENTER_OPEN, Some(o), None, frame);
        (r, o)
    }

    /// An open while the TA lives.
    fn go_open<L: PageList, H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, request: Request, lists: &[Option<L>; PARAMS],
        pages: Ghost<Seq<Seq<u64>>>, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).may_go(old(table), core, me, request, lists@, pages@, old(hw).log()),
            request is Open,
            old(table)@.objs[INSTANCE as int].phase == Phase::Live,
            some_free(old(table)@),
        ensures
            final(self).wf() && final(table).wf(),
            exists|o: int| #[trigger] goes_in(final(self)@, me as int, request, pages@, ENTER_OPEN, Some(o), r, *final(frame)) && old(table)@.objs[o].phase == Phase::Free,
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost t = table@;
        let ghost v = self@;
        let ghost log = hw.log();
        proof {
            empty_ta(t, v);
            empty_is_alone(t, v, me as int);
            assert(thread_fits(t, v, me as int));
        }
        if let Some(handle) = self.instance {
            pin(table, core, me, Kind::Instance, handle);
        }
        enter_ta(table, core, me);
        proof {
            let k = choose|k: int| MEMORIES <= k < INSTANCE && #[trigger] t.objs[k].phase == Phase::Free;
            assert(table@.objs[k].phase == Phase::Free);
        }
        let (r, o) = self.open_session(table, core, me, request, lists, pages, frame);
        proof {
            let z = table@;
            let y = self@;
            self.free_is_clear(v, log);
            grown_is_good(v.world, y.world, log, hw.log());
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(z, y, k) by {
                assert(session_fits(t, v, k));
            }
            inside_fits(t, v, z, y, me as int);
            step_from_parts(t, v, z, y, me as int, r, *frame, log, hw.log());
            self.only_me(v, me as int);
        }
        r
    }

    fn go_invoke<L: PageList, H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, request: Request, session: u32, o: usize,
        lists: &[Option<L>; PARAMS], pages: Ghost<Seq<Seq<u64>>>, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).may_go(old(table), core, me, request, lists@, pages@, old(hw).log()),
            request matches Request::Invoke { session: h, .. } && h == session,
            live_session(old(table)@, session) == Some(o as int),
            old(table)@.objs[o as int].parent is Some,
        ensures
            final(self).wf() && final(table).wf(),
            goes_in(final(self)@, me as int, request, pages@, ENTER_INVOKE, Some(o as int), r, *final(frame)),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost t = table@;
        let ghost v = self@;
        let ghost log = hw.log();
        proof {
            table.wf_gives_inv();
            parent_is_instance(t, o as int);
            empty_ta(t, v);
            empty_is_alone(t, v, me as int);
            assert(thread_fits(t, v, me as int));
            assert(session_fits(t, v, o as int));
        }
        pin(table, core, me, Kind::Session, session);
        pin_instance(table, core, me, o);
        enter_ta(table, core, me);
        let r = self.run(me, request, pages, lists, ENTER_INVOKE, Some(o), None, frame);
        proof {
            let z = table@;
            let y = self@;
            self.free_is_clear(v, log);
            grown_is_good(v.world, y.world, log, hw.log());
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(z, y, k) by {
                assert(session_fits(t, v, k));
            }
            inside_fits(t, v, z, y, me as int);
            step_from_parts(t, v, z, y, me as int, r, *frame, log, hw.log());
            self.only_me(v, me as int);
        }
        r
    }

    /// First into the TA, then the session is closed: so it is closed by one thread at most, and never waits half closed.
    fn go_close<L: PageList, H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, request: Request, session: u32, o: usize,
        lists: &[Option<L>; PARAMS], pages: Ghost<Seq<Seq<u64>>>, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).may_go(old(table), core, me, request, lists@, pages@, old(hw).log()),
            request matches Request::Close { session: h } && h == session,
            live_session(old(table)@, session) == Some(o as int),
            old(table)@.objs[o as int].parent is Some,
        ensures
            final(self).wf() && final(table).wf(),
            goes_in(final(self)@, me as int, request, pages@, ENTER_CLOSE, Some(o as int), r, *final(frame)),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost t = table@;
        let ghost v = self@;
        let ghost log = hw.log();
        proof {
            table.wf_gives_inv();
            parent_is_instance(t, o as int);
            empty_ta(t, v);
            empty_is_alone(t, v, me as int);
            assert(thread_fits(t, v, me as int));
            assert(session_fits(t, v, o as int));
        }
        pin(table, core, me, Kind::Session, session);
        pin_instance(table, core, me, o);
        enter_ta(table, core, me);
        unpin_session(table, core, me, o);
        close(table, core, me, session);
        let r = self.run(me, request, pages, lists, ENTER_CLOSE, Some(o), None, frame);
        proof {
            let z = table@;
            let y = self@;
            self.free_is_clear(v, log);
            grown_is_good(v.world, y.world, log, hw.log());
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(z, y, k) by {
                assert(session_fits(t, v, k));
            }
            inside_fits(t, v, z, y, me as int);
            step_from_parts(t, v, z, y, me as int, r, *frame, log, hw.log());
            self.only_me(v, me as int);
        }
        r
    }

    /// Sharing changes no owner.
    proof fn free_is_clear(&self, v: Calls, log: Seq<Done>)
        requires
            free_pages_are_clear(v.world, log),
            self@.world.own == v.world.own,
            self@.world.ready == v.world.ready,
        ensures
            free_pages_are_clear(self@.world, log),
    {
        assert forall|p: int| self@.world.ready && #[trigger] self@.world.is_free(p) implies is_clear(log, p) by {
            assert forall|s: int| 0 <= s < SPACES implies !#[trigger] v.world.owns(s, p) by {
                assert(!self@.world.owns(s, p));
            }
            assert(v.world.is_free(p));
        }
    }

    /// The session of a crashed TA is only a handle. Another call may be in a new instance of the TA meanwhile.
    fn close_dead<H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, session: u32, o: usize, hw: &H)
        requires
            old(self).wf() && old(table).wf() && fits(old(table)@, old(self)@),
            runs(old(table)@, core, me),
            old(self)@.work[me as int] is None,
            live_session(old(table)@, session) == Some(o as int),
            old(table)@.objs[o as int].parent is None,
            free_pages_are_clear(old(self)@.world, hw.log()),
        ensures
            final(self).wf() && final(table).wf(),
            final(table)@.objs[o as int].phase == Phase::Free,
            final(self)@ == (Calls { sessions: old(self)@.sessions.update(o - MEMORIES, None), ..old(self)@ }),
            forall|r: Todo, f: Frame| !(r is Run) ==> #[trigger] step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, f, hw.log(), hw.log()),
    {
        let ghost t = table@;
        let ghost v = self@;
        proof {
            assert(kind_at(o as int) == Kind::Session);
            assert(thread_fits(t, v, me as int));
            assert forall|u: int| 0 <= u < THREADS && u != me implies !(#[trigger] t.threads[u]).pins[o as int] by {
                assert(thread_fits(t, v, u));
            }
        }
        close(table, core, me, session);
        release(table, core, me, o);
        self.sessions[o - MEMORIES] = None;
        proof {
            let z = table@;
            let y = self@;
            assert(y.sessions =~= v.sessions.update(o - MEMORIES, None));
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(z, y, k) by {
                assert(session_fits(t, v, k));
            }
            assert(shared_now(z, y) =~= shared_now(t, v));
            assert forall|u: int| 0 <= u < THREADS && u != me implies #[trigger] is_kept_waiting(z, y, u) by {
                assert(thread_fits(t, v, u));
                if z.objs[INSTANCE as int].inside is None && exists|x: int| 0 <= x < THREADS && #[trigger] has_to_wake(v, x, u) {
                    let x = choose|x: int| 0 <= x < THREADS && #[trigger] has_to_wake(v, x, u);
                    assert(has_to_wake(y, x, u));
                }
            }
            assert(z.threads[me as int].pins =~= t.threads[me as int].pins);
            rest_fits(t, v, z, y, me as int);
            nothing_done(v.world, hw.log());
            assert forall|r: Todo, f: Frame| !(r is Run) implies #[trigger] step_is_good(t, v, z, y, me as int, r, f, hw.log(), hw.log()) by {
                step_from_parts(t, v, z, y, me as int, r, f, hw.log(), hw.log());
            }
            assert forall|u: int| 0 <= u < THREADS implies #[trigger] work_is_good(y, u) by {
                assert(work_is_good(v, u));
                if exists|i: int| 0 <= i < SESSIONS && #[trigger] v.sessions[i] is None {
                    let i = choose|i: int| 0 <= i < SESSIONS && #[trigger] v.sessions[i] is None;
                    assert(y.sessions[i] is None);
                }
            }
        }
    }

    /// The thread did nothing, or began to wait for whoever is in the TA.
    proof fn stays_out(&self, t: State, v: Calls, me: int, r: Todo, f: Frame, log: Seq<Done>)
        requires
            self.spaces.wf() && self.jobs.wf(),
            inv(t) && fits(t, v),
            forall|u: int| 0 <= u < THREADS ==> #[trigger] work_is_good(v, u),
            0 <= me < THREADS,
            v.work[me] is None,
            self@ == v.at(me, self@.work[me]),
            self@.work[me] matches Some(w) ==> w.stage == (Stage::Waits { told: false }) && params_ready(t, me, w.request, w.pages)
                && t.objs[INSTANCE as int].inside is Some && t.threads[me].run != Run::Free,
            free_pages_are_clear(v.world, log),
            !(r is Run),
        ensures
            self.wf(),
            step_is_good(t, v, t, self@, me, r, f, log, log),
    {
        let y = self@;
        assert(thread_fits(t, v, me));
        assert(!v.is_inside(me));
        assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(t, y, k) by {
            assert(session_fits(t, v, k));
        }
        if let Some(u) = t.objs[INSTANCE as int].inside {
            assert(v.is_inside(u as int));
            assert(u != me);
            assert(y.is_inside(u as int));
        }
        assert(shared_now(t, y) =~= shared_now(t, v));
        assert forall|u: int| 0 <= u < THREADS && u != me implies #[trigger] is_kept_waiting(t, y, u) by {
            assert(thread_fits(t, v, u));
            if t.objs[INSTANCE as int].inside is None && exists|x: int| 0 <= x < THREADS && #[trigger] has_to_wake(v, x, u) {
                let x = choose|x: int| 0 <= x < THREADS && #[trigger] has_to_wake(v, x, u);
                assert(has_to_wake(y, x, u));
            }
        }
        rest_fits(t, v, t, y, me);
        nothing_done(v.world, log);
        step_from_parts(t, v, t, y, me, r, f, log, log);
        assert forall|u: int| 0 <= u < THREADS implies #[trigger] work_is_good(y, u) by {
            assert(work_is_good(v, u));
        }
    }

    /// A new call. The thread runs on `core` and has pinned the memory of the parameters.
    pub fn begin<L: PageList, H: Hardware>(&mut self, table: &mut Threads, core: usize, thread: usize, request: Request,
        lists: &[Option<L>; PARAMS], pages: Ghost<Seq<Seq<u64>>>, can_wait: bool, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).wf() && old(table).wf() && fits(old(table)@, old(self)@),
            free_pages_are_clear(old(self)@.world, old(hw).log()),
            core < CORES && thread < THREADS && old(table)@.cores[core as int] == Some(thread),
            old(self)@.work[thread as int] is None,
            params_ready(old(table)@, thread as int, request, pages@),
            lists_are(request, pages@, lists@),
        ensures
            final(self).wf() && final(table).wf(),
            begins(old(table)@, old(self)@, thread as int, request, pages@, can_wait, r, *final(frame), final(table)@, final(self)@),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, thread as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost t = table@;
        let ghost v = self@;
        proof {
            table.wf_gives_inv();
            assert(thread_fits(t, v, thread as int));
            assert(v.at(thread as int, None).work =~= v.work);
        }
        let way = self.look(table, core, thread, &request);
        let goes = match way {
            Way::Refuse { .. } | Way::CloseDead { .. } => false,
            _ => true,
        };
        if goes && !can_wait {
            let r = Todo::Finish(plain(NOT_SUPPORTED));
            proof {
                self.stays_out(t, v, thread as int, r, *frame, hw.log());
            }
            return r;
        }
        match way {
            Way::Refuse { code } => {
                let r = Todo::Finish(plain(code));
                proof {
                    self.stays_out(t, v, thread as int, r, *frame, hw.log());
                }
                r
            },
            Way::CloseDead { session: o } => {
                if let Request::Close { session } = request {
                    self.close_dead(table, core, thread, session, o, hw);
                }
                let r = Todo::Finish(plain(SUCCESS));
                assert(!(r is Run));
                assert(step_is_good(t, v, table@, self@, thread as int, r, *frame, hw.log(), hw.log()));
                r
            },
            Way::Wait => {
                self.jobs.wait(thread, request, pages);
                let r = Todo::Wait;
                proof {
                    assert(self@.work =~= v.work.update(thread as int, self@.work[thread as int]));
                    self.stays_out(t, v, thread as int, r, *frame, hw.log());
                }
                r
            },
            Way::Create => self.go_create(table, core, thread, request, lists, pages, frame, hw),
            Way::Open => {
                proof {
                    empty_ta(t, v);
                }
                self.go_open(table, core, thread, request, lists, pages, frame, hw)
            },
            Way::Invoke { session: o } => {
                if let Request::Invoke { session, .. } = request {
                    self.go_invoke(table, core, thread, request, session, o, lists, pages, frame, hw)
                } else {
                    Todo::Wait
                }
            },
            Way::Close { session: o } => {
                if let Request::Close { session } = request {
                    self.go_close(table, core, thread, request, session, o, lists, pages, frame, hw)
                } else {
                    Todo::Wait
                }
            },
        }
    }

    // ---- Out of the TA

    /// The thread is in the TA, or in the service, and stopped there just now. This is what is kept of its call.
    spec fn stopped_in(&self, table: &Threads, core: usize, me: usize, job: Job, log: Seq<Done>) -> bool {
        &&& self.wf() && table.wf() && fits(table@, self@)
        &&& runs(table@, core, me)
        &&& self.jobs.jobs@[me as int] == Some(job)
        &&& job.at matches At::Inside { stopped, .. } && !stopped
        &&& free_pages_are_clear(self@.world, log)
    }

    /// What `stopped_in` says about the table.
    proof fn is_in(&self, table: &Threads, core: usize, me: usize, job: Job, log: Seq<Done>)
        requires
            self.stopped_in(table, core, me, job, log),
        ensures
            ready(table, core, me) && inv(table@),
            alone(table@, me as int),
            table@.objs[INSTANCE as int].inside == Some(me),
            table@.threads[me as int].pins[INSTANCE as int],
            forall|u: int| 0 <= u < THREADS && u != me ==> !#[trigger] self@.is_inside(u),
            thread_fits(table@, self@, me as int),
            self@.work[me as int] == Some(work_of(job, self.jobs.calling@[me as int], self.jobs.stopped@[me as int])),
            job_is_good(job, self.jobs.calling@[me as int], self.jobs.stopped@[me as int]),
            work_is_good(self@, me as int),
    {
        table.wf_gives_inv();
        assert(self@.work[me as int] == self.jobs@[me as int]);
        assert(thread_fits(table@, self@, me as int));
        empty_is_alone(table@, self@, me as int);
    }

    /// All that the TA lent is given back. The thread puts those who wait on its list and tells the first, or answers.
    fn answer(&mut self, me: usize, job: Job, reply: Reply, end: Ghost<(End, u32)>, Ghost(t): Ghost<State>, Ghost(v): Ghost<Calls>, Ghost(z): Ghost<State>,
        Ghost(log): Ghost<Seq<Done>>, Ghost(now): Ghost<Seq<Done>>) -> (r: Todo)
        requires
            fits(t, v) && inv(z) && shaped(z),
            quiet(t, z, me as int),
            me < THREADS,
            t.objs[INSTANCE as int].inside == Some(me),
            z.objs[INSTANCE as int].inside is None,
            forall|o: int| MEMORIES <= o < OBJECTS ==> !#[trigger] z.threads[me as int].pins[o],
            old(self).spaces.wf() && old(self).jobs.wf(),
            old(self)@.work == v.work && old(self)@.built_in == v.built_in,
            v.work[me as int] matches Some(w) && w.request == job.request && w.pages == job.pages@,
            instance_rests(z, old(self)@),
            forall|o: int| MEMORIES <= o < INSTANCE ==> #[trigger] session_fits(z, old(self)@, o),
            forall|u: int| 0 <= u < THREADS && u != me ==> !#[trigger] v.is_inside(u),
            v.world.ready,
            hw_good(v.world, old(self)@.world, log, now),
            reply == reply_of(job.request, end@.0, end@.1),
            forall|o: int| MEMORIES <= o < INSTANCE ==> #[trigger] session_stays(t, v, z, old(self)@, o) || session_of(v.work[me as int]) == Some(o),
        ensures
            final(self).wf(),
            answers(v, final(self)@, me as int, v.work[me as int]->0, end@.0, end@.1, r),
            final(self)@ == (Calls { work: final(self)@.work, ..old(self)@ }),
            r is Wake || r is Finish,
            forall|f: Frame| #[trigger] step_is_good(t, v, z, final(self)@, me as int, r, f, log, now),
    {
        let ghost before = self@;
        proof {
            self.spaces.tables_say_the_same();
        }
        self.jobs.leave(me, job.request, job.pages, reply, end, Ghost(v));
        let ghost y = self@;
        proof {
            assert(y.sessions.len() == SESSIONS);
            assert forall|o: int| MEMORIES <= o < INSTANCE implies #[trigger] session_fits(z, y, o) by {
                assert(session_fits(z, before, o));
            }
            outside_fits(t, v, z, y, me as int);
            self.only_me(v, me as int);
            assert(self.wf());
        }
        let r = self.tell(Ghost(z), me);
        proof {
            assert forall|u: int| 0 <= u < THREADS && u != me implies #[trigger] same_or_told(v, self@, u) && (self@.work[u] != v.work[u] ==> r == (
            Todo::Wake { thread: u as usize })) by {
                assert(same_or_told(y, self@, u));
                assert(y.work[u] == v.work[u]);
            }
            assert(other_sessions_stay(t, v, z, self@, me as int)) by {
                assert forall|o: int| MEMORIES <= o < INSTANCE implies #[trigger] session_stays(t, v, z, self@, o) || session_of(v.work[me as int])
                    == Some(o) by {
                    assert(session_stays(t, v, z, before, o) || session_of(v.work[me as int]) == Some(o));
                }
            }
            assert(thread_fits(t, v, me as int));
            assert forall|f: Frame| #[trigger] step_is_good(t, v, z, self@, me as int, r, f, log, now) by {
                step_from_parts(t, v, z, self@, me as int, r, f, log, now);
            }
        }
        r
    }

    /// The TA could not be made, for its own reason.
    fn not_created<H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, job: Job, c: &Frame, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_in(old(table), core, me, job, old(hw).log()),
            job.at->entry == ENTER_CREATE,
            c.x@[0] as u32 != SUCCESS,
        ensures
            final(self).wf() && final(table).wf(),
            ends(old(table)@, old(self)@, me as int, false, *c, r, *final(frame), final(table)@, final(self)@),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (t, v, log) = (table@, self@, hw.log());
        proof {
            self.is_in(table, core, me, job, log);
        }
        leave_ta(table, core, me);
        give_up(table, core, me, INSTANCE);
        self.end(hw);
        self.instance = None;
        release(table, core, me, INSTANCE);
        let code = low(c.x[0]);
        proof {
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(table@, self@, k) by {
                assert(session_fits(t, v, k));
            }
        }
        self.answer(me, job, not_created(code), Ghost((End::NotCreated { code }, 0u32)), Ghost(t), Ghost(v), Ghost(table@), Ghost(log), Ghost(hw.log()))
    }

    /// The last run of the TA is over. The answer has been known since before.
    fn destroyed<H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, job: Job, c: &Frame, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_in(old(table), core, me, job, old(hw).log()),
            job.at->entry == ENTER_DESTROY,
        ensures
            final(self).wf() && final(table).wf(),
            ends(old(table)@, old(self)@, me as int, false, *c, r, *final(frame), final(table)@, final(self)@),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (t, v, log) = (table@, self@, hw.log());
        proof {
            self.is_in(table, core, me, job, log);
            if t.objs[INSTANCE as int].parent is Some {
                parent_is_instance(t, INSTANCE as int);
            }
        }
        leave_ta(table, core, me);
        self.end(hw);
        self.instance = None;
        release(table, core, me, INSTANCE);
        proof {
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(table@, self@, k) by {
                assert(session_fits(t, v, k));
            }
        }
        if let At::Inside { end: Some((reply, end)), .. } = job.at {
            self.answer(me, job, reply, end, Ghost(t), Ghost(v), Ghost(table@), Ghost(log), Ghost(hw.log()))
        } else {
            assert(false);
            Todo::Wait
        }
    }

    /// The TA, or its service, did what is not allowed. Its pages, its sessions and its instance go now, all in one
    /// step. Only this thread was in it.
    fn crashed<H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, job: Job, c: &Frame, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_in(old(table), core, me, job, old(hw).log()),
        ensures
            final(self).wf() && final(table).wf(),
            ends(old(table)@, old(self)@, me as int, true, *c, r, *final(frame), final(table)@, final(self)@),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (t, v, log) = (table@, self@, hw.log());
        proof {
            self.is_in(table, core, me, job, log);
        }
        kill(table, core, me);
        let (entry, session, end) = match job.at {
            At::Inside { entry, session, end, .. } => (entry, session, end),
            _ => (0, None, None),
        };
        if let Some(o) = session {
            proof {
                assert(session_fits(t, v, o as int));
                if t.objs[o as int].inside is Some {
                    assert(t.is_obj(o as int));
                }
            }
            if entry == ENTER_INVOKE {
                unpin_session(table, core, me, o);
            } else {
                if entry == ENTER_OPEN {
                    give_up(table, core, me, o);
                }
                release(table, core, me, o);
                self.sessions[o - MEMORIES] = None;
            }
        }
        self.end(hw);
        self.instance = None;
        proof {
            if table@.objs[INSTANCE as int].parent is Some {
                parent_is_instance(table@, INSTANCE as int);
            }
        }
        release(table, core, me, INSTANCE);
        proof {
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(table@, self@, k) by {
                assert(session_fits(t, v, k));
            }
            assert(v.world.ready);
        }
        match end {
            Some((reply, end)) => self.answer(me, job, reply, end, Ghost(t), Ghost(v), Ghost(table@), Ghost(log), Ghost(hw.log())),
            None => self.answer(me, job, plain(TARGET_DEAD), Ghost((End::Crashed, 0u32)), Ghost(t), Ghost(v), Ghost(table@), Ghost(log), Ghost(hw.log())),
        }
    }

    /// The session is made, and stays. The handle for Linux.
    fn opened<H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, job: Job, o: usize, c: &Frame, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_in(old(table), core, me, job, old(hw).log()),
            job.at->entry == ENTER_OPEN,
            job.at->session == Some(o),
            c.x@[0] as u32 == SUCCESS,
        ensures
            final(self).wf() && final(table).wf(),
            ends(old(table)@, old(self)@, me as int, false, *c, r, *final(frame), final(table)@, final(self)@),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (t, v, log) = (table@, self@, hw.log());
        proof {
            self.is_in(table, core, me, job, log);
            assert(session_fits(t, v, o as int));
        }
        publish(table, core, me, o);
        leave_ta(table, core, me);
        self.unshare(hw);
        unpin_session(table, core, me, o);
        unpin_instance(table, core, me, Ghost(o as int));
        let handle = match self.sessions[o - MEMORIES] {
            Some(k) => k.handle,
            None => 0,
        };
        self.sessions[o - MEMORIES] = Some(Kept { word: c.x[9], handle });
        proof {
            assert(handle == number(o as int, t.objs[o as int].serial));
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(table@, self@, k) by {
                assert(session_fits(t, v, k));
            }
        }
        let reply = said(&job.request, &c.x, handle);
        self.answer(me, job, reply, Ghost((End::Said { x: c.x@ }, handle)), Ghost(t), Ghost(v), Ghost(table@), Ghost(log), Ghost(hw.log()))
    }

    fn invoked<H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, job: Job, o: usize, c: &Frame, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_in(old(table), core, me, job, old(hw).log()),
            job.at->entry == ENTER_INVOKE,
            job.at->session == Some(o),
        ensures
            final(self).wf() && final(table).wf(),
            ends(old(table)@, old(self)@, me as int, false, *c, r, *final(frame), final(table)@, final(self)@),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (t, v, log) = (table@, self@, hw.log());
        proof {
            self.is_in(table, core, me, job, log);
            assert(session_fits(t, v, o as int));
        }
        leave_ta(table, core, me);
        self.unshare(hw);
        unpin_session(table, core, me, o);
        unpin_instance(table, core, me, Ghost(o as int));
        proof {
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(table@, self@, k) by {
                assert(session_fits(t, v, k));
            }
        }
        let reply = said(&job.request, &c.x, 0);
        self.answer(me, job, reply, Ghost((End::Said { x: c.x@ }, 0u32)), Ghost(t), Ghost(v), Ghost(table@), Ghost(log), Ghost(hw.log()))
    }

    /// The session goes: it was closed, or the TA refused to open it. With the last one goes the TA, which then runs
    /// once more.
    fn session_ends<L: PageList, H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, job: Job, o: usize, c: &Frame, lists: &[Option<L>; PARAMS],
        frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_in(old(table), core, me, job, old(hw).log()),
            job.at->entry == ENTER_OPEN && c.x@[0] as u32 != SUCCESS || job.at->entry == ENTER_CLOSE,
            job.at->session == Some(o),
            lists_are(job.request, job.pages@, lists@),
        ensures
            final(self).wf() && final(table).wf(),
            ends(old(table)@, old(self)@, me as int, false, *c, r, *final(frame), final(table)@, final(self)@),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (t, v, log) = (table@, self@, hw.log());
        proof {
            self.is_in(table, core, me, job, log);
            assert(session_fits(t, v, o as int));
            if t.objs[o as int].inside is Some {
                assert(t.is_obj(o as int));
            }
        }
        let entry = match job.at {
            At::Inside { entry, .. } => entry,
            _ => 0,
        };
        if entry == ENTER_OPEN {
            give_up(table, core, me, o);
        }
        release(table, core, me, o);
        self.sessions[o - MEMORIES] = None;
        leave_ta(table, core, me);
        if entry == ENTER_OPEN {
            self.unshare(hw);
        } else {
            proof {
                nothing_done(v.world, log);
                assert(shared_now(t, v) == v.world.shared[TA as int]);
                assert forall|i: int| 0 <= i < PLACES implies #[trigger] v.world.shared[TA as int][i] is None by {
                    assert(shared_now(t, v)[i] is None);
                }
            }
        }
        let reply = said(&job.request, &c.x, 0);
        let end = Ghost((End::Said { x: c.x@ }, 0u32));
        let last = unpin_or_last(table, core, me);
        proof {
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(table@, self@, k) by {
                assert(session_fits(t, v, k));
            }
        }
        if !last {
            return self.answer(me, job, reply, end, Ghost(t), Ghost(v), Ghost(table@), Ghost(log), Ghost(hw.log()));
        }
        let ghost b = self@;
        let r = self.run(me, job.request, job.pages, lists, ENTER_DESTROY, None, Some((reply, end)), frame);
        proof {
            let z = table@;
            let y = self@;
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(z, y, k) by {
                assert(session_fits(z, b, k));
            }
            inside_fits(t, v, z, y, me as int);
            step_from_parts(t, v, z, y, me as int, r, *frame, log, hw.log());
            self.only_me(v, me as int);
        }
        r
    }

    /// The TA is made. From now on others may use it, once this thread is out. The open goes on in it.
    fn created<L: PageList, H: Hardware>(&mut self, table: &mut Threads, core: usize, me: usize, job: Job, c: &Frame, lists: &[Option<L>; PARAMS],
        frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_in(old(table), core, me, job, old(hw).log()),
            job.at->entry == ENTER_CREATE,
            c.x@[0] as u32 == SUCCESS,
            lists_are(job.request, job.pages@, lists@),
        ensures
            final(self).wf() && final(table).wf(),
            ends(old(table)@, old(self)@, me as int, false, *c, r, *final(frame), final(table)@, final(self)@),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (t, v, log) = (table@, self@, hw.log());
        proof {
            self.is_in(table, core, me, job, log);
            assert(shared_now(t, v) == v.world.shared[TA as int]);
            assert forall|i: int| 0 <= i < PLACES implies #[trigger] v.world.shared[TA as int][i] is None by {
                assert(shared_now(t, v)[i] is None);
            }
        }
        publish(table, core, me, INSTANCE);
        proof {
            let k = choose|k: int| 0 <= k < SESSIONS && #[trigger] v.sessions[k] is None;
            assert(session_fits(t, v, k + MEMORIES));
            assert(table@.objs[k + MEMORIES].phase == Phase::Free);
        }
        let (r, o) = self.open_session(table, core, me, job.request, lists, job.pages, frame);
        proof {
            let z = table@;
            let y = self@;
            self.free_is_clear(v, log);
            grown_is_good(v.world, y.world, log, hw.log());
            assert forall|k: int| MEMORIES <= k < INSTANCE implies #[trigger] session_fits(z, y, k) by {
                assert(session_fits(t, v, k));
            }
            inside_fits(t, v, z, y, me as int);
            step_from_parts(t, v, z, y, me as int, r, *frame, log, hw.log());
            self.only_me(v, me as int);
        }
        r
    }

    // ---- Still in the TA

    /// The thread stays in the TA, only its registers move.
    proof fn stays_in(&self, t: State, v: Calls, me: int, r: Todo, f: Frame, log: Seq<Done>, now: Seq<Done>)
        requires
            self.spaces.wf() && self.jobs.wf(),
            inv(t) && fits(t, v),
            forall|u: int| 0 <= u < THREADS ==> #[trigger] work_is_good(v, u),
            0 <= me < THREADS,
            v.is_inside(me),
            self@.work[me] matches Some(w) && (w.stage matches Stage::Inside { entry, session, end, calling, stopped } && self@ == v.stage(me, w.stage)
                && v.work[me]->0.stage->Inside_entry == entry && v.work[me]->0.stage->Inside_session == session && v.work[me]->0.stage->Inside_end == end),
            work_is_good(self@, me),
            hw_good(v.world, v.world, log, now),
            r is Run ==> is_user(f.pstate),
        ensures
            self.wf(),
            fits(t, self@),
            step_is_good(t, v, t, self@, me, r, f, log, now),
    {
        let y = self@;
        assert(thread_fits(t, v, me));
        own_work_fits(t, v, y, me);
        step_from_parts(t, v, t, y, me, r, f, log, now);
        empty_is_alone(t, v, me);
        self.only_me(v, me);
    }

    /// A buffer that ends early is also allowed.
    proof fn less_is_allowed(w: World, s: int, va: u64, len: int, less: int, write: bool)
        requires
            w.allows(s, va, len, write),
            less <= len,
        ensures
            w.allows(s, va, less, write),
    {
    }

    /// A line for the console, from the TA or the service.
    fn log<H: Hardware>(&mut self, Ghost(t): Ghost<State>, me: usize, job: Job, c: &Frame, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_here(t, me, job, old(hw).log()),
            is_user(c.pstate),
            c.x@[8] == LOG,
        ensures
            final(self).wf(),
            stayed(old(self)@, me as int, *c, r, *final(frame), final(self)@, added(old(hw).log(), final(hw).log())),
            step_is_good(t, old(self)@, t, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (v, log) = (self@, hw.log());
        let here = match job.at {
            At::Inside { in_service: true, .. } => SERVICE,
            _ => TA,
        };
        proof {
            nothing_done(v.world, log);
        }
        let (from, len) = (c.x[0], c.x[1]);
        let code = if len > LOG_BYTES {
            BAD_PARAMETERS
        } else if !self.spaces.check(here, from, len as usize, false) {
            ACCESS_DENIED
        } else {
            if len > 0 {
                hw.print(&self.spaces, here, from, len as usize);
                proof {
                    one_more(v.world, log, Done::Printed { s: here as int, from, len: len as int });
                }
            }
            SUCCESS
        };
        *frame = result_frame(c, code);
        let r = Todo::Run { space: here };
        proof {
            let done = added(log, hw.log());
            assert(log.skip(log.len() as int) =~= Seq::<Done>::empty());
            let calling = v.work[me as int]->0.stage->calling;
            assert(stays(v, calling, *c, *frame, Stay { space: here, calling, done }));
            assert(v.work[me as int] == self.jobs@[me as int]);
            self.same_work(v, me as int);
            self.stays_in(t, v, me as int, r, *frame, log, hw.log());
        }
        r
    }

    /// Nothing about the call changed.
    proof fn same_work(&self, v: Calls, me: int)
        requires
            v == self@,
            0 <= me < THREADS,
            v.work.len() == THREADS,
            v.is_inside(me),
            v.work[me]->0.stage->stopped is None,
        ensures
            v == v.stage(me, v.work[me]->0.stage),
    {
        assert(v.work =~= v.stage(me, v.work[me]->0.stage).work);
    }

    /// A number that means nothing here. The service cannot call a service.
    fn unknown<H: Hardware>(&mut self, Ghost(t): Ghost<State>, me: usize, job: Job, c: &Frame, frame: &mut Frame, hw: &H) -> (r: Todo)
        requires
            old(self).stopped_here(t, me, job, hw.log()),
            is_user(c.pstate),
            c.x@[8] != LOG,
            c.x@[8] == CALL_SERVICE ==> job.at->in_service,
            c.x@[8] == FINISH ==> !job.at->in_service,
            c.x@[8] != FINISH,
        ensures
            final(self).wf(),
            stayed(old(self)@, me as int, *c, r, *final(frame), final(self)@, added(hw.log(), hw.log())),
            step_is_good(t, old(self)@, t, final(self)@, me as int, r, *final(frame), hw.log(), hw.log()),
    {
        let ghost (v, log) = (self@, hw.log());
        let here = match job.at {
            At::Inside { in_service: true, .. } => SERVICE,
            _ => TA,
        };
        *frame = result_frame(c, NOT_SUPPORTED);
        let r = Todo::Run { space: here };
        proof {
            nothing_done(v.world, log);
            assert(log.skip(log.len() as int) =~= Seq::<Done>::empty());
            let calling = v.work[me as int]->0.stage->calling;
            assert(v.work[me as int] == self.jobs@[me as int]);
            assert(stays(v, calling, *c, *frame, Stay { space: here, calling, done: Seq::empty() }));
            self.same_work(v, me as int);
            self.stays_in(t, v, me as int, r, *frame, log, log);
        }
        r
    }

    /// The TA asks the service. Its input goes through a page of the service, and only from memory of the TA itself.
    fn serve<H: Hardware>(&mut self, Ghost(t): Ghost<State>, me: usize, job: Job, c: &Frame, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_here(t, me, job, old(hw).log()),
            is_user(c.pstate),
            c.x@[8] == CALL_SERVICE,
            !job.at->in_service,
        ensures
            final(self).wf(),
            stayed(old(self)@, me as int, *c, r, *final(frame), final(self)@, added(old(hw).log(), final(hw).log())),
            step_is_good(t, old(self)@, t, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (v, log) = (self@, hw.log());
        proof {
            nothing_done(v.world, log);
            assert(log.skip(log.len() as int) =~= Seq::<Done>::empty());
            assert(v.work[me as int] == self.jobs@[me as int]);
            assert(v.world.space_is_sound(SERVICE as int));
            assert(thread_fits(t, v, me as int));
            assert(v.world.program[SERVICE as int] == Some(v.built_in.service));
        }
        let (from, len, to, room) = (c.x[4], c.x[5], c.x[6], c.x[7]);
        let code = if len > PAGE || room > PAGE {
            BAD_PARAMETERS
        } else if !self.spaces.check(TA, from, len as usize, false) || !self.spaces.check(TA, to, room as usize, true) {
            ACCESS_DENIED
        } else {
            SUCCESS
        };
        if code != SUCCESS {
            *frame = result_frame(c, code);
            let r = Todo::Run { space: TA };
            proof {
                assert(stays(v, None, *c, *frame, Stay { space: TA, calling: None, done: Seq::empty() }));
                self.same_work(v, me as int);
                self.stays_in(t, v, me as int, r, *frame, log, log);
            }
            return r;
        }
        if len > 0 {
            let page = self.spaces.own_page(SERVICE, self.built_in.service.data);
            hw.copy_in(&self.spaces, TA, from, page, len as usize);
            proof {
                assert(v.world.owns(SERVICE as int, page as int));
                one_more(v.world, log, Done::CopiedIn { s: TA as int, from, page: page as int, len: len as int });
            }
        }
        *frame = serve_frame(&self.built_in.service, Ghost(self.spaces@.image), c);
        self.jobs.call(me, c);
        let r = Todo::Run { space: SERVICE };
        proof {
            assert(work_is_good(v, me as int));
            assert(stays(v, None, *c, *frame, Stay { space: SERVICE, calling: Some(*c), done: added(log, hw.log()) }));
            self.stays_in(t, v, me as int, r, *frame, log, hw.log());
        }
        r
    }

    /// The service has finished. The TA gets as much output as it has room for, and goes on.
    fn served<H: Hardware>(&mut self, Ghost(t): Ghost<State>, me: usize, job: Job, c: &Frame, frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).stopped_here(t, me, job, old(hw).log()),
            c.x@[8] == FINISH,
            job.at->in_service,
        ensures
            final(self).wf(),
            stayed(old(self)@, me as int, *c, r, *final(frame), final(self)@, added(old(hw).log(), final(hw).log())),
            step_is_good(t, old(self)@, t, final(self)@, me as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (v, log) = (self@, hw.log());
        proof {
            nothing_done(v.world, log);
            assert(log.skip(log.len() as int) =~= Seq::<Done>::empty());
            assert(v.work[me as int] == self.jobs@[me as int]);
            assert(v.world.space_is_sound(SERVICE as int));
            assert(thread_fits(t, v, me as int));
            assert(v.world.program[SERVICE as int] == Some(v.built_in.service));
            assert(work_is_good(v, me as int));
        }
        let ta = self.jobs.back(me);
        let len = if c.x[4] < ta.x[7] { c.x[4] } else { ta.x[7] };
        if len > 0 {
            let page = self.spaces.own_page(SERVICE, self.built_in.service.data + 1);
            proof {
                Self::less_is_allowed(v.world, TA as int, ta.x@[6], ta.x@[7] as int, len as int, true);
            }
            hw.copy_out(&self.spaces, page, TA, ta.x[6], len as usize);
            proof {
                one_more(v.world, log, Done::CopiedOut { page: page as int, s: TA as int, to: ta.x@[6], len: len as int });
            }
        }
        *frame = served_frame(&ta, c);
        let r = Todo::Run { space: TA };
        proof {
            assert(stays(v, Some(ta), *c, *frame, Stay { space: TA, calling: None, done: added(log, hw.log()) }));
            self.stays_in(t, v, me as int, r, *frame, log, hw.log());
        }
        r
    }

    /// As `stopped_in`, for steps that leave the table alone.
    spec fn stopped_here(&self, t: State, me: usize, job: Job, log: Seq<Done>) -> bool {
        &&& self.wf() && inv(t) && fits(t, self@)
        &&& me < THREADS
        &&& self.jobs.jobs@[me as int] == Some(job)
        &&& job.at matches At::Inside { stopped, .. } && !stopped
        &&& free_pages_are_clear(self@.world, log)
    }

    /// The thread was resumed after `Interrupted`, `Wait` or `Wake`. What Linux answered does not matter.
    pub fn go_on<L: PageList, H: Hardware>(&mut self, table: &mut Threads, core: usize, thread: usize,
        lists: &[Option<L>; PARAMS], frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).wf() && old(table).wf() && fits(old(table)@, old(self)@),
            free_pages_are_clear(old(self)@.world, old(hw).log()),
            core < CORES && thread < THREADS && old(table)@.cores[core as int] == Some(thread),
            old(self)@.work[thread as int] matches Some(w) && lists_are(w.request, w.pages, lists@) && (w.stage matches Stage::Inside { stopped, .. } ==> stopped is Some),
        ensures
            final(self).wf() && final(table).wf(),
            goes_on(old(table)@, old(self)@, thread as int, r, *final(frame), final(table)@, final(self)@),
            moves_nothing(added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, thread as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (t, v, log) = (table@, self@, hw.log());
        proof {
            table.wf_gives_inv();
            assert(thread_fits(t, v, thread as int));
            assert(v.work[thread as int] == self.jobs@[thread as int]);
            nothing_done(v.world, log);
        }
        let job = match self.jobs.job(thread) {
            Some(job) => job,
            None => return Todo::Wait,
        };
        match job.at {
            At::Inside { .. } => {
                proof {
                    assert(work_is_good(v, thread as int));
                }
                let (f, in_service) = self.jobs.go_on(thread);
                *frame = f;
                let r = Todo::Run { space: if in_service { SERVICE } else { TA } };
                proof {
                    self.stays_in(t, v, thread as int, r, *frame, log, log);
                }
                r
            },
            At::Waits { .. } => {
                // Whatever has changed meanwhile, it is asked anew.
                self.jobs.clear(thread);
                let ghost n = self@;
                proof {
                    assert(n == v.at(thread as int, None));
                    own_work_fits(t, v, n, thread as int);
                    assert forall|u: int| 0 <= u < THREADS implies #[trigger] work_is_good(n, u) by {
                        assert(work_is_good(v, u));
                    }
                }
                let r = self.begin(table, core, thread, job.request, lists, job.pages, true, frame, hw);
                proof {
                    assert forall|u: int| 0 <= u < THREADS && u != thread implies #[trigger] same_or_told(v, self@, u) by {
                        assert(same_or_told(n, self@, u));
                    }
                    assert(other_sessions_stay(t, n, table@, self@, thread as int));
                    assert(n.sessions == v.sessions);
                    assert(session_of(n.work[thread as int]) is None);
                    assert forall|o: int| MEMORIES <= o < INSTANCE implies #[trigger] session_stays(t, v, table@, self@, o) || session_is_ours(
                        t, v, self@, thread as int, o,
                    ) || dead_session_goes(t, v, table@, self@, thread as int, o) by {
                        assert(session_stays(t, n, table@, self@, o) == session_stays(t, v, table@, self@, o));
                        assert(session_fits(t, n, o));
                        if !session_stays(t, n, table@, self@, o) && dead_session_goes(t, n, table@, self@, thread as int, o) {
                            assert(first(t, n, job.request) == (First::CloseDead { session: o }));
                        }
                    }
                }
                r
            },
            At::Tells { .. } => {
                let r = self.tell(Ghost(t), thread);
                proof {
                    step_from_parts(t, v, t, self@, thread as int, r, *frame, log, log);
                }
                r
            },
        }
    }

    /// S-EL0 stopped. `frame` has its registers, and may hold anything.
    pub fn trap<L: PageList, H: Hardware>(&mut self, table: &mut Threads, core: usize, thread: usize, trap: Trap,
        lists: &[Option<L>; PARAMS], frame: &mut Frame, hw: &mut H) -> (r: Todo)
        requires
            old(self).wf() && old(table).wf() && fits(old(table)@, old(self)@),
            free_pages_are_clear(old(self)@.world, old(hw).log()),
            core < CORES && thread < THREADS && old(table)@.cores[core as int] == Some(thread),
            old(self)@.work[thread as int] matches Some(w) && lists_are(w.request, w.pages, lists@) && (w.stage matches Stage::Inside { stopped, .. } && stopped is None),
        ensures
            final(self).wf() && final(table).wf(),
            traps(old(table)@, old(self)@, thread as int, trap, *old(frame), r, *final(frame), final(table)@, final(self)@, added(old(hw).log(), final(hw).log())),
            step_is_good(old(table)@, old(self)@, final(table)@, final(self)@, thread as int, r, *final(frame), old(hw).log(), final(hw).log()),
    {
        let ghost (t, v, log) = (table@, self@, hw.log());
        proof {
            table.wf_gives_inv();
            assert(thread_fits(t, v, thread as int));
            assert(v.work[thread as int] == self.jobs@[thread as int]);
            assert(log.skip(log.len() as int) =~= Seq::<Done>::empty());
        }
        let c = clean(frame);
        let job = match self.jobs.job(thread) {
            Some(job) => job,
            None => return Todo::Wait,
        };
        let (entry, session, in_service) = match job.at {
            At::Inside { entry, session, in_service, .. } => (entry, session, in_service),
            _ => return Todo::Wait,
        };
        let esr = match trap {
            Trap::Foreign => {
                self.jobs.stop(thread, &c);
                proof {
                    assert(work_is_good(v, thread as int));
                    nothing_done(v.world, log);
                    self.stays_in(t, v, thread as int, Todo::Interrupted, *frame, log, log);
                }
                return Todo::Interrupted;
            },
            Trap::Synchronous { esr } => esr,
        };
        let number = c.x[8];
        if !is_call(esr) || number == PANIC {
            return self.crashed(table, core, thread, job, &c, frame, hw);
        }
        if number == FINISH && !in_service {
            if entry == ENTER_CREATE {
                return if low(c.x[0]) == SUCCESS {
                    self.created(table, core, thread, job, &c, lists, frame, hw)
                } else {
                    self.not_created(table, core, thread, job, &c, frame, hw)
                };
            }
            return match session {
                None => self.destroyed(table, core, thread, job, &c, frame, hw),
                Some(o) => if entry == ENTER_INVOKE {
                    self.invoked(table, core, thread, job, o, &c, frame, hw)
                } else if entry == ENTER_OPEN && low(c.x[0]) == SUCCESS {
                    self.opened(table, core, thread, job, o, &c, frame, hw)
                } else {
                    self.session_ends(table, core, thread, job, o, &c, lists, frame, hw)
                },
            };
        }
        if number == FINISH {
            self.served(Ghost(t), thread, job, &c, frame, hw)
        } else if number == LOG {
            self.log(Ghost(t), thread, job, &c, frame, hw)
        } else if number == CALL_SERVICE && !in_service {
            self.serve(Ghost(t), thread, job, &c, frame, hw)
        } else {
            self.unknown(Ghost(t), thread, job, &c, frame, hw)
        }
    }
}

} // verus!
