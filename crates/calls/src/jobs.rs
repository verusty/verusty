//! What is kept of each call while its thread is away, and which threads still have to be woken.
use crate::calls::*;
#[cfg(verus_only)]
use crate::rules::*;
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

/// `Stage` without the frames, which would make each copy large. The ghost parts say how the reply came about.
#[derive(Clone, Copy)]
pub enum At {
    Waits { told: bool },
    Inside { entry: u64, session: Option<usize>, end: Option<(Reply, Ghost<(End, u32)>)>, in_service: bool, stopped: bool },
    Tells { left: [bool; THREADS], reply: Reply, how: Ghost<(End, u32)> },
}

#[derive(Clone, Copy)]
pub struct Job {
    pub request: Request,
    pub pages: Ghost<Seq<Seq<u64>>>,
    pub at: At,
}

pub struct Jobs {
    pub jobs: [Option<Job>; THREADS],
    /// Registers of the TA while the service runs for this thread.
    pub calling: [Frame; THREADS],
    /// Registers with which an interrupt stopped this thread.
    pub stopped: [Frame; THREADS],
}

pub open spec fn as_set(left: Seq<bool>) -> Set<int> {
    vstd::set_lib::set_int_range(0, THREADS as int).filter(|u: int| left[u])
}

pub open spec fn work_of(j: Job, calling: Frame, stopped: Frame) -> Work {
    Work {
        request: j.request,
        pages: j.pages@,
        stage: match j.at {
            At::Waits { told } => Stage::Waits { told },
            At::Inside { entry, session, end, in_service, stopped: s } => Stage::Inside {
                entry,
                session: match session {
                    Some(o) => Some(o as int),
                    None => None,
                },
                end: match end {
                    Some(e) => Some(e.1@),
                    None => None,
                },
                calling: if in_service { Some(calling) } else { None },
                stopped: if s { Some(stopped) } else { None },
            },
            At::Tells { left, how, .. } => Stage::Tells { left: as_set(left@), end: how@.0, handle: how@.1 },
        },
    }
}

/// The stored reply is the one that the rules ask for, and only flags lie in `PSTATE`.
pub open spec fn job_is_good(j: Job, calling: Frame, stopped: Frame) -> bool {
    match j.at {
        At::Waits { .. } => true,
        At::Inside { entry, session, end, in_service, stopped: s } => {
            &&& end matches Some(e) ==> e.0 == reply_of(j.request, e.1@.0, e.1@.1)
            &&& in_service ==> is_user(calling.pstate)
            &&& s ==> is_user(stopped.pstate)
        },
        At::Tells { reply, how, .. } => reply == reply_of(j.request, how@.0, how@.1),
    }
}

impl View for Jobs {
    type V = Seq<Option<Work>>;

    open spec fn view(&self) -> Seq<Option<Work>> {
        Seq::new(
            THREADS as nat,
            |u: int| match self.jobs@[u] {
                Some(j) => Some(work_of(j, self.calling@[u], self.stopped@[u])),
                None => None,
            },
        )
    }
}

/// `w` in the TA, for the first time since `entry`.
pub open spec fn entered(q: Request, pages: Seq<Seq<u64>>, entry: u64, session: Option<int>, end: Option<(End, u32)>) -> Work {
    Work { request: q, pages, stage: Stage::Inside { entry, session, end, calling: None, stopped: None } }
}

pub open spec fn is_at(w: Seq<Option<Work>>, u: int) -> bool {
    0 <= u < THREADS && (w[u] matches Some(w) && w.stage is Inside)
}

impl Jobs {
    pub open spec fn wf(&self) -> bool {
        forall|u: int| 0 <= u < THREADS ==> (#[trigger] self.jobs@[u] matches Some(j) ==> job_is_good(j, self.calling@[u], self.stopped@[u]))
    }

    pub const fn empty() -> (r: Self)
        ensures
            r.wf(),
            r@ == Seq::new(THREADS as nat, |u: int| None::<Work>),
    {
        let f = Frame { x: [0; 31], sp: 0, pc: 0, pstate: 0, thread: 0, fpcr: 0, fpsr: 0, unused: 0, v: [0; 64] };
        let r = Jobs { jobs: [None; THREADS], calling: [f; THREADS], stopped: [f; THREADS] };
        assert(r@ =~= Seq::new(THREADS as nat, |u: int| None::<Work>));
        r
    }

    /// At boot, where nothing is kept anyway.
    pub fn forget_all(&mut self)
        ensures
            final(self).wf(),
            final(self)@ == Seq::new(THREADS as nat, |u: int| None::<Work>),
    {
        self.jobs = [None; THREADS];
        assert(self@ =~= Seq::new(THREADS as nat, |u: int| None::<Work>));
    }

    fn put(&mut self, u: usize, j: Option<Job>)
        requires
            old(self).wf(),
            u < THREADS,
            j matches Some(j) ==> job_is_good(j, old(self).calling@[u as int], old(self).stopped@[u as int]),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(
                u as int,
                match j {
                    Some(j) => Some(work_of(j, old(self).calling@[u as int], old(self).stopped@[u as int])),
                    None => None,
                },
            ),
    {
        let ghost a = self@;
        self.jobs[u] = j;
        proof {
            let w = match j {
                Some(j) => Some(work_of(j, old(self).calling@[u as int], old(self).stopped@[u as int])),
                None => None,
            };
            assert(self@ =~= a.update(u as int, w));
        }
    }

    pub fn clear(&mut self, u: usize)
        requires
            old(self).wf(),
            u < THREADS,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(u as int, None),
    {
        self.put(u, None);
    }

    pub fn wait(&mut self, u: usize, request: Request, pages: Ghost<Seq<Seq<u64>>>)
        requires
            old(self).wf(),
            u < THREADS,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(u as int, Some(Work { request, pages: pages@, stage: Stage::Waits { told: false } })),
    {
        self.put(u, Some(Job { request, pages, at: At::Waits { told: false } }));
    }

    pub fn enter(&mut self, u: usize, request: Request, pages: Ghost<Seq<Seq<u64>>>, entry: u64, session: Option<usize>, end: Option<(Reply, Ghost<(End, u32)>)>)
        requires
            old(self).wf(),
            u < THREADS,
            end matches Some(e) ==> e.0 == reply_of(request, e.1@.0, e.1@.1),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(
                u as int,
                Some(
                    entered(
                        request,
                        pages@,
                        entry,
                        match session {
                            Some(o) => Some(o as int),
                            None => None,
                        },
                        match end {
                            Some(e) => Some(e.1@),
                            None => None,
                        },
                    ),
                ),
            ),
    {
        self.put(u, Some(Job { request, pages, at: At::Inside { entry, session, end, in_service: false, stopped: false } }));
    }

    pub fn job(&self, u: usize) -> (r: Option<Job>)
        requires
            u < THREADS,
        ensures
            r == self.jobs@[u as int],
            self.wf() ==> (r matches Some(j) ==> job_is_good(j, self.calling@[u as int], self.stopped@[u as int])),
            self@[u as int] == match r {
                Some(j) => Some(work_of(j, self.calling@[u as int], self.stopped@[u as int])),
                None => None,
            },
    {
        self.jobs[u]
    }

    /// Which thread is in the TA.
    pub fn is_occupied(&self) -> (r: bool)
        ensures
            r <==> exists|u: int| #[trigger] is_at(self@, u),
    {
        let mut u: usize = 0;
        while u < THREADS
            invariant
                u <= THREADS,
                forall|k: int| 0 <= k < u ==> !#[trigger] is_at(self@, k),
            decreases THREADS - u,
        {
            if let Some(Job { at: At::Inside { .. }, .. }) = self.jobs[u] {
                assert(is_at(self@, u as int));
                return true;
            }
            u += 1;
        }
        false
    }

    /// An interrupt of Linux stopped the thread with registers `f`.
    pub fn stop(&mut self, u: usize, f: &Frame)
        requires
            old(self).wf(),
            is_at(old(self)@, u as int),
            is_user(f.pstate),
        ensures
            final(self).wf(),
            ({
                let w = old(self)@[u as int]->0;
                w.stage matches Stage::Inside { entry, session, end, calling, .. } && final(self)@ == old(self)@.update(
                    u as int,
                    Some(Work { stage: Stage::Inside { entry, session, end, calling, stopped: Some(*f) }, ..w }),
                )
            }),
    {
        let ghost a = self@;
        if let Some(Job { request, pages, at: At::Inside { entry, session, end, in_service, .. } }) = self.jobs[u] {
            self.stopped[u] = *f;
            self.jobs[u] = Some(Job { request, pages, at: At::Inside { entry, session, end, in_service, stopped: true } });
            assert(self@ =~= a.update(u as int, self@[u as int]));
        }
    }

    /// The thread goes on after an interrupt. The registers, and whether they are of the service.
    pub fn go_on(&mut self, u: usize) -> (r: (Frame, bool))
        requires
            old(self).wf(),
            is_at(old(self)@, u as int),
            old(self)@[u as int]->0.stage->stopped is Some,
        ensures
            final(self).wf(),
            is_user(r.0.pstate),
            ({
                let w = old(self)@[u as int]->0;
                w.stage matches Stage::Inside { entry, session, end, calling, stopped } && stopped == Some(r.0) && r.1 == (calling is Some) && final(self)@
                    == old(self)@.update(u as int, Some(Work { stage: Stage::Inside { entry, session, end, calling, stopped: None }, ..w }))
            }),
    {
        let ghost a = self@;
        let mut service = false;
        if let Some(Job { request, pages, at: At::Inside { entry, session, end, in_service, .. } }) = self.jobs[u] {
            service = in_service;
            self.jobs[u] = Some(Job { request, pages, at: At::Inside { entry, session, end, in_service, stopped: false } });
            assert(self@ =~= a.update(u as int, self@[u as int]));
        }
        (self.stopped[u], service)
    }

    /// The TA, which stopped with `f`, waits for the service from here on.
    pub fn call(&mut self, u: usize, f: &Frame)
        requires
            old(self).wf(),
            is_at(old(self)@, u as int),
            old(self)@[u as int]->0.stage->stopped is None,
            is_user(f.pstate),
        ensures
            final(self).wf(),
            ({
                let w = old(self)@[u as int]->0;
                w.stage matches Stage::Inside { entry, session, end, .. } && final(self)@ == old(self)@.update(
                    u as int,
                    Some(Work { stage: Stage::Inside { entry, session, end, calling: Some(*f), stopped: None }, ..w }),
                )
            }),
    {
        let ghost a = self@;
        if let Some(Job { request, pages, at: At::Inside { entry, session, end, .. } }) = self.jobs[u] {
            self.calling[u] = *f;
            self.jobs[u] = Some(Job { request, pages, at: At::Inside { entry, session, end, in_service: true, stopped: false } });
            assert(self@ =~= a.update(u as int, self@[u as int]));
        }
    }

    /// The service has answered. The registers with which the TA called it.
    pub fn back(&mut self, u: usize) -> (r: Frame)
        requires
            old(self).wf(),
            is_at(old(self)@, u as int),
            old(self)@[u as int]->0.stage->stopped is None,
            old(self)@[u as int]->0.stage->calling is Some,
        ensures
            final(self).wf(),
            is_user(r.pstate),
            ({
                let w = old(self)@[u as int]->0;
                w.stage matches Stage::Inside { entry, session, end, calling, .. } && calling == Some(r) && final(self)@ == old(self)@.update(
                    u as int,
                    Some(Work { stage: Stage::Inside { entry, session, end, calling: None, stopped: None }, ..w }),
                )
            }),
    {
        let ghost a = self@;
        if let Some(Job { request, pages, at: At::Inside { entry, session, end, .. } }) = self.jobs[u] {
            self.jobs[u] = Some(Job { request, pages, at: At::Inside { entry, session, end, in_service: false, stopped: false } });
            assert(self@ =~= a.update(u as int, self@[u as int]));
        }
        self.calling[u]
    }

    /// The thread is out of the TA, with this answer. It has to wake all who wait and were not told.
    pub fn leave(&mut self, u: usize, request: Request, pages: Ghost<Seq<Seq<u64>>>, reply: Reply, end: Ghost<(End, u32)>, v: Ghost<Calls>)
        requires
            old(self).wf(),
            u < THREADS,
            v@.work == old(self)@,
            reply == reply_of(request, end@.0, end@.1),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(
                u as int,
                Some(Work { request, pages: pages@, stage: Stage::Tells { left: waiting(v@), end: end@.0, handle: end@.1 } }),
            ),
    {
        let mut left = [false; THREADS];
        let mut k: usize = 0;
        while k < THREADS
            invariant
                k <= THREADS,
                v@.work == self@,
                forall|i: int| 0 <= i < k ==> #[trigger] left@[i] == waiting(v@).contains(i),
            decreases THREADS - k,
        {
            left[k] = match self.jobs[k] {
                Some(Job { at: At::Waits { told }, .. }) => !told,
                _ => false,
            };
            k += 1;
        }
        assert(as_set(left@) =~= waiting(v@));
        self.put(u, Some(Job { request, pages, at: At::Tells { left, reply, how: end } }));
    }

    /// Wakes the first who is left, or else answers.
    pub fn tell(&mut self, u: usize) -> (r: Todo)
        requires
            old(self).wf(),
            u < THREADS,
            old(self)@[u as int] matches Some(w) && w.stage matches Stage::Tells { left, .. } && !left.contains(u as int),
        ensures
            final(self).wf(),
            forall|y: Calls| y.work == final(self)@ ==> #[trigger] tells(y, u as int, old(self)@[u as int]->0, r),
            forall|k: int| 0 <= k < THREADS && k != u ==> {
                ||| #[trigger] final(self)@[k] == old(self)@[k]
                ||| r == (Todo::Wake { thread: k as usize }) && (old(self)@[k] matches Some(w) && w.stage is Waits && final(self)@[k] == Some(
                    Work { stage: Stage::Waits { told: true }, ..w },
                ))
            },
            r is Wake || r is Finish,
            r matches Todo::Wake { thread } ==> thread < THREADS,
    {
        let ghost a = self@;
        let ghost w = a[u as int]->0;
        let job = self.jobs[u];
        if let Some(Job { request, pages, at: At::Tells { left, reply, how } }) = job {
            let mut k: usize = 0;
            while k < THREADS && !left[k]
                invariant
                    k <= THREADS,
                    forall|i: int| 0 <= i < k ==> !#[trigger] left@[i],
                decreases THREADS - k,
            {
                k += 1;
            }
            if k < THREADS {
                assert(as_set(left@).contains(k as int));
                let mut rest = left;
                rest[k] = false;
                assert(as_set(rest@) =~= as_set(left@).remove(k as int));
                self.put(u, Some(Job { request, pages, at: At::Tells { left: rest, reply, how } }));
                let ghost b = self@;
                assert(k != u && b[k as int] == a[k as int]);
                if let Some(Job { request, pages, at: At::Waits { told } }) = self.jobs[k] {
                    assert(a[k as int] == Some(Work { request, pages: pages@, stage: Stage::Waits { told } }));
                    self.put(k, Some(Job { request, pages, at: At::Waits { told: true } }));
                }
                return Todo::Wake { thread: k };
            }
            assert(as_set(left@) =~= Set::<int>::empty());
            self.put(u, None);
            return Todo::Finish(reply);
        }
        proof {
            assert(false);
        }
        Todo::Wait
    }
}

} // verus!
