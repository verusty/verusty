//! One implementation of `Glue` that is verified. No build contains it. It guards the contract of `Glue`.
//!
//! All proofs about calls rest on that contract, and nothing proves it for the image. If it contradicted itself, or
//! promised something about what Linux writes, `Adapter::enter` would be proven all the same, and the proof
//! would be worth nothing. This memory can hold anything, and here the contract has to be proven.
use crate::config::*;
use crate::machine::*;
use crate::outcome::*;
use crate::promise::*;
use crate::ram::{RamMap, Range};
use crate::room::none_taken;
use crate::step::*;
use crate::window::Window;
use verusty_calls::calls::BuiltIn;
use verusty_space::hardware::Hardware;
use verusty_space::user::*;
use vstd::prelude::*;

verus! {

pub struct Example {
    /// What `read` finds, on whatever page. Linux may have written it just now.
    pub memory: [u64; PAGE_WORDS],
    pub past: Ghost<Past>,
}

impl Example {
    /// Nothing was moved yet.
    pub fn new(memory: [u64; PAGE_WORDS]) -> (r: Self)
        ensures
            r.past() == (Past { syncs: Seq::empty(), moved: Seq::empty(), when: Seq::empty() }),
    {
        Example { memory, past: Ghost(Past { syncs: Seq::empty(), moved: Seq::empty(), when: Seq::empty() }) }
    }

    /// Linux writes something else.
    pub fn change(&mut self, memory: [u64; PAGE_WORDS])
        ensures
            final(self).past() == old(self).past(),
    {
        self.memory = memory;
    }
}

impl Glue for Example {
    closed spec fn past(&self) -> Past {
        self.past@
    }

    fn sync(&mut self, window: &Window) {
        self.past = Ghost(self.past@.then_sync(Seen { shown: window.shown(), changes: window.changes() }));
    }

    /// Since `memory` is arbitrary, this says that `read` may return anything.
    fn read(&mut self, window: &Window, offset: usize, words: usize, into: &mut [u64; PAGE_WORDS])
        ensures
            final(into)@.take(words as int) == old(self).memory@.take(words as int),
    {
        *into = self.memory;
        self.past = Ghost(
            self.past@.then(Moved::Read { page: window.shown()->Some_0.page, offset: offset as int, words: into@.take(words as int) }),
        );
    }

    fn write(&mut self, window: &Window, offset: usize, words: usize, from: &[u64; PAGE_WORDS]) {
        self.past = Ghost(
            self.past@.then(Moved::Write { page: window.shown()->Some_0.page, offset: offset as int, words: from@.take(words as int) }),
        );
    }
}

/// The glue, with an S-EL0 that does anything: `stops` says how each run ends. So the contracts of `enter` and `trap`
/// ask for nothing that the loop in the image does not have. It uses these contracts and no more.
pub fn image_loop<G: Glue, H: Hardware>(
    kernel: &mut Adapter,
    core: usize,
    x: [u64; 8],
    frame: &mut Frame,
    glue: &mut G,
    hw: &mut H,
    stops: &[(Trap, Frame)],
)
    requires
        old(kernel).ready(old(hw)),
        old(glue).past().when.len() == old(glue).past().moved.len(),
    ensures
        final(kernel).ready(final(hw)),
        final(glue).past().when.len() == final(glue).past().moved.len(),
{
    hide(Adapter::kernel);
    hide(Adapter::whole);
    let mut i = 0;
    let mut next = kernel.enter(core, x, frame, glue, hw);
    loop
        invariant
            i <= stops.len(),
            kernel.ready(hw),
            glue.past().when.len() == glue.past().moved.len(),
            next is User ==> kernel.kernel().known.started && in_user(kernel.kernel(), core) && is_user(frame.pstate),
        decreases stops.len() - i,
    {
        match next {
            Next::Return(_) => return,
            Next::User { .. } => {
                if i == stops.len() {
                    return;
                }
                let (trap, registers) = stops[i];
                i += 1;
                *frame = registers;
                next = kernel.trap(core, trap, frame, glue, hw);
            },
        }
    }
}

/// From nothing to the end of two calls: all that `start_all` and `enter` ask for can be had. What the registers, the
/// memory and the TA hold is open.
pub fn boot_and_call<H: Hardware>(
    core: usize,
    x: [u64; 8],
    memory: [u64; PAGE_WORDS],
    built_in: BuiltIn,
    tables: u64,
    pool: u64,
    kernel: u64,
    image: (u64, u64),
    frame: &mut Frame,
    stops: &[(Trap, Frame)],
    hw: &mut H,
)
{
    let mut adapter = Adapter::empty();
    let mut map = RamMap::new(Range { start: 0x0e00_0000, end: 0x0f00_0000 });
    let _added = map.add(0x4000_0000, 0x4000_0000);
    let _started = adapter.start_all(false, map, 0x0e10_0000, built_in, tables, pool, kernel, image, hw);
    let ghost past = Past { syncs: Seq::empty(), moved: Seq::empty(), when: Seq::empty() };
    let mut glue = Example { memory, past: Ghost(past) };
    image_loop(&mut adapter, core, x, frame, &mut glue, hw, stops);
    // And another one, whatever memory holds now.
    glue.memory = memory;
    image_loop(&mut adapter, core, x, frame, &mut glue, hw, stops);
}

/// A manager with two shares, 1 and 2, of the same three pages. It names one page at a time. Without it, a contradiction in
/// the contract of `Manager` would show nowhere.
pub struct Lender {
    pub start: u64,
    /// How many pages of each share it has named, if the endpoint has it.
    pub named: [Option<u64>; 2],
    /// It gives up in the middle of a list.
    pub fails: bool,
}

impl Lender {
    pub open spec fn has(&self, id: u64) -> bool {
        1 <= id <= 2 && self.named@[id - 1] is Some
    }
}

impl Manager for Lender {
    type Rest = (u64, bool);

    open spec fn wf(&self) -> bool {
        &&& self.start < 0x1_0000_0000_0000
        &&& forall|i: int| 0 <= i < 2 ==> (#[trigger] self.named@[i] matches Some(n) ==> n <= 3)
    }

    open spec fn held(&self, id: u64) -> Option<Held> {
        if self.has(id) {
            Some(Held { pages: run(self.start, 3), write: true, secure: false, given: self.named@[id - 1]->0 as nat })
        } else {
            None
        }
    }

    open spec fn rest(&self) -> (u64, bool) {
        (self.start, self.fails)
    }

    open spec fn is_sure(&self) -> bool {
        !self.fails
    }

    open spec fn lends(&self, id: u64) -> Option<Seq<u64>> {
        if 1 <= id <= 2 {
            Some(run(self.start, 3))
        } else {
            None
        }
    }

    /// There are only two, so this many always fit.
    open spec fn room(&self) -> nat {
        5
    }

    fn retrieve(&mut self, id: u64) -> (r: Option<Offer>) {
        if id != 1 && id != 2 {
            return None;
        }
        self.named[id as usize - 1] = Some(0);
        Some(Offer { pages: 3, write: true, secure: false })
    }

    fn more(&mut self, id: u64, into: &mut [u64; PAGE_WORDS]) -> (n: Option<usize>) {
        let i = id as usize - 1;
        let n = match self.named[i] {
            Some(n) if !self.fails => n,
            _ => {
                self.named[i] = None;
                return None;
            },
        };
        assert(self.held(id)->0.given == n);
        into[0] = self.start + n * PAGE;
        into[1] = 1;
        self.named[i] = Some(n + 1);
        proof {
            reveal_with_fuel(ranged, 2);
            assert(ranged(into@, 1) =~= run(self.start, 3).subrange(n as int, n + 1));
        }
        Some(1)
    }

    fn relinquish(&mut self, id: u64) {
        self.named[id as usize - 1] = None;
    }
}

/// By FF-A, from the start to the end of a call, also here with nothing assumed of registers, memory and TA.
pub fn boot_and_message<H: Hardware>(
    core: usize,
    id: u64,
    at: u32,
    memory: [u64; PAGE_WORDS],
    built_in: BuiltIn,
    tables: u64,
    pool: u64,
    kernel: u64,
    image: (u64, u64),
    frame: &mut Frame,
    stops: &[(Trap, Frame)],
    hw: &mut H,
)
{
    let mut adapter = Adapter::empty();
    let mut map = RamMap::new(Range { start: 0x0e00_0000, end: 0x0f00_0000 });
    let _added = map.add(0x4000_0000, 0x4000_0000);
    if !adapter.start_all(true, map, 0x0e10_0000, built_in, tables, pool, kernel, image, hw) {
        return;
    }
    proof {
        none_taken(adapter.kernel());
    }
    let mut lender = Lender { start: 0x4000_0000, named: [None, None], fails: false };
    let ghost past = Past { syncs: Seq::empty(), moved: Seq::empty(), when: Seq::empty() };
    let mut glue = Example { memory, past: Ghost(past) };
    let mut next = adapter.message(core, id, at, frame, &mut glue, hw, &mut lender);
    let mut i = 0;
    while i < stops.len()
        invariant
            i <= stops.len(),
            adapter.is_ready_with(hw, &lender),
            glue.past().when.len() == glue.past().moved.len(),
            next is User ==> in_user(adapter.kernel(), core),
        decreases stops.len() - i,
    {
        let (trap, registers) = stops[i];
        i += 1;
        next = match next {
            Next::Return(w) => adapter.go_on(core, w[3], frame, &mut glue, hw, &mut lender),
            Next::User { .. } => {
                *frame = registers;
                adapter.stopped(core, trap, frame, &mut glue, hw, &mut lender)
            },
        };
    }
}

} // verus!
