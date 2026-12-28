//! One implementation of `Glue` that is verified. No build contains it. It guards the contract of `Glue`.
//!
//! All proofs about calls rest on that contract, and nothing proves it for the image. If it contradicted itself, or
//! promised something about what Linux writes, `Adapter::enter` would be proven all the same, and the proof
//! would be worth nothing. This memory can hold anything, and here the contract has to be proven.
use crate::config::*;
use crate::machine::*;
use crate::outcome::*;
use crate::ram::{RamMap, Range};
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
    let _started = adapter.start_all(map, 0x0e10_0000, built_in, tables, pool, kernel, image, hw);
    let ghost past = Past { syncs: Seq::empty(), moved: Seq::empty(), when: Seq::empty() };
    let mut glue = Example { memory, past: Ghost(past) };
    image_loop(&mut adapter, core, x, frame, &mut glue, hw, stops);
    // And another one, whatever memory holds now.
    glue.memory = memory;
    image_loop(&mut adapter, core, x, frame, &mut glue, hw, stops);
}

} // verus!
