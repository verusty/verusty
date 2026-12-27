//! One implementation of `Glue` that is verified. No build contains it. It guards the contract of `Glue`.
//!
//! All proofs about calls rest on that contract, and nothing proves it for the image. If it contradicted itself, or
//! promised something about what Linux writes, `Adapter::call` would be proven all the same, and the proof
//! would be worth nothing. This memory can hold anything, and here the contract has to be proven.
use crate::config::*;
use crate::machine::*;
use crate::outcome::*;
use crate::ram::{RamMap, Range};
use crate::window::Window;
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

/// From nothing to the end of a call: all that `start` and `call` ask for can be had. What the registers and the
/// memory hold is open.
pub fn boot_and_call(core: usize, x: [u64; 8], memory: [u64; PAGE_WORDS])
{
    let mut adapter = Adapter::empty();
    let mut map = RamMap::new(Range { start: 0x0e00_0000, end: 0x0f00_0000 });
    let added = map.add(0x4000_0000, 0x4000_0000);
    let started = adapter.start(map, 0x0e10_0000);
    assert(started);
    let ghost past = Past { syncs: Seq::empty(), moved: Seq::empty(), when: Seq::empty() };
    let mut glue = Example { memory, past: Ghost(past) };
    let first = adapter.call(core, x, &mut glue);
    // And another one, whatever memory holds now.
    glue.memory = memory;
    let second = adapter.call(core, x, &mut glue);
}

} // verus!
