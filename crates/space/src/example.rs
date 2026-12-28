//! One implementation of `Hardware` that is verified, and the life of two spaces with it. No build contains it. It guards
//! the contract of `Hardware`.
//!
//! All proofs about spaces rest on that contract, and nothing proves it for the image. If it contradicted itself,
//! `Spaces::end` would be proven all the same, and the proof would be worth nothing. This memory can hold anything, and
//! here the contract has to be proven.
use crate::hardware::*;
use crate::spaces::*;
use crate::tables::*;
use crate::user::LOG_BYTES;
use vstd::prelude::*;

verus! {

pub struct Example {
    /// The secure pages.
    pub pool: [[u64; ENTRIES]; SECURE_PAGES],
    /// What a copy finds, in the image or in a space. The program may have written it just now.
    pub found: [u64; ENTRIES],
    pub log: Ghost<Seq<Done>>,
}

impl Example {
    /// Only this page may have changed.
    pub open spec fn only(self, z: Example, page: int) -> bool {
        forall|p: int| 0 <= p < SECURE_PAGES && p != page ==> #[trigger] z.pool@[p] == self.pool@[p]
    }
}

impl Hardware for Example {
    closed spec fn log(&self) -> Seq<Done> {
        self.log@
    }

    fn clear(&mut self, spaces: &Spaces, page: usize)
        ensures
            forall|i: int| 0 <= i < ENTRIES ==> #[trigger] final(self).pool@[page as int]@[i] == 0,
            old(self).only(*final(self), page as int),
    {
        self.pool[page] = [0; ENTRIES];
        self.log = Ghost(self.log@.push(Done::Cleared { page: page as int }));
    }

    /// Since `found` is arbitrary, the page may hold anything afterwards.
    fn fill(&mut self, spaces: &Spaces, page: usize, from: u64)
        ensures
            final(self).pool@[page as int]@ == old(self).found@,
            old(self).only(*final(self), page as int),
    {
        self.pool[page] = self.found;
        self.log = Ghost(self.log@.push(Done::Filled { page: page as int, image: from as int }));
    }

    fn flush(&mut self, spaces: &Spaces, s: usize) {
        self.log = Ghost(self.log@.push(Done::Flushed { asid: asid(s as int), tables: |va: u64| spaces.walk(s as int, va) }));
    }

    fn copy_in(&mut self, spaces: &Spaces, s: usize, from: u64, page: usize, len: usize)
        ensures
            final(self).pool@[page as int]@ == old(self).found@,
            old(self).only(*final(self), page as int),
    {
        self.pool[page] = self.found;
        self.log = Ghost(self.log@.push(Done::CopiedIn { s: s as int, from, page: page as int, len: len as int }));
    }

    fn copy_out(&mut self, spaces: &Spaces, page: usize, s: usize, to: u64, len: usize) {
        self.log = Ghost(self.log@.push(Done::CopiedOut { page: page as int, s: s as int, to, len: len as int }));
    }

    fn print(&mut self, spaces: &Spaces, s: usize, from: u64, len: usize) {
        self.log = Ghost(self.log@.push(Done::Printed { s: s as int, from, len: len as int }));
    }
}

/// A piece of memory of Linux: `count` pages, one after the other.
pub struct Buffer {
    pub first: u64,
    pub count: usize,
}

impl PageList for Buffer {
    open spec fn pages(&self) -> Seq<u64> {
        Seq::new(self.count as nat, |i: int| (self.first + i * PAGE) as u64)
    }

    open spec fn good(&self) -> bool {
        self.first % PAGE == 0 && self.first + self.count * PAGE <= ADDRESSES
    }

    fn page(&self, i: u64) -> (r: u64) {
        assert(i * PAGE + PAGE <= self.count * PAGE) by (nonlinear_arith)
            requires
                i + 1 <= self.count,
        ;
        self.first + i * PAGE
    }
}

/// From nothing to the end of a space, and a second time: all that the functions ask for can be had. What memory, the
/// program and the pointers hold is open.
pub fn two_lives(mut hw: Example, program: Program, service: Program, va: u64, len: usize, found: [u64; ENTRIES])
    requires
        program.fits((0x0e10_0000, 0x0e20_0000)),
        service.fits((0x0e10_0000, 0x0e20_0000)),
        program.own() + service.own() <= SECURE_PAGES,
        0 < len <= PAGE,
{
    let mut spaces = Spaces::empty();
    let kernel = 0x0e40_0000 | VALID | PAGE_OR_TABLE;
    assert(is_table(kernel)) by {
        table_entry_leads_there(0x0e40_0000);
    }
    let started = spaces.start(0x0e30_0000, 0x0e60_0000, kernel, (0x0e10_0000, 0x0e20_0000), &mut hw);
    assert(started);
    let mut life: usize = 0;
    while life < 2
        invariant
            spaces.wf() && spaces@.ready && spaces@.image == (0x0e10_0000u64, 0x0e20_0000u64),
            forall|s: int| 0 <= s < SPACES ==> #[trigger] spaces@.program[s] is None,
            free_pages_are_clear(spaces@, hw.log()),
            program.fits(spaces@.image) && service.fits(spaces@.image) && program.own() + service.own() <= SECURE_PAGES,
            0 < len <= PAGE,
        decreases 2 - life,
    {
        proof {
            spaces.tables_say_the_same();
            spaces@.pages_add_up();
            assert(spaces@.space_is_sound(0) && spaces@.space_is_sound(1));
        }
        let built = spaces.build(TA, &program, &mut hw);
        assert(built);
        proof {
            spaces.tables_say_the_same();
            spaces@.pages_add_up();
            assert(spaces@.space_is_sound(1));
        }
        let built = spaces.build(SERVICE, &service, &mut hw);
        // An open never runs out of memory, since both programs fit together.
        assert(built);
        proof {
            spaces.tables_say_the_same();
            assert(spaces@.space_is_sound(0) && spaces@.space_is_sound(1));
        }
        let ghost built_world = spaces@;
        let buffer = Buffer { first: 0x4000_0000, count: 3 };
        let at = spaces.share(TA, 0, &buffer, Ghost(0), 100, 5000, true);
        assert(at == USER + REGION + 100);
        assert(spaces@.reach(0, at) == (Reach::User { memory: Memory::Normal(0x4000_0000), write: true, execute: false }));
        assert(!spaces@.allows(0, at, 1, false)) by {
            assert(spaces@.reach(0, at as int as u64) == spaces@.reach(0, at));
        }
        let ghost before = hw.log();
        let ghost w = spaces@;
        proof {
            free_pages_stay_clear(built_world, w, before, Seq::empty());
            assert(before + Seq::empty() =~= before);
        }
        let page = spaces.own_page(SERVICE, 0);
        // The program may write its own memory whenever it runs.
        hw.found = found;
        let mut more: Ghost<Seq<Done>> = Ghost(Seq::empty());
        if spaces.check(TA, va, len, true) {
            hw.copy_in(&spaces, TA, va, page, len);
            hw.copy_out(&spaces, page, TA, va, len);
            let text = if len > LOG_BYTES as usize { LOG_BYTES as usize } else { len };
            hw.print(&spaces, TA, va, text);
            proof {
                more@ = seq![
                    Done::CopiedIn { s: 0, from: va, page: page as int, len: len as int },
                    Done::CopiedOut { page: page as int, s: 0, to: va, len: len as int },
                    Done::Printed { s: 0, from: va, len: text as int },
                ];
            }
        }
        spaces.unshare(TA, &mut hw);
        proof {
            more@ = more@.push(spaces@.flush_of(0));
            assert(hw.log() =~= before + more@);
            assert(w.owns(1, page as int));
            free_pages_stay_clear(w, spaces@, before, more@);
        }
        spaces.end(TA, &mut hw);
        spaces.end(SERVICE, &mut hw);
        life += 1;
    }
}

} // verus!
