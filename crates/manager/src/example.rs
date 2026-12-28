//! A verified caller of `Spmc`, as the loop in the image is one. No build contains it. It guards the contracts of `Spmc`.
//!
//! If `smc`, `call` or `trap` asked for something that the image does not have, their proofs would say nothing. Here nothing is
//! assumed of registers, memory and TA.
use crate::spmc::*;
use verusty_adapter::config::PAGE_WORDS;
use verusty_adapter::example::Example;
use verusty_adapter::machine::*;
use verusty_adapter::ram::{RamMap, Range};
use verusty_adapter::step::in_user;
use verusty_calls::calls::BuiltIn;
use verusty_space::hardware::Hardware;
use verusty_space::user::{Frame, Trap};
use vstd::prelude::*;

verus! {

/// From nothing through any number of calls, by the way that `ffa` says. In `calls` are the registers of each, and what
/// memory holds then. `stops` says how each run of S-EL0 ends.
pub fn boot_and_serve<H: Hardware>(
    ffa: bool,
    core: usize,
    calls: &[([u64; 8], [u64; PAGE_WORDS])],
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
    let mut spmc = Spmc::empty();
    let mut map = RamMap::new(Range { start: 0x0e00_0000, end: 0x0f00_0000 });
    let _added = map.add(0x4000_0000, 0x4000_0000);
    proof {
        spmc.empty_is_ready(hw);
    }
    if !spmc.start(ffa, map, 0x0e10_0000, built_in, tables, pool, kernel, image, hw) {
        return;
    }
    let mut glue = Example::new([0; PAGE_WORDS]);
    let mut k = 0;
    let mut i = 0;
    while k < calls.len()
        invariant
            k <= calls.len(),
            i <= stops.len(),
            spmc.ready(hw),
            spmc.kernel().known.started && spmc.kernel().known.ffa == ffa,
            glue.past().when.len() == glue.past().moved.len(),
        decreases calls.len() - k,
    {
        let (x, memory) = calls[k];
        k += 1;
        glue.change(memory);
        let mut next = if ffa { spmc.call(core, x, frame, &mut glue, hw) } else { spmc.smc(core, x, frame, &mut glue, hw) };
        while let Step::User { .. } = next
            invariant
                i <= stops.len(),
                spmc.ready(hw),
                spmc.kernel().known.started && spmc.kernel().known.ffa == ffa,
                glue.past().when.len() == glue.past().moved.len(),
                next is User ==> in_user(spmc.kernel(), core),
            decreases stops.len() - i,
        {
            if i == stops.len() {
                return;
            }
            let (trap, registers) = stops[i];
            i += 1;
            *frame = registers;
            next = spmc.trap(core, trap, frame, &mut glue, hw);
        }
    }
}

} // verus!
