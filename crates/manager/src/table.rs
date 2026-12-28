//! What a call by FF-A does, as one table. `Spmc::call` is proven to do this for all registers. No code.
use crate::abi::*;
#[cfg(verus_only)]
use crate::shares::*;
#[cfg(verus_only)]
use crate::spmc::*;
#[cfg(verus_only)]
use verusty_adapter::config::*;
#[cfg(verus_only)]
use verusty_adapter::ffa::*;
#[cfg(verus_only)]
use verusty_adapter::outcome::*;
#[cfg(verus_only)]
use verusty_adapter::ram::Ram;
#[cfg(verus_only)]
use verusty_adapter::registry::has_cookie;
#[cfg(verus_only)]
use verusty_adapter::smc::*;
#[cfg(verus_only)]
use verusty_adapter::step::*;
#[cfg(verus_only)]
use verusty_space::hardware::Done;
#[cfg(verus_only)]
use verusty_space::spaces::Spaces;
#[cfg(verus_only)]
use verusty_space::user::{Frame, Trap};
use vstd::prelude::*;

verus! {

/// The messages of Linux's driver, in w3.
pub const ASKS_API: u32 = 0;
pub const ASKS_OS: u32 = 1;
pub const ASKS_CAPABILITIES: u32 = 2;
pub const UNREGISTERS: u32 = 3;
pub const CALLS: u32 = 0x8000_0000;
pub const RESUMES: u32 = 0x8000_0001;

/// What a call is, from its registers and the state. The first that fits counts.
pub ghost enum Row {
    /// This answer, and nothing else happens.
    Says(Answer),
    /// Linux starts anew: `VERSION`, whatever version was asked for.
    Starts,
    Maps { tx: u64, rx: u64 },
    Unmaps,
    /// The list of partitions goes to this page.
    Lists { rx: u64 },
    Shares { tx: u64, total: u32, here: u32 },
    SendsMore { tx: u64, id: u64, here: u32 },
    Reclaims { id: u64 },
    /// For the endpoint: a call, and a resume.
    Calls { id: u64, at: u32 },
    Resumes { ticket: u32 },
}

pub open spec fn says(code: i32) -> Row {
    Row::Says(Answer::Failed { code })
}

/// Two registers name one share, the low half first.
pub open spec fn name_in(low_word: u64, high_word: u64) -> u64 {
    (low(low_word) + low(high_word) * 0x1_0000_0000) as u64
}

/// All that `FEATURES` says yes to: the calls that we answer or give, and those that TF-A answers for us.
pub open spec fn is_offered(f: u32) -> bool {
    ||| f == ERROR || f == SUCCESS || f == VERSION || f == FEATURES
    ||| f == RXTX_MAP || f == RXTX_UNMAP || f == RX_RELEASE || f == PARTITION_INFO_GET || f == ID_GET || f == SPM_ID_GET
    ||| f == DIRECT_REQ || f == DIRECT_RESP
    ||| f == MEM_SHARE || f == MEM_RECLAIM || f == MEM_FRAG_RX || f == MEM_FRAG_TX
}

/// No UUID, or ours, in w1 to w4.
pub open spec fn asks_for_us(x: Seq<u64>) -> bool {
    ||| low(x[1]) == 0 && low(x[2]) == 0 && low(x[3]) == 0 && low(x[4]) == 0
    ||| low(x[1]) == low(PARTITIONS[1]) && low(x[2]) == high(PARTITIONS[1]) && low(x[3]) == low(PARTITIONS[2]) && low(x[4]) == high(PARTITIONS[2])
}

/// So many bytes can lie in the buffer of Linux.
pub open spec fn fits_in_box(here: u32) -> bool {
    here <= PAGE && here % 16 == 0
}

/// A direct request.
pub open spec fn direct_row(a: Whole, x: Seq<u64>) -> Row {
    let w = |i: int| low(x[i]);
    let reply = |a0: u32, a1: u32, a2: u32| Row::Says(Answer::Reply { w: [a0, a1, a2, 0, 0] });
    if w(1) == FROM_TF_A {
        if w(2) == ASKS_VERSION {
            Row::Starts
        } else if w(2) == ASKS_POWER {
            Row::Says(Answer::PowerDone)
        } else {
            says(NOT_SUPPORTED)
        }
    } else if w(1) != FROM_LINUX || w(2) != 0 {
        says(INVALID_PARAMETERS)
    } else if w(3) == ASKS_API {
        reply(1, 0, 0)
    } else if w(3) == ASKS_OS {
        reply(0, 1, 0)
    } else if w(3) == ASKS_CAPABILITIES {
        reply(0, 4, 1)
    } else if w(3) == UNREGISTERS {
        if exists|o: int| has_cookie(a.kernel.known.all, o, name_in(x[4], x[5])) { reply(0xffff_fffc, 0, 0) } else { reply(0, 0, 0) }
    } else if w(3) == CALLS {
        Row::Calls { id: name_in(x[4], x[5]), at: w(6) }
    } else if w(3) == RESUMES {
        Row::Resumes { ticket: w(7) }
    } else {
        reply(0xffff_0006, 0, 0)
    }
}

pub open spec fn row_of(a: Whole, x: Seq<u64>) -> Row {
    let f = low(x[0]);
    let w = |i: int| low(x[i]);
    let ram = a.kernel.known.ram;
    if f == INTERRUPT {
        Row::Says(Answer::Resume)
    } else if f == DIRECT_REQ {
        direct_row(a, x)
    } else if f == FEATURES {
        if is_offered(w(1)) { Row::Says(Answer::Done) } else { says(NOT_SUPPORTED) }
    } else if f == RXTX_MAP {
        if a.boxes is Some {
            says(DENIED)
        } else if ram.normal(x[1]) && ram.normal(x[2]) && x[1] != x[2] && w(3) == 1 {
            Row::Maps { tx: x[1], rx: x[2] }
        } else {
            says(INVALID_PARAMETERS)
        }
    } else if f == RXTX_UNMAP {
        if a.boxes is Some { Row::Unmaps } else { says(INVALID_PARAMETERS) }
    } else if f == RX_RELEASE {
        if a.boxes is Some { Row::Says(Answer::Done) } else { says(DENIED) }
    } else if f == PARTITION_INFO_GET {
        if asks_for_us(x) && w(5) == 1 {
            Row::Says(Answer::Count)
        } else if asks_for_us(x) && w(5) == 0 && a.boxes is Some {
            Row::Lists { rx: a.boxes->0.rx }
        } else {
            says(INVALID_PARAMETERS)
        }
    } else if f == MEM_SHARE {
        if a.boxes is Some && x[3] == 0 && w(4) == 0 && fits_in_box(w(2)) && w(2) <= w(1) {
            Row::Shares { tx: a.boxes->0.tx, total: w(1), here: w(2) }
        } else {
            says(INVALID_PARAMETERS)
        }
    } else if f == MEM_FRAG_TX {
        if a.boxes is Some && w(4) == 0 && fits_in_box(w(3)) && w(3) >= 16 {
            Row::SendsMore { tx: a.boxes->0.tx, id: name_in(x[1], x[2]), here: w(3) }
        } else {
            says(INVALID_PARAMETERS)
        }
    } else if f == MEM_RECLAIM {
        if w(3) == 0 { Row::Reclaims { id: name_in(x[1], x[2]) } } else { says(INVALID_PARAMETERS) }
    } else {
        says(NOT_SUPPORTED)
    }
}

/// What Linux hears of a share.
pub open spec fn answer_to(s: Shared) -> Answer {
    match s {
        Shared::Done { id } => Answer::Shared { id },
        Shared::More { id, sent } => Answer::More { id, sent },
        Shared::Refused { code } => Answer::Failed { code },
    }
}

/// `w` is the one copy of `here` bytes in the buffer of Linux. What it has after them is old, and nobody looks at it.
pub open spec fn copied_from(tx: u64, here: u32, w: Seq<u64>, m: Seq<Moved>) -> bool {
    w.len() == PAGE_WORDS && m == seq![Moved::Read { page: tx, offset: 0, words: w.take(here as int / 8) }]
}

/// All but the two rows of the endpoint: from `a` to `z`, with the answer `r`. `m` is what was moved. The endpoint does not
/// change.
pub open spec fn managed(a: Whole, x: Seq<u64>, m: Seq<Moved>, z: Whole, r: Answer) -> bool {
    let ram = a.kernel.known.ram;
    let forgotten = Book { part: None, ..a.book };
    match row_of(a, x) {
        Row::Says(q) => r == q && z == a && m.len() == 0,
        Row::Starts => r is Version && z == Whole { boxes: None, book: forgotten, ..a } && m.len() == 0,
        Row::Maps { tx, rx } => r is Done && z == Whole { boxes: Some(Boxes { tx, rx }), ..a } && m.len() == 0,
        Row::Unmaps => r is Done && z == Whole { boxes: None, book: forgotten, ..a } && m.len() == 0,
        Row::Lists { rx } => r is Listed && z == a && m == seq![Moved::Write { page: rx, offset: 0, words: PARTITIONS@ }],
        Row::Shares { tx, total, here } => z == Whole { book: z.book, ..a } && exists|w: Seq<u64>, s: Shared|
            copied_from(tx, here, w, m) && #[trigger] begun(a.book, w, total, here, ram, z.book, s) && r == answer_to(s),
        Row::SendsMore { tx, id, here } => z == Whole { book: z.book, ..a } && exists|w: Seq<u64>, s: Shared|
            copied_from(tx, here, w, m) && #[trigger] went_on(a.book, id, w, here, ram, z.book, s) && r == answer_to(s),
        Row::Reclaims { id } => z == Whole { book: z.book, ..a } && m.len() == 0 && exists|q: Result<(), i32>| #[trigger] reclaimed(a.book, id, z.book, q) && r == match q {
            Ok(_) => Answer::Done,
            Err(code) => Answer::Failed { code },
        },
        _ => false,
    }
}

/// In x0 to x7 is this answer.
pub open spec fn is_answer(r: Step, a: Answer) -> bool {
    r matches Step::Return(y) && y@ == words_of(a)
}

/// The way out of a step of the endpoint, by FF-A: its four words as `told` puts them into w3 to w7.
pub open spec fn passes_on(r: Step, next: Next) -> bool {
    match next {
        Next::User { ttbr } => r == (Step::User { ttbr }),
        Next::Return(w) => exists|v: [u32; 5]| v@ == told(w@) && #[trigger] is_answer(r, Answer::Reply { w: v }),
    }
}

/// The same by SMC: in x0 to x3 as they are.
pub open spec fn passes_on_four(r: Step, next: Next) -> bool {
    match next {
        Next::User { ttbr } => r == (Step::User { ttbr }),
        Next::Return(w) => r matches Step::Return(y) && y@ == seq![w[0] as u64, w[1] as u64, w[2] as u64, w[3] as u64, 0, 0, 0, 0],
    }
}

/// A step of the endpoint changes nothing of the manager but which shares the endpoint has.
pub open spec fn only_held(a: Whole, z: Whole) -> bool {
    z.boxes == a.boxes && z.book == Book { held: z.book.held, ..a.book }
}

/// A call by FF-A, from `a` to `z`. `sure` are the shares that the endpoint can count on.
pub open spec fn called(a: Whole, sure: Sure, core: usize, x: Seq<u64>, f: Frame, m: Seq<Moved>, z: Whole, r: Step, spaces: Spaces) -> bool {
    match row_of(a, x) {
        Row::Calls { id, at } => only_held(a, z) && exists|next: Next| #[trigger] passes_on(r, next) && if can_sweep(a.kernel, core) {
            messaged(a.kernel, sure, core, id, at, f, z.kernel, m, next, spaces)
        } else {
            (next matches Next::Return(w) && w@ == code(RETURN_ETHREAD_LIMIT)) && z == a && m.len() == 0
        },
        Row::Resumes { ticket } => only_held(a, z) && exists|next: Next| #[trigger] passes_on(r, next) && resumed_by(a.kernel, core, ticket, f, z.kernel, m, next, spaces),
        _ => exists|q: Answer| #[trigger] is_answer(r, q) && managed(a, x, m, z, q),
    }
}

/// A stop of S-EL0, by both ways.
pub open spec fn has_stopped(a: Whole, core: usize, trap: Trap, f: Frame, g: Frame, z: Whole, m: Seq<Moved>, done: Seq<Done>, r: Step, spaces: Spaces) -> bool {
    if a.kernel.known.ffa {
        only_held(a, z) && exists|next: Next| #[trigger] passes_on(r, next) && stopped_by(a.kernel, core, trap, f, g, z.kernel, m, done, next, spaces)
    } else {
        z.book == a.book && z.boxes == a.boxes && exists|next: Next| #[trigger] passes_on_four(r, next) && trapped(a.kernel, core, trap, f, g, z.kernel, m, done, next, spaces)
    }
}

/// Of the way out `step_keeps` only wants to know whether it leads to Linux.
pub open spec fn way_of(r: Step) -> Next {
    match r {
        Step::User { ttbr } => Next::User { ttbr },
        Step::Return(_) => Next::Return(arbitrary()),
    }
}

} // verus!
