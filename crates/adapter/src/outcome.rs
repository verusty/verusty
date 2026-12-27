//! What a yielding call does, from its registers and from what was read: `does`. And what follows from it.
//!
//! `machine::Adapter::call` is proven to do this for all registers, on every core, whatever `Glue::read`
//! returns. Only specifications and proofs: a normal build sees no more than the names of a few types.
#[cfg(verus_only)]
use crate::config::*;
#[cfg(verus_only)]
use crate::message::*;
use crate::ram::Ram;
#[cfg(verus_only)]
use crate::registry::*;
use crate::registry::{Pieces, Registered};
#[cfg(verus_only)]
use crate::smc::*;
use crate::window::Shown;
use vstd::prelude::*;

verus! {

/// Words that went from normal memory to us or back.
pub ghost enum Moved {
    Read { page: u64, offset: int, words: Seq<u64> },
    Write { page: u64, offset: int, words: Seq<u64> },
}

impl Moved {
    pub open spec fn page(self) -> u64 {
        match self {
            Moved::Read { page, .. } => page,
            Moved::Write { page, .. } => page,
        }
    }

    pub open spec fn offset(self) -> int {
        match self {
            Moved::Read { offset, .. } => offset,
            Moved::Write { offset, .. } => offset,
        }
    }

    pub open spec fn words(self) -> Seq<u64> {
        match self {
            Moved::Read { words, .. } => words,
            Moved::Write { words, .. } => words,
        }
    }
}

/// What the hardware found at a `sync`.
pub ghost struct Seen {
    pub shown: Option<Shown>,
    /// `Window::changes`: how often the entry of the window had been written until then.
    pub changes: nat,
}

/// All that the hardware has done for us so far.
pub ghost struct Past {
    pub syncs: Seq<Seen>,
    pub moved: Seq<Moved>,
    /// For each of these the number of syncs before it.
    pub when: Seq<nat>,
}

impl Past {
    pub open spec fn then(self, m: Moved) -> Past {
        Past { moved: self.moved.push(m), when: self.when.push(self.syncs.len()), ..self }
    }

    pub open spec fn then_sync(self, seen: Seen) -> Past {
        Past { syncs: self.syncs.push(seen), ..self }
    }
}

/// What the adapter knows between two calls.
pub ghost struct Known {
    pub started: bool,
    pub ram: Ram,
    pub all: Seq<Option<Registered>>,
    pub pieces: Pieces,
}

impl Known {
    /// True before and after every call.
    pub open spec fn sound(self) -> bool {
        &&& entries_are_sound(self.all)
        &&& pages_are_normal(self.all, self.ram)
        &&& forall|o: int| 0 <= o < self.all.len() ==> (#[trigger] self.all[o] matches Some(m) ==> m.complete())
    }

    pub open spec fn without(self, o: int) -> Known {
        Known { all: self.all.update(o, None), pieces: self.pieces.update(o, None), ..self }
    }

    pub open spec fn full(self) -> bool {
        forall|o: int| 0 <= o < self.all.len() ==> #[trigger] self.all[o] is Some
    }
}

/// What is left when memory is to be registered under `cookie`. If the cookie is in use, that registration goes first:
/// Linux takes the address of its own record as the cookie, so it no longer has the old one. This happens after a
/// kexec, since the driver leaves its registrations to the next kernel, which does not know them. Only the memory in
/// which the message lies stays.
pub open spec fn cleared(k: Known, own: Option<int>, cookie: u64) -> Known {
    match named(k.all, cookie) {
        Some(o) if own != Some(o) => k.without(o),
        _ => k,
    }
}

/// `z` is `k` and one more registration.
pub open spec fn added(k: Known, z: Known, o: int, m: Registered) -> bool {
    &&& 0 <= o < k.all.len()
    &&& k.all[o] is None
    &&& z == Known { all: k.all.update(o, Some(m)), pieces: z.pieces, ..k }
    &&& z.pieces.update(o, None) == k.pieces
}

pub open spec fn takes_message(function: u32) -> bool {
    function == CALL_WITH_ARG || function == CALL_WITH_RPC_ARG || function == CALL_WITH_REGD_ARG
}

/// The address or cookie in w1 and w2.
pub open spec fn joined(x: [u64; 8]) -> u64 {
    pair(low(x[2]), low(x[1]))
}

/// The upper half comes first, in x1, and of each register only the low 32 bits count.
pub proof fn address_is_high_then_low(x: [u64; 8])
    ensures
        joined(x) == x[1] % 0x1_0000_0000 * 0x1_0000_0000 + x[2] % 0x1_0000_0000,
{
}

/// The registration that holds the message.
pub open spec fn own_memory(k: Known, x: [u64; 8]) -> Option<int> {
    if low(x[0]) == CALL_WITH_REGD_ARG {
        named(k.all, joined(x))
    } else {
        None
    }
}

/// Where the message lies. None if there is no normal memory that we may use.
pub open spec fn message_place(k: Known, x: [u64; 8]) -> Option<Place> {
    if low(x[0]) == CALL_WITH_REGD_ARG {
        match named(k.all, joined(x)) {
            Some(o) => k.all[o]->Some_0.place(low(x[3])),
            None => None,
        }
    } else if k.ram.normal(joined(x)) {
        Some(Place { page: joined(x), offset: 0, room: PAGE as usize })
    } else {
        None
    }
}

/// A message in registered memory lies in one page of normal memory, and is aligned.
pub proof fn place_is_good(k: Known, o: int, at: u32)
    requires
        k.sound(),
        0 <= o < k.all.len(),
        k.all[o] matches Some(m) && m.place(at) is Some,
    ensures
        k.all[o]->Some_0.place(at) matches Some(p) && {
            &&& k.ram.normal(p.page)
            &&& p.offset % 8 == 0
            &&& 32 <= p.room
            &&& p.offset + p.room <= PAGE
        },
{
    let m = k.all[o]->Some_0;
    let i = (m.offset + at) / (PAGE as int);
    assert(m.complete());
    assert(0 <= i < m.pages.len());
    assert(k.ram.normal(k.all[o]->Some_0.pages[i]));
}

/// A message in registered memory never goes beyond the size that Linux gave, nor out of its page. The memory may
/// end inside of a page, so this says more than `only_normal_memory_is_touched`.
pub proof fn registered_message_stays_inside(k: Known, x: [u64; 8], m: Seq<Moved>)
    requires
        k.sound(),
        low(x[0]) == CALL_WITH_REGD_ARG,
        message_place(k, x) is Some,
    ensures
        ({
            let (p, own) = (message_place(k, x)->Some_0, k.all[named(k.all, joined(x))->Some_0]->Some_0);
            let from = own.offset + low(x[3]);
            &&& own.cookie == joined(x)
            &&& low(x[3]) + p.room <= own.size
            &&& p.offset + p.room <= PAGE
            &&& p.page == own.pages[from / (PAGE as int)]
            &&& p.offset == from % (PAGE as int)
            // With the second message.
            &&& !(request_of(k, x, m) is Refuse) ==> low(x[3]) + message_size(high(m[0].words()[3])) + message_size(RPC_PARAMS)
                <= own.size
        }),
{
    assert(has_cookie(k.all, named(k.all, joined(x))->Some_0, joined(x)));
}

/// Where the pages of a page list lead.
pub ghost enum Listed {
    /// These pages so far. The next page of the list should be at `next`.
    More { pages: Seq<u64>, next: u64 },
    Complete { pages: Seq<u64> },
    /// It names a page that is not normal memory.
    Bad,
    /// This is not a reading of the list.
    Wrong,
}

/// The list begins at `list` and has to name `total` pages. `reads` are its pages as they were read.
pub open spec fn listed(ram: Ram, total: int, list: u64, reads: Seq<Moved>) -> Listed
    decreases reads.len(),
{
    if reads.len() == 0 {
        Listed::More { pages: Seq::empty(), next: list }
    } else {
        match (listed(ram, total, list, reads.drop_last()), reads.last()) {
            (Listed::More { pages, next }, Moved::Read { page, offset, words }) => {
                let missing = total - pages.len();
                let n = if missing < PAGE_WORDS - 1 { missing } else { PAGE_WORDS - 1 };
                if page != next || !ram.normal(page) || offset != 0 || words.len() != PAGE_WORDS {
                    Listed::Wrong
                } else if !(forall|i: int| 0 <= i < n ==> ram.normal(#[trigger] words[i])) {
                    Listed::Bad
                } else if pages.len() + n == total {
                    Listed::Complete { pages: pages + words.subrange(0, n) }
                } else {
                    Listed::More { pages: pages + words.subrange(0, n), next: words[PAGE_WORDS - 1] }
                }
            },
            _ => Listed::Wrong,
        }
    }
}

/// The request is done, or refused with this result. `lists` is what was read for it.
pub open spec fn settles(k: Known, own: Option<int>, q: Request, lists: Seq<Moved>, z: Known, ret: u32) -> bool {
    match q {
        Request::Refuse { .. } => false,
        Request::Answer { ret: r } => ret == r && lists.len() == 0 && z == k,
        Request::Unregister { cookie } => lists.len() == 0 && match named(k.all, cookie) {
            Some(o) if own != Some(o) => ret == TEE_SUCCESS && z == k.without(o),
            _ => ret == TEE_ERROR_BAD_PARAMETERS && z == k,
        },
        Request::Register { cookie, list, offset, size } => {
            let total = page_count(offset, size);
            let b = cleared(k, own, cookie);
            if own is Some && named(k.all, cookie) == own {
                ret == TEE_ERROR_BAD_PARAMETERS && lists.len() == 0 && z == k
            } else if b.full() || !room_for(b.pieces, total) {
                ret == TEE_ERROR_OUT_OF_MEMORY && lists.len() == 0 && z == b
            } else {
                match listed(k.ram, total, list, lists) {
                    Listed::Complete { pages } => ret == TEE_SUCCESS && exists|o: int, handle: u32| #[trigger]
                        added(b, z, o, Registered { cookie, handle, offset, size, pages }),
                    Listed::More { next, .. } => ret == TEE_ERROR_BAD_PARAMETERS && z == b && !k.ram.normal(next),
                    Listed::Bad => ret == TEE_ERROR_BAD_PARAMETERS && z == b,
                    Listed::Wrong => false,
                }
            }
        },
    }
}

pub open spec fn code(w0: u32) -> Seq<u32> {
    seq![w0, 0, 0, 0]
}

/// What the message is that was read first.
pub open spec fn request_of(k: Known, x: [u64; 8], m: Seq<Moved>) -> Request {
    request(m[0].words(), message_place(k, x)->Some_0.room as int, low(x[0]) != CALL_WITH_ARG)
}

/// The first thing that is moved is one copy of the message.
pub open spec fn reads_message(p: Place, m: Seq<Moved>) -> bool {
    &&& m.len() > 0
    &&& m[0] == (Moved::Read { page: p.page, offset: p.offset as int, words: m[0].words() })
    &&& m[0].words().len() == copy_words(p.room as int)
}

/// A call on core `core` with registers `x`, from `k` to `z`. `m` is all that was moved, in this order, and
/// `r` the answer in w0 to w3.
pub open spec fn does(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>) -> bool {
    let function = low(x[0]);
    if !k.started || !takes_message(function) && function != RETURN_FROM_RPC {
        r == code(RETURN_UNKNOWN_FUNCTION) && m.len() == 0 && z == k
    } else if function == RETURN_FROM_RPC {
        r == code(RETURN_ERESUME) && m.len() == 0 && z == k
    } else if message_place(k, x) is None {
        r == code(RETURN_EBADADDR) && m.len() == 0 && z == k
    } else if core >= CORES {
        r == code(RETURN_EBUSY) && m.len() == 0 && z == k
    } else {
        let p = message_place(k, x)->Some_0;
        &&& reads_message(p, m)
        &&& match request_of(k, x, m) {
            Request::Refuse { code: w0 } => r == code(w0) && m.len() == 1 && z == k,
            q => {
                let ret = result_of(m);
                &&& r == code(RETURN_OK)
                &&& m.len() >= 2
                &&& m.last() == (Moved::Write {
                    page: p.page,
                    offset: p.offset + 8,
                    words: answer_words(m[0].words(), ret),
                })
                &&& settles(k, own_memory(k, x), q, m.subrange(1, m.len() - 1), z, ret)
            },
        }
    }
}

/// `ret` as the last write puts it into the message.
pub open spec fn result_of(m: Seq<Moved>) -> u32 {
    high(m.last().words()[1])
}

/// A call that is not accepted has touched nothing: no byte of normal memory, and no registration. Nor do
/// w1 to w3 say anything.
pub proof fn refusal_writes_nothing(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>)
    requires
        does(k, core, x, z, m, r),
        r[0] != RETURN_OK,
    ensures
        z == k,
        r == code(r[0]),
        forall|i: int| 0 <= i < m.len() ==> #[trigger] m[i] is Read,
{
}

/// An accepted call writes once, at its end: three words of the header of its own message. They hold what
/// Linux had written there, the result, and constants.
pub proof fn only_the_answer_is_written(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>)
    requires
        does(k, core, x, z, m, r),
        r[0] == RETURN_OK,
    ensures
        r == code(RETURN_OK),
        m.len() >= 2,
        message_place(k, x) matches Some(p) && m.last() == (Moved::Write {
            page: p.page,
            offset: p.offset + 8,
            words: answer_words(m[0].words(), result_of(m)),
        }),
        forall|i: int| 0 <= i < m.len() - 1 ==> #[trigger] m[i] is Read,
{
    let lists = m.subrange(1, m.len() - 1);
    refused_requests_have_an_error(k, x, m);
    if request_of(k, x, m) is Register && lists.len() > 0 {
        let q = request_of(k, x, m);
        listed_reads_the_list(k.ram, page_count(q->offset, q->size), q->list, lists);
    }
    assert forall|i: int| 0 <= i < m.len() - 1 implies #[trigger] m[i] is Read by {
        if i > 0 {
            assert(m[i] == lists[i - 1]);
        }
    }
}

/// No code for a refusal is the one for success.
proof fn refused_requests_have_an_error(k: Known, x: [u64; 8], m: Seq<Moved>)
    ensures
        request_of(k, x, m) matches Request::Refuse { code } ==> code != RETURN_OK,
{
}

/// A reading of a list reads whole pages of normal memory, and nothing else.
proof fn listed_reads_the_list(ram: Ram, total: int, list: u64, reads: Seq<Moved>)
    requires
        !(listed(ram, total, list, reads) is Wrong),
    ensures
        forall|i: int| 0 <= i < reads.len() ==> {
            &&& #[trigger] reads[i] is Read
            &&& ram.normal(reads[i].page())
            &&& reads[i].offset() == 0
            &&& reads[i].words().len() == PAGE_WORDS
        },
    decreases reads.len(),
{
    if reads.len() > 0 {
        let before = reads.drop_last();
        listed_reads_the_list(ram, total, list, before);
        assert forall|i: int| 0 <= i < reads.len() implies {
            &&& #[trigger] reads[i] is Read
            &&& ram.normal(reads[i].page())
            &&& reads[i].offset() == 0
            &&& reads[i].words().len() == PAGE_WORDS
        } by {
            if i < before.len() {
                assert(reads[i] == before[i]);
            }
        }
    }
}

/// Whatever Linux passes and writes: no byte outside of normal memory is read or written, and no access
/// leaves its page.
pub proof fn only_normal_memory_is_touched(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>, i: int)
    requires
        k.sound(),
        does(k, core, x, z, m, r),
        0 <= i < m.len(),
    ensures
        k.ram.normal(m[i].page()),
        0 <= m[i].offset(),
        m[i].offset() % 8 == 0,
        m[i].offset() + 8 * m[i].words().len() <= PAGE,
{
    if low(x[0]) == CALL_WITH_REGD_ARG {
        let o = named(k.all, joined(x))->Some_0;
        assert(has_cookie(k.all, o, joined(x)));
        place_is_good(k, o, low(x[3]));
    }
    if 0 < i < m.len() - 1 {
        only_the_answer_is_written(k, core, x, z, m, r);
        let lists = m.subrange(1, m.len() - 1);
        let q = request_of(k, x, m);
        listed_reads_the_list(k.ram, page_count(q->offset, q->size), q->list, lists);
        assert(m[i] == lists[i - 1]);
    }
}

/// `SUCCESS` for a registration: it is there, under the cookie that Linux chose, with the range that it gave, and
/// exactly the pages of the list as it was read. An older one with this cookie is gone, and all others are as before.
pub proof fn registered_means_done(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>) -> (o: int)
    requires
        k.sound(),
        does(k, core, x, z, m, r),
        r[0] == RETURN_OK,
        result_of(m) == TEE_SUCCESS,
        request_of(k, x, m) is Register,
    ensures
        request_of(k, x, m) matches Request::Register { cookie, list, offset, size } && {
            &&& k.all[o] matches Some(old) ==> old.cookie == cookie
            &&& z.all[o] matches Some(new) && new.cookie == cookie && new.offset == offset && new.size == size && new.complete()
                && listed(k.ram, page_count(offset, size), list, m.subrange(1, m.len() - 1)) == (Listed::Complete { pages: new.pages })
            &&& forall|p: int|
                0 <= p < k.all.len() && p != o ==> #[trigger] z.all[p] == if has_cookie(k.all, p, cookie) { None } else { k.all[p] }
            &&& forall|c: u64| c != cookie ==> named(z.all, c) is Some == #[trigger] named(k.all, c) is Some
            &&& named(z.all, cookie) == Some(o)
        },
{
    let q = request_of(k, x, m);
    let (cookie, offset, size) = (q->Register_cookie, q->offset, q->size);
    let lists = m.subrange(1, m.len() - 1);
    let total = page_count(offset, size);
    let pages = listed(k.ram, total, q->list, lists)->Complete_pages;
    complete_list_has_all(k.ram, total, q->list, lists);
    let b = cleared(k, own_memory(k, x), cookie);
    if let Some(p) = named(k.all, cookie) {
        assert(has_cookie(k.all, p, cookie));
    }
    assert forall|p: int| 0 <= p < k.all.len() implies #[trigger] b.all[p] == if has_cookie(k.all, p, cookie) { None } else { k.all[p] } by {
        if has_cookie(k.all, p, cookie) {
            cookie_names_one(k.all, p, cookie);
        }
    }
    let (o, handle) = choose|o: int, handle: u32| #[trigger] added(b, z, o, Registered { cookie, handle, offset, size, pages });
    let new = Registered { cookie, handle, offset, size, pages };
    assert(added(b, z, o, new));
    assert(b.all[o] is None);
    assert forall|c: u64| c != cookie implies named(z.all, c) is Some == #[trigger] named(k.all, c) is Some by {
        if named(k.all, c) is Some {
            let p = choose|p: int| has_cookie(k.all, p, c);
            assert(has_cookie(z.all, p, c));
        }
        if named(z.all, c) is Some {
            let p = choose|p: int| has_cookie(z.all, p, c);
            assert(has_cookie(k.all, p, c));
        }
    }
    assert(has_cookie(z.all, o, cookie));
    let p = named(z.all, cookie)->Some_0;
    assert(has_cookie(z.all, p, cookie));
    if p != o {
        assert(z.all[p] == b.all[p]);
    }
    o
}

proof fn complete_list_has_all(ram: Ram, total: int, list: u64, reads: Seq<Moved>)
    requires
        total >= 0,
    ensures
        match listed(ram, total, list, reads) {
            Listed::Complete { pages } => pages.len() == total,
            Listed::More { pages, .. } => pages.len() <= total,
            _ => true,
        },
    decreases reads.len(),
{
    if reads.len() > 0 {
        complete_list_has_all(ram, total, list, reads.drop_last());
    }
}

/// `SUCCESS` for the end of a registration: it is gone, and it was the one with this cookie. All others stay.
/// `Adapter::between_calls` adds that then the core has released its object.
pub proof fn unregistered_means_gone(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>)
    requires
        k.sound(),
        does(k, core, x, z, m, r),
        r[0] == RETURN_OK,
        result_of(m) == TEE_SUCCESS,
        request_of(k, x, m) is Unregister,
    ensures
        request_of(k, x, m) matches Request::Unregister { cookie } && {
            &&& named(k.all, cookie) matches Some(o) && 0 <= o < k.all.len() && z.all == k.all.update(o, None)
            &&& named(z.all, cookie) is None
        },
{
    let cookie = request_of(k, x, m)->Unregister_cookie;
    let o = named(k.all, cookie)->Some_0;
    assert(has_cookie(k.all, o, cookie));
    assert forall|p: int| !#[trigger] has_cookie(z.all, p, cookie) by {
        if has_cookie(z.all, p, cookie) {
            assert(has_cookie(k.all, p, cookie));
            cookie_names_one(k.all, p, cookie);
        }
    }
}

/// `SUCCESS` means that memory was registered or unregistered, since we have nothing else to do for Linux. Any other
/// result means that nothing was added, and all is as before, but for one case: a registration that failed under a
/// cookie that was in use. Then the old one is gone.
pub proof fn success_means_done(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>)
    requires
        does(k, core, x, z, m, r),
        r[0] == RETURN_OK,
    ensures
        match request_of(k, x, m) {
            Request::Register { cookie, .. } => {
                let b = cleared(k, own_memory(k, x), cookie);
                &&& result_of(m) == TEE_SUCCESS <==> z.all != b.all
                &&& result_of(m) != TEE_SUCCESS ==> z == b
                &&& named(k.all, cookie) is None ==> b == k
            },
            Request::Unregister { .. } => {
                &&& result_of(m) == TEE_SUCCESS <==> z.all != k.all
                &&& result_of(m) != TEE_SUCCESS ==> z == k
            },
            _ => result_of(m) != TEE_SUCCESS && z == k,
        },
{
    match request_of(k, x, m) {
        Request::Register { cookie, offset, size, .. } => {
            if result_of(m) == TEE_SUCCESS {
                let b = cleared(k, own_memory(k, x), cookie);
                let pages = listed(
                    k.ram,
                    page_count(offset, size),
                    request_of(k, x, m)->list,
                    m.subrange(1, m.len() - 1),
                )->Complete_pages;
                let (o, handle) = choose|o: int, handle: u32| #[trigger]
                    added(b, z, o, Registered { cookie, handle, offset, size, pages });
                assert(added(b, z, o, Registered { cookie, handle, offset, size, pages }));
                assert(z.all[o] is Some);
            }
        },
        Request::Unregister { cookie } => {
            if result_of(m) == TEE_SUCCESS {
                let o = named(k.all, cookie)->Some_0;
                assert(has_cookie(k.all, o, cookie));
                assert(z.all[o] is None);
            }
        },
        _ => {},
    }
}

/// A registration ends only by a message with its own cookie, which takes it back or registers memory anew. It never
/// changes, and does not end while the message lies in it.
pub proof fn others_keep_their_memory(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>, o: int)
    requires
        k.sound(),
        does(k, core, x, z, m, r),
        0 <= o < k.all.len(),
        k.all[o] is Some,
        z.all[o] != k.all[o],
    ensures
        own_memory(k, x) != Some(o),
        match request_of(k, x, m) {
            Request::Unregister { cookie } => cookie == k.all[o]->Some_0.cookie && z.all[o] is None,
            Request::Register { cookie, .. } => {
                &&& cookie == k.all[o]->Some_0.cookie
                &&& z.all[o] is Some ==> result_of(m) == TEE_SUCCESS
            },
            _ => false,
        },
{
    match request_of(k, x, m) {
        Request::Unregister { cookie } => assert(has_cookie(k.all, named(k.all, cookie)->Some_0, cookie)),
        Request::Register { cookie, .. } => {
            if named(k.all, cookie) is Some {
                assert(has_cookie(k.all, named(k.all, cookie)->Some_0, cookie));
            }
        },
        _ => {},
    }
}

/// What a well-behaved Linux finds in normal memory, as long as it does not write there: page `page` holds
/// `memory(page)`.
pub open spec fn reads_are_true(memory: spec_fn(u64) -> Seq<u64>, m: Seq<Moved>) -> bool {
    forall|i: int| 0 <= i < m.len() ==> (#[trigger] m[i] matches Moved::Read { page, offset, words } ==> {
        offset == 0 && words.len() == PAGE_WORDS ==> words == memory(page)
    })
}

/// How the driver of Linux lays out a list of `pages`: 511 of them in each page of the list, then the address of the
/// next page of the list. `nodes` are the addresses of these pages. What lies after the last entry is left open.
pub open spec fn list_is_good(ram: Ram, memory: spec_fn(u64) -> Seq<u64>, nodes: Seq<u64>, pages: Seq<u64>) -> bool {
    &&& pages.len() > 0
    &&& (nodes.len() - 1) * 511 < pages.len() <= nodes.len() * 511
    &&& forall|i: int| 0 <= i < pages.len() ==> ram.normal(#[trigger] pages[i])
    &&& forall|n: int| 0 <= n < nodes.len() ==> ram.normal(#[trigger] nodes[n]) && memory(nodes[n]).len() == PAGE_WORDS
    &&& forall|n: int| 0 <= n < nodes.len() - 1 ==> memory(#[trigger] nodes[n])[511] == nodes[n + 1]
    &&& forall|i: int| 0 <= i < pages.len() ==> #[trigger] pages[i] == memory(nodes[i / 511])[i % 511]
}

/// How far a reading of a good list can be.
proof fn good_list_is_followed(ram: Ram, memory: spec_fn(u64) -> Seq<u64>, nodes: Seq<u64>, pages: Seq<u64>, reads: Seq<Moved>)
    requires
        list_is_good(ram, memory, nodes, pages),
        reads_are_true(memory, reads),
        !(listed(ram, pages.len() as int, nodes[0], reads) is Wrong),
    ensures
        match listed(ram, pages.len() as int, nodes[0], reads) {
            Listed::Complete { pages: p } => p == pages,
            Listed::More { pages: p, next } => {
                &&& reads.len() < nodes.len()
                &&& p == pages.take(reads.len() as int * 511)
                &&& next == nodes[reads.len() as int]
            },
            _ => false,
        },
    decreases reads.len(),
{
    let total = pages.len() as int;
    if reads.len() == 0 {
        assert(pages.take(0) =~= Seq::empty());
    } else {
        let n = reads.len() - 1;
        let before = reads.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies (#[trigger] before[i] matches Moved::Read { page, offset, words } ==> {
            offset == 0 && words.len() == PAGE_WORDS ==> words == memory(page)
        }) by {
            assert(before[i] == reads[i]);
        }
        good_list_is_followed(ram, memory, nodes, pages, before);
        assert(reads.last() == reads[n]);
        let words = reads.last().words();
        assert(words == memory(nodes[n]));
        let have = n * 511;
        let missing = total - have;
        let count = if missing < 511 { missing } else { 511int };
        assert forall|i: int| 0 <= i < count implies #[trigger] words[i] == pages[have + i] by {
            assert((have + i) / 511 == n && (have + i) % 511 == i) by (nonlinear_arith)
                requires
                    have == n * 511,
                    0 <= i < 511,
            ;
        }
        assert forall|i: int| 0 <= i < count implies ram.normal(#[trigger] words[i]) by {
            assert(ram.normal(pages[have + i]));
        }
        assert(pages.take(have) + words.subrange(0, count) =~= pages.take(have + count));
        assert(pages.take(total) =~= pages);
        if have + count != total {
            assert(have + 511 == reads.len() * 511) by (nonlinear_arith)
                requires
                    have == n * 511,
                    n == reads.len() - 1,
            ;
            assert(n < nodes.len() - 1) by (nonlinear_arith)
                requires
                    n * 511 + 511 < total,
                    total <= nodes.len() * 511,
            ;
        }
    }
}

/// We do not refuse without a reason: with a free entry, room, and a list as the driver of Linux makes it, the memory gets
/// registered with these pages. The cookie may be in use, as after a kexec. Then the entry and the room of the old
/// registration count as free, and only a message that lies in it is refused.
pub proof fn good_registration_succeeds(
    k: Known,
    core: usize,
    x: [u64; 8],
    z: Known,
    m: Seq<Moved>,
    r: Seq<u32>,
    memory: spec_fn(u64) -> Seq<u64>,
    nodes: Seq<u64>,
    pages: Seq<u64>,
)
    requires
        k.started,
        does(k, core, x, z, m, r),
        r[0] == RETURN_OK,
        request_of(k, x, m) matches Request::Register { cookie, list, offset, size } && {
            let b = cleared(k, own_memory(k, x), cookie);
            &&& named(k.all, cookie) is None || named(k.all, cookie) != own_memory(k, x)
            &&& !b.full()
            &&& room_for(b.pieces, page_count(offset, size))
            &&& list == nodes[0]
            &&& pages.len() == page_count(offset, size)
        },
        list_is_good(k.ram, memory, nodes, pages),
        reads_are_true(memory, m.subrange(1, m.len() - 1)),
    ensures
        result_of(m) == TEE_SUCCESS,
        request_of(k, x, m) matches Request::Register { cookie, offset, size, .. } && exists|o: int, handle: u32| #[trigger]
            added(cleared(k, own_memory(k, x), cookie), z, o, Registered { cookie, handle, offset, size, pages }),
{
    good_list_is_followed(k.ram, memory, nodes, pages, m.subrange(1, m.len() - 1));
}

/// A cookie that is in use never leads to a refusal for want of an entry, nor for want of room if the new memory is not
/// larger than the old. So a new kernel does not run out by using the cookies of the one before it.
pub proof fn used_cookie_has_room(k: Known, own: Option<int>, cookie: u64, len: int)
    requires
        k.sound(),
        named(k.all, cookie) matches Some(o) && own != Some(o) && (k.pieces[o] matches Some(p) && 0 <= p.first && 0 <= len <= p.len
            && p.first + p.len <= POOL_PAGES),
        pieces_are_apart(k.pieces),
        k.pieces.len() == k.all.len(),
    ensures
        !cleared(k, own, cookie).full(),
        room_for(cleared(k, own, cookie).pieces, len),
{
    let o = named(k.all, cookie)->Some_0;
    assert(has_cookie(k.all, o, cookie));
    assert(cleared(k, own, cookie).all[o] is None);
    forgotten_piece_is_free(k.pieces, o, len);
}

/// Nor do we keep memory registered that Linux takes back in the right way.
pub proof fn good_unregistration_succeeds(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>)
    requires
        does(k, core, x, z, m, r),
        r[0] == RETURN_OK,
        request_of(k, x, m) matches Request::Unregister { cookie } && named(k.all, cookie) is Some && own_memory(k, x) != named(
            k.all,
            cookie,
        ),
    ensures
        result_of(m) == TEE_SUCCESS,
{
}

/// The call with which the driver of Linux looks for devices: a message with the two parameters of a session, in a page
/// of normal memory. It is answered with `ITEM_NOT_FOUND`, and `session` is 0. So the driver goes on without devices.
pub proof fn open_session_is_answered(k: Known, core: usize, x: [u64; 8], z: Known, m: Seq<Moved>, r: Seq<u32>)
    requires
        k.started,
        core < CORES,
        does(k, core, x, z, m, r),
        low(x[0]) == CALL_WITH_ARG || low(x[0]) == CALL_WITH_RPC_ARG,
        k.ram.normal(joined(x)),
        ({
            let words = m[0].words();
            &&& low(words[0]) == CMD_OPEN_SESSION
            &&& high(words[3]) == 2
            &&& words[4] == ATTR_SESSION
            &&& words[8] == ATTR_SESSION
            &&& words[11] == 0
        }),
    ensures
        r == code(RETURN_OK),
        z == k,
        m.len() == 2,
        result_of(m) == TEE_ERROR_ITEM_NOT_FOUND,
        low(m[1].words()[0]) == 0,
        low(m[1].words()[2]) == TEE_ORIGIN_TEE,
{
    well_formed_open_is_not_found(m[0].words(), PAGE as int, low(x[0]) != CALL_WITH_ARG);
    let words = m[0].words();
    assert(low(pair(0, high(words[1]))) == 0);
    assert(low(pair(TEE_ORIGIN_TEE, high(words[3]))) == TEE_ORIGIN_TEE);
}

} // verus!
