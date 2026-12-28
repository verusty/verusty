//! The registers of FF-A, written down once more, as they were seen between Linux, TF-A and OP-TEE.
use verusty_manager::abi::*;
use verusty_manager::descriptor::read_head;
use verusty_manager::handle::{make_handle, read_handle, Run};

#[test]
fn answers() {
    let id = 0x4000_0123_4567_89ab;
    for (a, x) in [
        (
            Answer::Version,
            [0x8400_0070, 0x8000_ffff, 0x8000_0009, 0x1_0001],
        ),
        (
            Answer::PowerDone,
            [0x8400_0070, 0x8000_ffff, 0x8000_0002, 0],
        ),
        (Answer::Resume, [0x8400_007c, 0, 0, 0]),
        (Answer::Done, [0x8400_0061, 0, 0, 0]),
        (Answer::Listed, [0x8400_0061, 0, 1, 0x18]),
        (
            Answer::Failed { code: DENIED },
            [0x8400_0060, 0, 0xffff_fffa, 0],
        ),
        (
            Answer::Shared { id },
            [0x8400_0061, 0, 0x4567_89ab, 0x4000_0123],
        ),
        (
            Answer::More { id, sent: 0x1000 },
            [0x8400_007a, 0x4567_89ab, 0x4000_0123, 0x1000],
        ),
    ] {
        assert_eq!(answer(a)[..4], x);
        assert_eq!(answer(a)[4..], [0; 4]);
    }
    let w = [1, 2, 3, 4, 5];
    assert_eq!(
        answer(Answer::Reply { w }),
        [0x8400_0070, 0x8001_0000, 0, 1, 2, 3, 4, 5]
    );
}

#[test]
fn one_page_as_linux_writes_it() {
    let mut w = [0x5555; 512];
    w[..12].copy_from_slice(&[
        0x2f0000,
        0,
        0,
        0x1_0000_0010,
        0x30,
        0,
        0x40_0002_8001,
        0,
        0x1_0000_0001,
        0,
        0x479f_3000,
        1,
    ]);
    let h = read_head(&w, 0x60, 0x60).unwrap();
    assert_eq!((h.pages, h.ranges), (1, 1));
    assert!(read_head(&w, 0x60, 0x50).is_none());
    assert!(read_head(&w, 0x70, 0x60).is_none());
    for i in 0..10 {
        let mut v = w;
        v[i] ^= 1 << 40;
        assert!(read_head(&v, 0x60, 0x60).is_none(), "{i}");
    }
    let r = Run {
        page: 0x479f3,
        pages: 1,
    };
    assert_eq!(make_handle(r, 3), 0x4000_c000_0004_79f3);
    assert!(read_handle(make_handle(r, 3)) == Some(r));
    assert!(read_handle(u64::MAX).is_none() && read_handle(0x3fff_ffff_ffff_ffff).is_none());
}
