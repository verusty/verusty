//! The programs for S-EL0 that are part of the image. build.rs builds and packs them.

use core::ops::Range;

use verusty_calls::calls::BuiltIn;
use verusty_space::spaces::Program;

/// Whole pages, so that each can be mapped by itself.
#[repr(C, align(4096))]
struct Pages<const N: usize>([u8; N]);

const TA_BYTES: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/ta.bin"));
const SERVICE_BYTES: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/service.bin"));

// link.ld gives them a range of their own.
#[link_section = ".programs"]
static TA: Pages<{ TA_BYTES.len() }> = Pages(*include_bytes!(concat!(env!("OUT_DIR"), "/ta.bin")));
#[link_section = ".programs"]
static SERVICE: Pages<{ SERVICE_BYTES.len() }> =
    Pages(*include_bytes!(concat!(env!("OUT_DIR"), "/service.bin")));

/// bd109f21-175f-439b-a758-04ff04d4a284, as the two words lie in a message.
const TEST_TA: [u64; 2] = [0x9b43_5f17_219f_10bd, 0x84a2_d404_ff04_58a7];

pub fn built_in() -> BuiltIn {
    let ta: Program = include!(concat!(env!("OUT_DIR"), "/ta.rs"));
    let service: Program = include!(concat!(env!("OUT_DIR"), "/service.rs"));
    BuiltIn {
        uuid: TEST_TA,
        ta: Program {
            image: &raw const TA as u64,
            ..ta
        },
        service: Program {
            image: &raw const SERVICE as u64,
            ..service
        },
    }
}

/// Where programs lie in the image, and nothing else. The kernel maps this read-only.
pub fn range() -> Range<u64> {
    extern "C" {
        static __programs_start: u8;
        static __programs_end: u8;
    }
    &raw const __programs_start as u64..&raw const __programs_end as u64
}
