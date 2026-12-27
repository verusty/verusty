//! What counts as normal memory, the page tables, and the registry, on the host.
use verusty_adapter::config::*;
use verusty_adapter::machine::Adapter;
use verusty_adapter::ram::{RamMap, Range, ADDRESSES};
use verusty_adapter::registry::{ListStep, Registry};
use verusty_adapter::window::*;

/// The kernel keeps it in static memory as well, since it is too large for a stack.
static ADAPTER: Adapter = Adapter::empty();

const SECURE: Range = Range {
    start: 0x0e00_0000,
    end: 0x0f00_0000,
};
const RAM: u64 = 0x4000_0000;

#[test]
fn no_memory_is_normal_by_default() {
    let map = RamMap::new(Range { start: 0, end: 0 });
    assert!(!map.is_normal(0));
    assert!(!map.is_normal(RAM));
}

#[test]
fn ranges_from_the_device_tree() {
    let mut map = RamMap::new(SECURE);
    // Any overlap with secure memory, no whole page, too large.
    for (start, size) in [
        (SECURE.start, 0x100_0000),
        (0, SECURE.start + 1),
        (SECURE.end - 1, PAGE * 4),
        (0, RAM),
        (SECURE.start + PAGE, PAGE),
        (RAM, 0),
        (RAM + 1, PAGE),
        (RAM, PAGE - 1),
        (ADDRESSES - PAGE, PAGE + 1),
        (u64::MAX, u64::MAX),
        (u64::MAX - PAGE + 1, PAGE),
    ] {
        assert!(!map.add(start, size), "{start:#x} {size:#x}");
    }
    assert!(map.add(RAM + 1, 3 * PAGE));
    for (page, normal) in [
        (RAM, false),
        (RAM + PAGE, true),
        (RAM + PAGE + 8, false),
        (RAM + 2 * PAGE, true),
        (RAM + 3 * PAGE, false),
        (u64::MAX - PAGE + 1, false),
        (SECURE.start, false),
    ] {
        assert_eq!(map.is_normal(page), normal, "{page:#x}");
    }
    // Right up to secure memory is fine.
    assert!(map.add(SECURE.start - PAGE, PAGE) && map.add(SECURE.end, PAGE));
    assert!(map.is_normal(SECURE.start - PAGE) && map.is_normal(SECURE.end));
    assert!(map.add(ADDRESSES - PAGE, PAGE) && map.is_normal(ADDRESSES - PAGE));
    for i in 4..RAMS as u64 {
        assert!(map.add(RAM + i * 0x10_0000, PAGE));
    }
    assert!(!map.add(2 * RAM, PAGE));
}

/// Boot code needs the tables in pages of their own.
#[test]
fn tables_are_aligned() {
    let window = ADAPTER.window();
    assert_eq!(window.leaf().as_ptr() as u64 % PAGE, 0);
    assert_eq!(window.root().as_ptr() as u64 % PAGE, 0);
}

/// The bits, written out once by hand from the architecture.
#[test]
fn entries_of_the_window() {
    let mut map = RamMap::new(SECURE);
    assert!(map.add(RAM, 4 * PAGE));
    let mut window = Box::new(Window::empty());
    // Not linked yet.
    assert!(!window.open(RAM, false, &map));
    assert!(window.link(0x0e12_3000));
    assert_eq!(window.root()[0], 0x0e12_3003);
    assert!(window.root()[1..].iter().all(|e| *e == 0));
    for (write, entry) in [
        (false, 0x0060_0000_4000_17a7),
        (true, 0x0060_0000_4000_1727),
    ] {
        assert!(window.open(RAM + PAGE, write, &map));
        assert_eq!(window.leaf()[0], entry);
        assert!(window.leaf()[1..].iter().all(|e| *e == 0));
        window.close();
        assert_eq!(window.leaf()[0], 0);
    }
    assert!(!window.open(SECURE.start, false, &map));
    assert!(!window.open(RAM + 4 * PAGE, false, &map));
    assert_eq!(window.leaf()[0], 0);
}

#[test]
fn pieces_of_the_pool() {
    let mut map = RamMap::new(SECURE);
    assert!(map.add(RAM, 1024 * PAGE));
    let mut registry = Box::new(Registry::empty());
    let mut list = [0; PAGE_WORDS];
    let mut fill = |registry: &mut Registry, obj: usize, first: u64, n: u64| {
        for i in 0..n {
            list[i as usize] = RAM + (first + i) * PAGE;
        }
        assert!(registry.take_list(obj, &list, &map) == ListStep::Done);
    };
    let page_of = |registry: &Registry, obj: usize, i: u32| {
        registry.locate(obj, i * PAGE as u32).unwrap().page
    };
    for obj in 0..3 {
        assert!(registry.reserve(obj, 1, 1 + obj as u64, 0, 100 * PAGE));
        fill(&mut registry, obj, 100 * obj as u64, 100);
    }
    // A smaller one goes into the hole, and the others keep their pages.
    registry.forget(1);
    assert!(registry.reserve(5, 1, 9, 0, 60 * PAGE));
    fill(&mut registry, 5, 500, 60);
    assert!(registry.reserve(1, 1, 10, 0, 50 * PAGE));
    fill(&mut registry, 1, 700, 50);
    for i in [0, 49, 99] {
        assert_eq!(page_of(&registry, 0, i), RAM + i as u64 * PAGE);
        assert_eq!(page_of(&registry, 2, i), RAM + (200 + i as u64) * PAGE);
    }
    assert_eq!(page_of(&registry, 5, 59), RAM + 559 * PAGE);
    assert_eq!(page_of(&registry, 1, 49), RAM + 749 * PAGE);
    assert_eq!(registry.find(9), Some((5, 1)));
    assert_eq!(registry.find(2), None);
}
