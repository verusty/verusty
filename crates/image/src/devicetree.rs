//! The device tree that TF-A passes on to the normal world. We read there what normal memory is, and add what
//! Linux has to know of us. It comes from before the normal world runs, so a wrong one is a reason to stop.

use core::ops::Range;

use dtoolkit::error::FdtMutError;
use dtoolkit::fdt::Fdt;
use dtoolkit::fdt_mut::{FdtBuffer, FdtMut};
use dtoolkit::standard::{NodeStandard, Status};
use dtoolkit::{Node, Property, Tree};

/// Room for the tree, from its first byte. TF-A keeps the same room free on this platform.
pub const ROOM: usize = 0x10_0000;

/// Calls `found` for each range of normal memory. Skips nodes that are not enabled: on QEMU one of them is
/// secure memory.
pub fn normal_memory(bytes: &[u8], mut found: impl FnMut(Range<u64>)) {
    // `data` is as much of it as the header says.
    let tree = Fdt::new(bytes.data()).expect("a valid device tree");
    for node in tree.root().children() {
        let is_memory = node
            .property("device_type")
            .is_some_and(|kind| kind.value() == b"memory\0");
        if !is_memory || node.status() != Ok(Status::Okay) {
            continue;
        }
        let ranges = node.reg().expect("reg fits its cells");
        for range in ranges.expect("memory has a reg") {
            let start: u64 = range.address().expect("an address of 64 bits");
            let size: u64 = range.size().expect("a size of 64 bits");
            found(start..start.checked_add(size).expect("a range that ends"));
        }
    }
}

/// Reserves `ours`. Only for the way by `smc` it also adds /firmware/optee: by FF-A Linux finds us without it, and would only log a
/// failed probe. What is there already stays: some boards have both from the start.
pub fn announce(bytes: &mut [u8], ours: Range<u64>, smc: bool) -> Result<(), FdtMutError> {
    let mut tree = FdtMut::new(bytes).expect("a valid device tree");
    let mut root = tree.root_mut();

    if smc {
        let mut firmware = root.find_or_add_child("firmware")?;
        if firmware.child("optee").is_none() {
            let mut optee = firmware.add_child("optee")?;
            optee.add_property("compatible", "linaro,optee-tz")?;
            optee.add_property("method", "smc")?;
        }
    }

    if root.child("reserved-memory").is_none() {
        let cells = root.as_read_only().address_space();
        let mut parent = root.add_child("reserved-memory")?;
        parent.add_property("#address-cells", cells.address_cells)?;
        parent.add_property("#size-cells", cells.size_cells)?;
        parent.add_property("ranges", ())?;
    }
    let mut parent = root.find_or_add_child("reserved-memory")?;
    let cells = parent.as_read_only().address_space();
    const NAME: &str = "verusty@e100000";
    debug_assert!(ours.start == 0xe10_0000);
    if parent.child(NAME).is_none() {
        let mut node = parent.add_child(NAME)?;
        let mut reg = [0; 16];
        let (address, size) = reg.split_at_mut(4 * cells.address_cells as usize);
        put(address, ours.start);
        let size = &mut size[..4 * cells.size_cells as usize];
        put(size, ours.end - ours.start);
        let length = 4 * (cells.address_cells + cells.size_cells) as usize;
        node.add_property("reg", &reg[..length])?;
        node.add_property("no-map", ())?;
    }
    Ok(())
}

/// Writes a number into one or two cells.
fn put(cells: &mut [u8], value: u64) {
    match cells.len() {
        4 => cells.copy_from_slice(&u32::try_from(value).expect("fits a cell").to_be_bytes()),
        8 => cells.copy_from_slice(&value.to_be_bytes()),
        other => panic!("{other} bytes for a number"),
    }
}
