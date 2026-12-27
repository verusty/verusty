#!/usr/bin/env python3
"""Turn the ELF file of Verusty into the two files that TF-A loads.

bl32.bin         a header that says where the image goes (TF-A: include/lib/optee_utils.h)
bl32_extra1.bin  the image itself

Usage: mkimage.py [--dirty] ELF FOLDER

--dirty makes the image longer: it fills all memory that the entry code must clear, and the stacks, with 0xff.
QEMU's memory starts as zero, so otherwise a mistake in the clearing would not show. For tests only.
"""

import pathlib
import struct
import sys

# Secure DRAM of QEMU virt, as TF-A gives it to BL32. The same range is in link.ld and src/memory.rs of crates/image.
BASE = 0x0E100000
SIZE = 0x00F00000

ET_EXEC, EM_AARCH64 = 2, 183
PT_LOAD, PT_DYNAMIC, PT_INTERP = 1, 2, 3
SHT_RELA, SHT_REL, SHT_RELR = 4, 9, 19


class ImageError(Exception):
    pass


def flatten(elf, dirty=False):
    """The bytes of all loaded segments, from BASE on. Zeros at the end are left to the entry code.

    With `dirty`, memory that has no content in the file is filled with 0xff."""
    if len(elf) < 64 or elf[:6] != b"\x7fELF\x02\x01":
        raise ImageError("not a little-endian ELF64 file")
    (kind, machine, _, entry, phoff, shoff, _, _, phentsize, phnum, shentsize, shnum, _) = struct.unpack_from(
        "<HHIQQQIHHHHHH", elf, 16)
    if kind != ET_EXEC or machine != EM_AARCH64:
        raise ImageError("not a statically linked AArch64 program")
    if entry != BASE:
        raise ImageError(f"entry at {entry:#x}, but TF-A enters at {BASE:#x}")
    for i in range(shnum):
        if struct.unpack_from("<I", elf, shoff + i * shentsize + 4)[0] in (SHT_RELA, SHT_REL, SHT_RELR):
            raise ImageError("has relocations, and nothing would apply them")

    image = bytearray()
    end = BASE
    for i in range(phnum):
        p_type, _, offset, vaddr, paddr, filesz, memsz, _ = struct.unpack_from("<IIQQQQQQ", elf, phoff + i * phentsize)
        if p_type in (PT_DYNAMIC, PT_INTERP):
            raise ImageError("is dynamically linked")
        if p_type != PT_LOAD or memsz == 0:
            continue
        if vaddr != paddr:
            raise ImageError(f"segment at {vaddr:#x} has another load address, {paddr:#x}")
        if paddr < end or paddr + memsz > BASE + SIZE or filesz > memsz or offset + filesz > len(elf):
            raise ImageError(f"segment at {paddr:#x} overlaps another, or lies outside secure memory or the file")
        end = paddr + memsz
        if filesz:
            image.extend(bytes(paddr - BASE - len(image)))
            image.extend(elf[offset:offset + filesz])
        if dirty:
            image.extend(b"\xff" * (end - BASE - len(image)))
    if not image:
        raise ImageError("nothing to load")
    return bytes(image)


def header(size):
    """Version 2, AArch64, no flags, one image; then its load address, high half first, id 0 and size."""
    return struct.pack("<4sBBHI", b"OPTE", 2, 1, 0, 1) + struct.pack("<IIII", BASE >> 32, BASE & 0xFFFFFFFF, 0, size)


def write_images(elf_path, folder, dirty=False):
    image = flatten(pathlib.Path(elf_path).read_bytes(), dirty)
    folder = pathlib.Path(folder)
    (folder / "bl32.bin").write_bytes(header(len(image)))
    (folder / "bl32_extra1.bin").write_bytes(image)
    return len(image)


def main():
    args = sys.argv[1:]
    dirty = args[:1] == ["--dirty"]
    if dirty:
        args.pop(0)
    if len(args) != 2 or args[0].startswith("-"):
        sys.exit(__doc__)
    try:
        size = write_images(args[0], args[1], dirty)
    except (ImageError, OSError, struct.error) as error:
        sys.exit(f"mkimage: {args[0]}: {error}")
    print(f"mkimage: {size} bytes at {BASE:#x}")


if __name__ == "__main__":
    main()
