#!/usr/bin/env python3
"""Turn the ELF file of a program for S-EL0 into what the kernel needs to build its address space.

NAME.bin  whole pages: code, constants, first content of data
NAME.rs   how many pages there are of each kind, and the entry: the fields of `Program` in crates/space/src/spaces.rs

Usage: pack.py [--service] ELF FOLDER NAME
       pack.py --self-test

The kernel maps nothing but these pages, checks only the numbers, and applies no relocations. So this refuses every
program that is laid out in another way, and code with an instruction that would end in TF-A. TF-A stops the machine
then, and EL1 cannot prevent it.

--service: the program must have two zeroed pages, for its input and output.
"""

import pathlib
import struct
import sys

PAGE = 4096
# As in crates/space/src/spaces.rs, and in crates/user/link.ld.
USER = 0x40000000
REGION_PAGES = 512

ET_EXEC, EM_AARCH64 = 2, 183
PT_LOAD, PT_DYNAMIC, PT_INTERP, PT_TLS = 1, 2, 3, 7
SHT_RELA, SHT_DYNAMIC, SHT_REL, SHT_RELR = 4, 6, 9, 19
X, W, R = 1, 2, 4


class PackError(Exception):
    pass


def forbidden(word):
    """Why S-EL0 must not have this instruction, or None."""
    if word & 0xFFE0FC00 == 0x9AC03000:
        return "PACGA, which TF-A does not allow the secure world"
    # MRS or MSR with op0 = 3, op1 = 3, CRn = 13. With CRm = 0 these are TPIDR_EL0 and its like.
    if word & 0xFFDFF000 == 0xD51BD000 and word >> 8 & 0xF >= 2:
        return "a register of the activity monitors, which TF-A does not allow the secure world"
    return None


def whole_pages(what, size):
    if size % PAGE:
        raise PackError(f"{what}: {size:#x} is not a number of whole pages")
    return size // PAGE


def segments(elf):
    """Entry, and address, flags, content and size in memory of each segment that is loaded."""
    if len(elf) < 64 or elf[:7] != b"\x7fELF\x02\x01\x01":
        raise PackError("not a little-endian ELF64 file")
    (kind, machine, _, entry, phoff, shoff, _, _, phentsize, phnum, shentsize, shnum, _) = struct.unpack_from(
        "<HHIQQQIHHHHHH", elf, 16)
    if kind != ET_EXEC or machine != EM_AARCH64:
        raise PackError("not a statically linked AArch64 program")
    if phentsize != 56 or phnum and phoff + phnum * phentsize > len(elf):
        raise PackError("bad program headers")
    # Without them nobody could see relocations.
    if shentsize != 64 or shnum == 0 or shoff + shnum * shentsize > len(elf):
        raise PackError("bad or missing section headers")
    for i in range(shnum):
        if struct.unpack_from("<I", elf, shoff + i * shentsize + 4)[0] in (SHT_RELA, SHT_REL, SHT_RELR, SHT_DYNAMIC):
            raise PackError("has relocations, and nothing would apply them")
    found = []
    for i in range(phnum):
        p_type, flags, offset, vaddr, _, filesz, memsz, _ = struct.unpack_from("<IIQQQQQQ", elf, phoff + i * phentsize)
        if p_type in (PT_DYNAMIC, PT_INTERP, PT_TLS):
            raise PackError("is dynamically linked, or has thread-local storage")
        if p_type != PT_LOAD:
            continue
        if filesz > memsz or offset + filesz > len(elf):
            raise PackError(f"segment at {vaddr:#x} lies outside the file, or has more content than memory")
        found.append((vaddr, flags, elf[offset:offset + filesz], memsz))
    return entry, found


def pack(elf, service=False):
    """The pages, and the numbers for `Program`."""
    entry, found = segments(elf)
    # The linker script makes them all, also those without content.
    if [flags for _, flags, _, _ in found] != [R | X, R, R | W, R | W]:
        raise PackError("must have four segments: code, constants, data, stack, with the rights that belong to them, "
                        f"but has {[(hex(at), flags) for at, flags, _, _ in found]}")
    pages = {}
    at = USER + PAGE
    for name, (vaddr, _, content, memsz) in zip(("code", "constants", "data", "stack"), found):
        if name == "stack":
            at += PAGE  # left out, so that an overflow is a crash
        if vaddr != at:
            raise PackError(f"{name} at {vaddr:#x}, not at {at:#x}")
        pages[name] = whole_pages(name, len(content))
        if name in ("code", "constants") and len(content) != memsz:
            raise PackError(f"{name} without content")
        total = whole_pages(name, memsz)
        if name == "data":
            pages["zero"] = total - pages["data"]
        if name == "stack":
            if content:
                raise PackError("a stack with content")
            pages["stack"] = total
        at += memsz
    code, constants, data, _ = (content for _, _, content, _ in found)
    if not pages["code"] or not pages["stack"]:
        raise PackError("no code or no stack")
    if at > USER + REGION_PAGES * PAGE:
        raise PackError(f"ends at {at:#x}, after the 2 MB that a program has")
    if service and pages["zero"] < 2:
        raise PackError("a service needs two zeroed pages")
    if entry % 4 or not USER + PAGE <= entry < USER + PAGE + len(code):
        raise PackError(f"entry at {entry:#x} is not in the code")
    for i, (word,) in enumerate(struct.iter_unpack("<I", code)):
        why = forbidden(word)
        if why:
            raise PackError(f"{word:#010x} at {USER + PAGE + 4 * i:#x} is {why}")
    return code + constants + data, dict(pages, entry=entry)


def write(elf_path, folder, name, service):
    blob, numbers = pack(pathlib.Path(elf_path).read_bytes(), service)
    folder = pathlib.Path(folder)
    (folder / f"{name}.bin").write_bytes(blob)
    fields = "".join(f"    {field}: {value:#x},\n" for field, value in numbers.items())
    (folder / f"{name}.rs").write_text(f"// Made by scripts/pack.py. The address in the image is not known yet.\n"
                                       f"Program {{\n    image: 0,\n{fields}}}\n")
    return numbers


# ---- Test

NOP = 0xD503201F


def make_elf(segments, entry=USER + PAGE, sections=(1,), kind=ET_EXEC, machine=EM_AARCH64, extra=(), cut=None):
    """`segments`: address, flags, content, size in memory. `sections`: types. `extra`: types of more program headers."""
    headers, body = b"", b""
    base = 64 + 56 * (len(segments) + len(extra)) + 64 * len(sections)
    for vaddr, flags, content, memsz in segments:
        headers += struct.pack("<IIQQQQQQ", PT_LOAD, flags, base + len(body), vaddr, vaddr, len(content), memsz, PAGE)
        body += content
    for p_type in extra:
        headers += struct.pack("<IIQQQQQQ", p_type, R, 0, 0, 0, 0, 0, 8)
    shoff = 64 + len(headers)
    table = b"".join(struct.pack("<IIQQQQIIQQ", 0, s, 0, 0, 0, 0, 0, 0, 0, 0) for s in sections)
    start = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack(
        "<HHIQQQIHHHHHH", kind, machine, 1, entry, 64, shoff if sections else 0, 0, 64, 56, len(segments) + len(extra), 64,
        len(sections), 0)
    return (start + headers + table + body)[:cut]


def words(*first, pages=1):
    return struct.pack("<I", NOP) * 7 + b"".join(struct.pack("<I", w) for w in first) + struct.pack("<I", NOP) * (
        pages * PAGE // 4 - 7 - len(first))


def good_parts(code=None, constants=1, data=1, zero=2, stack=2):
    code = words() if code is None else code
    at = USER + PAGE
    parts = []
    for flags, content, memsz in [(R | X, code, len(code)), (R, b"c" * PAGE * constants, PAGE * constants),
                                  (R | W, b"d" * PAGE * data, PAGE * (data + zero))]:
        parts.append((at, flags, content, memsz))
        at += memsz
    return parts + [(at + PAGE, R | W, b"", PAGE * stack)]


def changed(n, **fields):
    """The good parts, with something of part `n` changed."""
    parts = good_parts()
    at, flags, content, memsz = parts[n]
    now = {"at": at, "flags": flags, "content": content, "memsz": memsz, **fields}
    parts[n] = (now["at"], now["flags"], now["content"], now["memsz"])
    return parts


def self_test():
    bad = []
    blob, numbers = pack(make_elf(good_parts()), service=True)
    if blob != words() + b"c" * PAGE + b"d" * PAGE or numbers != dict(
            code=1, constants=1, data=1, zero=2, stack=2, entry=USER + PAGE):
        bad.append("a good program")
    for name, elf in [
            ("no constants, no data", make_elf(good_parts(constants=0, data=0, zero=0))),
            ("full", make_elf(good_parts(stack=REGION_PAGES - 7))),
            ("TPIDR_EL0", make_elf(good_parts(words(0xD53BD040, 0xD51BD040)))),
            ("ordinary PAC and data processing", make_elf(good_parts(words(0xD503233F, 0x9AC02000, 0x9AC03400)))),
            ("PACGA among the constants", make_elf(changed(1, content=words(0x9AC23020))))]:
        try:
            pack(elf)
        except PackError as error:
            bad.append(f"{name} was refused: {error}")

    first, stack = USER + PAGE, good_parts()[3][0]
    refused = [
        ("PACGA x0, x1, x2", "PACGA", make_elf(good_parts(words(0x9AC23020)))),
        ("PACGA with the last registers", "PACGA", make_elf(good_parts(words(0x9ADF33FF)))),
        ("PACGA in the last word", "PACGA", make_elf(good_parts(words(*[NOP] * 1016, 0x9AC03000)))),
        ("AMUSERENR_EL0 read", "activity", make_elf(good_parts(words(0xD53BD260)))),
        ("AMUSERENR_EL0 written", "activity", make_elf(good_parts(words(0xD51BD260)))),
        ("AMEVCNTR00_EL0", "activity", make_elf(good_parts(words(0xD53BD400)))),
        ("empty file", "ELF64", b""),
        ("cut in the header", "ELF64", make_elf(good_parts(), cut=40)),
        ("cut in the content", "outside the file", make_elf(good_parts(), cut=-1)),
        ("cut in the program headers", "program headers", make_elf(good_parts(), cut=100)),
        ("no sections", "section headers", make_elf(good_parts(), sections=())),
        ("RELA", "relocations", make_elf(good_parts(), sections=(1, SHT_RELA))),
        ("REL", "relocations", make_elf(good_parts(), sections=(1, SHT_REL))),
        ("RELR", "relocations", make_elf(good_parts(), sections=(1, SHT_RELR))),
        ("dynamic section", "relocations", make_elf(good_parts(), sections=(SHT_DYNAMIC,))),
        ("dynamic segment", "dynamically", make_elf(good_parts(), extra=(PT_DYNAMIC,))),
        ("interpreter", "dynamically", make_elf(good_parts(), extra=(PT_INTERP,))),
        ("thread-local storage", "dynamically", make_elf(good_parts(), extra=(PT_TLS,))),
        ("position-independent", "statically", make_elf(good_parts(), kind=3)),
        ("for another machine", "statically", make_elf(good_parts(), machine=62)),
        ("a segment too few", "four segments", make_elf(good_parts()[:3])),
        ("a segment too many", "four segments", make_elf(good_parts() + [(stack + 2 * PAGE, R, b"", PAGE)])),
        ("writable code", "four segments", make_elf(changed(0, flags=R | W | X))),
        ("executable constants", "four segments", make_elf(changed(1, flags=R | X))),
        ("executable data", "four segments", make_elf(changed(2, flags=R | W | X))),
        ("executable stack", "four segments", make_elf(changed(3, flags=R | W | X))),
        ("code in the page left out", "code at", make_elf(changed(0, at=USER))),
        ("code in the kernel", "code at", make_elf(changed(0, at=0x0E100000))),
        ("a hole before the constants", "constants at", make_elf(changed(1, at=first + 2 * PAGE))),
        ("constants in the code", "constants at", make_elf(changed(1, at=first))),
        ("no page left out below the stack", "stack at", make_elf(changed(3, at=stack - PAGE))),
        ("half a page of code", "whole pages", make_elf(changed(0, content=words()[:2048], memsz=PAGE))),
        ("half a page of data", "whole pages", make_elf(changed(2, content=b"d" * 100))),
        ("half a page of stack", "whole pages", make_elf(changed(3, memsz=100))),
        ("zeroed code", "without content", make_elf(changed(0, content=words(), memsz=2 * PAGE))),
        ("more content than memory", "more content", make_elf(changed(2, memsz=0))),
        ("stack with content", "stack with", make_elf(changed(3, content=b"s" * PAGE))),
        ("no stack", "no stack", make_elf(changed(3, memsz=0))),
        ("no code", "no code", make_elf([(first, R | X, b"", 0), (first, R, b"", 0), (first, R | W, b"", 0),
                                          (first + PAGE, R | W, b"", PAGE)])),
        ("too large", "2 MB", make_elf(good_parts(stack=REGION_PAGES - 6))),
        ("entry before the code", "entry", make_elf(good_parts(), entry=first - 4)),
        ("entry after the code", "entry", make_elf(good_parts(), entry=first + PAGE)),
        ("entry not aligned", "entry", make_elf(good_parts(), entry=first + 2)),
        ("service without its pages", "two zeroed", make_elf(good_parts(zero=1))),
    ]
    for name, want, elf in refused:
        try:
            pack(elf, service=want == "two zeroed")
            bad.append(f"{name} was not refused")
        except PackError as error:
            if want not in str(error):
                bad.append(f"{name} was refused for another reason: {error}")
    for name in bad:
        print(f"pack: self-test: {name}")
    print(f"pack: self-test {'FAILED' if bad else f'passed, {len(refused)} bad programs refused'}")
    return 1 if bad else 0


def main():
    args = sys.argv[1:]
    if args == ["--self-test"]:
        return self_test()
    service = args[:1] == ["--service"]
    if service:
        args.pop(0)
    if len(args) != 3 or args[0].startswith("-"):
        sys.exit(__doc__)
    try:
        numbers = write(*args, service)
    except (PackError, OSError, struct.error) as error:
        sys.exit(f"pack: {args[0]}: {error}")
    print(f"pack: {args[2]}: {numbers}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
