#!/usr/bin/env python3
"""Boot TF-A, a BL32, U-Boot and Linux in QEMU, and check what appears on the two consoles.

  run-qemu.py ELF                Verusty, from its ELF file
  run-qemu.py ELF --rebind       the same, and then takes Linux's driver away from us and gives it back, many times
  run-qemu.py ELF --power-cycle  the same with two cores, each off and on, a reboot and a power-off
  run-qemu.py --optee            the OP-TEE of the pinned boot images, as a control
  run-qemu.py ELF --bl33 FILE    another program in place of U-Boot and Linux
  run-qemu.py --self-test        checks how this script judges the consoles; needs no QEMU

Exits 0 only if every expected text has appeared within the time limit and no failure text has.
Exits 1 otherwise, and 2 if it could not start. QEMU is killed in every case.

The pinned images are only read: QEMU runs in a temporary folder that links to them. Semihosting is
on, because TF-A loads its images through it. So the guest can open files of the host as you:
run only guests that you trust.
"""

import argparse
import ctypes
import os
import pathlib
import re
import selectors
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
import zlib

sys.dont_write_bytecode = True  # no __pycache__ in the source tree
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import mkimage  # noqa: E402

MACHINE = "virt,acpi=off,secure=on,mte=off,gic-version=3,virtualization=false"
KERNEL_ADDRESS = 0x42200000
RAMDISK_ADDRESS = 0x45000000
CONSOLES = ("normal", "secure")
FAILURES = [
    ("normal", "Kernel panic"),
    ("normal", '" handler, esr'),  # an exception in U-Boot
    ("normal", "failed to come online"),  # Linux goes on without the core
    ("normal", "Call trace:"),  # any warning of Linux that it thinks serious
    ("normal", "unregister shm"),  # Linux's TEE driver could not take shared memory back
    ("secure", "verusty: panic"),
    ("secure", "verusty: exception"),
    ("secure", "verusty: unexpected"),
    ("secure", "verusty: called for an interrupt"),
    ("secure", "Unhandled Exception"),  # TF-A reports its crashes on the secure console
]
# TF-A says one of these on the normal console. Then it panics on purpose, to wait for the machine to stop.
GOODBYES = (b"QEMU System Power off: with GPIO", b"QEMU System Reset: with GPIO")
# What Linux's driver says once it has found /firmware/optee, and when it has accepted us. Each once in a boot.
PROBE = "optee: probing for conduit method"
READY = "optee: initialized driver"
# Linux has found our memory in the device tree, and maps it nowhere. Also once in a boot. Nothing else would show if
# this were missing, since on QEMU that range is no memory for Linux anyway.
RESERVED = "OF: reserved mem: 0x000000000e100000..0x000000000effffff (15360 KiB) nomap non-reusable verusty@e100000"
# Verusty has compared its page tables with what they should be, and measured its stack.
CHECKED = "verusty: checked: "
# Once in each boot on the secure console. The panic of the boot before may stand in front, on the same line.
START = re.compile(rb"Verusty \d|OP-TEE version:")

# Unbinds Linux's driver and binds it again. Each time it registers memory and has to unregister it. If one of these
# registrations stayed, a later one would be refused: for its cookie, which Linux uses again, or because all 64 are in
# use. The driver says "initialized" even then, since it takes any failure to open its first session as "no such TA".
# So each time a client of libteec opens a session, for which memory is registered as well. It has to hear from us
# (origin 3) that there is no such TA. An unbind waits until nobody uses /dev/teepriv0, so tee-supplicant has to go
# first. Of the kernel's messages only warnings and errors are shown meanwhile, so that many "initialized driver" do
# not look like boots.
REBINDS = 70
REBIND = (f"dmesg -n 5; killall -q tee-supplicant; cd /sys/bus/platform/drivers/optee; n=0; for i in $(seq {REBINDS}); do "
          "echo firmware:optee > unbind && [ ! -e /dev/tee0 ] && echo firmware:optee > bind && "
          "optee_example_hello_world 2>&1 | grep -q 'failed with code 0xffff0008 origin 0x3$' && n=$((n+1)); done; "
          "dmesg -n 7; echo rebound=$n")
REBOUND = f"rebound={REBINDS}\r\n"
REBIND_INPUTS = [("login:", "root"), ("# ", REBIND)]

# What to do on the normal console for --power-cycle: (text to wait for, line to type). The shell echoes each
# line, so what we wait for must not stand in it.
CORES = "echo cores=$(cat /sys/devices/system/cpu/online)"
SWITCH = "echo {} > /sys/devices/system/cpu/cpu{}/online; " + CORES
POWER_CYCLE_INPUTS = [
    ("login:", "root"),
    ("# ", SWITCH.format(0, 1)),
    ("cores=0\r\n", REBIND),
    (REBOUND, SWITCH.format(1, 1)),
    ("cores=0-1\r\n", SWITCH.format(0, 0)),
    ("cores=1\r\n", REBIND),
    (REBOUND, SWITCH.format(1, 0)),
    ("cores=0-1\r\n", "reboot"),
    ("login:", "root"),
    ("# ", CORES),
    ("cores=0-1\r\n", REBIND),
    (REBOUND, "poweroff"),
]
# All that Verusty may say meanwhile, in this order.
BOOT = [r"Verusty \d+\.\d+\.\d+, (debug|release) build",
        CHECKED + r"\d+ pages mapped as planned, \d+ of 32768 bytes of the stack used",
        "verusty: core 0x0 ready, handing over to TF-A",
        "verusty: core 0x1 on, number 1"]
POWER_CYCLE_REPORT = [
    *BOOT,
    "verusty: core 0x1 off",
    "verusty: core 0x1 on, number 1",
    "verusty: core 0x0 off",
    "verusty: core 0x0 on, number 0",
    "verusty: system reset",
    *BOOT,
    "verusty: system off",
]


def console_text(value):
    console, sep, text = value.partition(":")
    if not sep or console not in CONSOLES or not text:
        raise argparse.ArgumentTypeError("write normal:TEXT or secure:TEXT")
    return console, text


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("elf", nargs="?", help="ELF file of Verusty")
    parser.add_argument("--optee", action="store_true", help="run the pinned OP-TEE instead")
    parser.add_argument("--bl33", metavar="FILE", help="raw image to run in place of U-Boot, loaded at 0x60000000")
    parser.add_argument("--smp", type=int, metavar="N", help="number of cores (default 1)")
    parser.add_argument("--rebind", action="store_true",
                        help=f"unbind Linux's optee driver and bind it again, {REBINDS} times. Each time a "
                        "client of libteec has to be told that there is no such TA")
    parser.add_argument("--power-cycle", action="store_true",
                        help="with two cores: switch each off and on, reboot, and power off. QEMU has to end by "
                        "itself, and Verusty must report exactly these events. The driver is unbound and bound as with "
                        "--rebind: on each core alone, and with both after the reboot. Implies --dirty")
    parser.add_argument("--dirty", action="store_true",
                        help="fill the memory that Verusty has to clear with 0xff, see mkimage.py")
    parser.add_argument("--timeout", type=float, default=180, metavar="S", help="time limit in seconds (default 180)")
    parser.add_argument("--expect", type=console_text, action="append", metavar="CONSOLE:TEXT",
                        help="text that must appear on the console `normal` or `secure`; may be repeated. "
                        "Default: that Linux has brought up all cores and initialised its optee driver, normal:login:, and for "
                        "Verusty its version and its check of itself, on the secure console")
    parser.add_argument("--fail", type=console_text, action="append", default=[], metavar="CONSOLE:TEXT",
                        help="text that must not appear, besides the known reports of crashes; may be repeated")
    parser.add_argument("--type", nargs=2, action="append", default=[], metavar=("TEXT", "LINE"), dest="inputs",
                        help="once TEXT appears on the normal console, type LINE; may be repeated, in order")
    parser.add_argument("--settle", type=float, default=1, metavar="S",
                        help="watch for failures this long after the last expected text (default 1)")
    parser.add_argument("--stack", default=os.environ.get("VERUSTY_STACK"), metavar="FOLDER",
                        help="pinned boot images (default $VERUSTY_STACK)")
    parser.add_argument("--logs", metavar="FOLDER", help="keep both consoles and QEMU's messages there")
    parser.add_argument("--show", action="store_true", help="copy the normal console to the terminal")
    args = parser.parse_args()
    if args.power_cycle or args.rebind:
        # Not for the control: with it, Linux can wait for more than 30 s in its own shutdown code, and when it
        # unbinds the driver.
        if args.optee or args.bl33 or args.inputs or args.expect:
            parser.error("--power-cycle and --rebind are for Verusty only, and fix program, input and expected texts")
        args.inputs = REBIND_INPUTS
    if args.power_cycle:
        if args.smp or args.rebind:
            parser.error("--power-cycle always has two cores, and does what --rebind does")
        args.smp = 2
        args.dirty = True
        args.inputs = POWER_CYCLE_INPUTS
    args.smp = args.smp or 1
    # Looked at when all texts have appeared. A caller with own texts may stop before the probe.
    args.boots = 0 if args.bl33 or args.expect is not None else 2 if args.power_cycle else 1
    if bool(args.elf) == args.optee:
        parser.error("give either an ELF file or --optee")
    if not args.stack:
        parser.error("source scripts/env.sh, or give --stack")
    if args.expect is None:
        args.expect = [] if args.optee else [("secure", "Verusty"), ("secure", CHECKED)]
        if not args.bl33:
            cores = f"{args.smp} CPU{'s' if args.smp > 1 else ''}"
            args.expect += [("normal", f"Brought up 1 node, {cores}"), ("normal", READY), ("normal", "login:")]
        if args.rebind:
            args.expect.append(("normal", REBOUND))
    return args


def write_uimage(source, target, name, kind, compression, address):
    """Wrap a file for U-Boot, whose boot command loads `uImage` and `rootfs.cpio.uboot` (legacy format)."""
    data = source.read_bytes()
    linux, arm64 = 5, 22

    def header(checksum):
        return struct.pack(">7I4B32s", 0x27051956, checksum, 0, len(data), address, address, zlib.crc32(data),
                           linux, arm64, kind, compression, name)

    with open(target, "wb") as file:
        file.write(header(zlib.crc32(header(0))))
        file.write(data)


def make_run_folder(run, args):
    replaced = {"bl33.bin"} if args.bl33 else set()
    if args.elf:
        replaced |= {"bl32.bin", "bl32_extra1.bin", "bl32_extra2.bin"}
    for file in pathlib.Path(args.stack).resolve(strict=True).iterdir():
        if file.name not in replaced:
            (run / file.name).symlink_to(file)
    if args.elf:
        mkimage.write_images(args.elf, run, args.dirty)
        (run / "bl32_extra2.bin").write_bytes(b"")
    if args.bl33:
        shutil.copyfile(args.bl33, run / "bl33.bin")
        return
    # Made here, since the pinned images hold only the plain files. The addresses are those of OP-TEE's build.
    kernel, ramdisk = 2, 3
    for source, target, name, kind, compression, address in [
            ("Image", "uImage", b"Linux kernel", kernel, 0, KERNEL_ADDRESS),
            ("rootfs.cpio.gz", "rootfs.cpio.uboot", b"Root file system", ramdisk, 1, RAMDISK_ADDRESS)]:
        if not (run / target).exists():
            write_uimage(run / source, run / target, name, kind, compression, address)


def die_with_parent():
    """In the child: ask Linux to kill it when this script dies, even by SIGKILL."""
    PR_SET_PDEATHSIG = 1
    ctypes.CDLL(None).prctl(PR_SET_PDEATHSIG, signal.SIGKILL)


def qemu_command(args):
    return ["qemu-system-aarch64", "-nographic", "-smp", str(args.smp), "-cpu", "max,sme=off,pauth-impdef=on",
            "-d", "unimp", "-semihosting-config", "enable=on,target=native", "-m", "1057", "-bios", "bl1.bin",
            "-initrd", "rootfs.cpio.gz", "-kernel", "Image",
            "-append", "console=ttyAMA0,38400 keep_bootcon root=/dev/vda2 ", "-machine", MACHINE]


class Guest:
    def __init__(self, run, args):
        command = qemu_command(args)
        command += ["-serial", "mon:stdio", "-serial", "file:secure.log"]
        self.secure_log = run / "secure.log"
        self.normal = bytearray()
        with open(run / "qemu.log", "wb") as messages:
            self.process = subprocess.Popen(command, cwd=run, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                            stderr=messages, bufsize=0, preexec_fn=die_with_parent)
        self.selector = selectors.DefaultSelector()
        self.selector.register(self.process.stdout, selectors.EVENT_READ)

    def read(self, wait):
        """New output of the normal console. None once QEMU has closed it."""
        if not self.selector.select(wait):
            return b""
        data = os.read(self.process.stdout.fileno(), 65536)
        self.normal += data
        return data or None

    def text(self, console):
        if console == "normal":
            return bytes(self.normal)
        return self.secure_log.read_bytes() if self.secure_log.exists() else b""

    def type_line(self, line):
        try:
            self.process.stdin.write(line.encode() + b"\n")
        except BrokenPipeError:
            pass  # QEMU has ended, which `watch` notices and reports

    def kill(self):
        self.process.kill()
        self.process.wait()
        self.selector.close()


def tf_a_panicked(secure, normal):
    """Whether TF-A reported a panic, other than the one with which each boot may end."""
    goodbyes = sum(normal.count(text) for text in GOODBYES)
    ended = 0
    for panic in re.finditer(b"PANIC", secure):
        starts = list(START.finditer(secure, 0, panic.start()))
        # Only once in each boot, and only after the goodbye of that boot.
        if len(starts) <= ended or len(starts) > goodbyes:
            return True
        ended = len(starts)
        # Verusty is told before TF-A says goodbye, so here the order can be checked on one console.
        this_boot = secure[starts[-1].start():panic.start()]
        if this_boot.startswith(b"Verusty") and b"verusty: system " not in this_boot:
            return True
    return False


def failure(texts, failures):
    """The first failure on the consoles, or None."""
    for console, text in failures:
        if text.encode() in texts[console]:
            return f"failure text on the {console} console: {text!r}"
    if tf_a_panicked(texts["secure"], texts["normal"]):
        return "TF-A panicked, see the secure console"
    return None


def wrong_report(secure):
    """What Verusty reported wrongly during --power-cycle, or None."""
    report = re.findall(r"Verusty \d[^\r\n]*|verusty: [^\r\n]*", secure.decode(errors="replace"))
    for n, want in enumerate(POWER_CYCLE_REPORT):
        got = report[n] if n < len(report) else "nothing"
        if not re.fullmatch(want, got):
            return f"report {n + 1} of Verusty should match {want!r}, but is {got!r}"
    if len(report) > len(POWER_CYCLE_REPORT):
        return f"Verusty reported more than expected: {report[len(POWER_CYCLE_REPORT)]!r}"
    return None


def wrong_boots(normal, boots, verusty):
    """What Linux did wrongly in this many boots, or None. In each it probes its driver once. With Verusty it also
    has to find the reserved memory."""
    probed, ready, reserved = (normal.count(text.encode()) for text in (PROBE, READY, RESERVED))
    if probed != boots or ready != boots:
        return f"in {boots} boots Linux probed its optee driver {probed} times and initialised it {ready} times"
    if verusty and reserved != boots:
        return f"in {boots} boots Linux found our reserved memory {reserved} times"
    return None


def watch(guest, args):
    """None if all went well, else what went wrong."""
    start = time.monotonic()
    missing = list(args.expect)
    inputs = list(args.inputs)
    typed_at = 0  # input waits for text that comes after the last input
    settled = None
    while True:
        data = guest.read(0.1)
        if data and args.show:
            sys.stdout.buffer.write(data)
            sys.stdout.flush()
        now = time.monotonic()
        # Read the secure console first. Then the goodbye that explains a panic there is already in the pipe of
        # the normal one, and a single read empties that pipe.
        secure = guest.text("secure")
        if data is not None:
            more = guest.read(0)
            if more and args.show:
                sys.stdout.buffer.write(more)
        texts = {"secure": secure, "normal": guest.text("normal")}
        problem = failure(texts, FAILURES + args.fail)
        if problem:
            return problem
        for console, text in list(missing):
            if text.encode() in texts[console]:
                print(f"run-qemu: {now - start:6.1f} s  {console}: {text!r}", flush=True)
                missing.remove((console, text))
        if inputs:
            at = texts["normal"].find(inputs[0][0].encode(), typed_at)
            if at >= 0 and data is not None:
                typed_at = len(texts["normal"])
                guest.type_line(inputs.pop(0)[1])
        waiting = [f"{console}:{text}" for console, text in missing] + [f"input after {text!r}" for text, _ in inputs]
        if data is None:
            status = guest.process.wait()
            if waiting or status:
                return f"QEMU ended with status {status}, still waiting for {waiting}"
            return wrong_report(guest.text("secure")) if args.power_cycle else None
        if args.power_cycle:
            waiting.append("QEMU to end")
        if not waiting:
            settled = settled or now
            if now - settled >= args.settle:
                return None
        if now - start > args.timeout:
            return f"time limit of {args.timeout:g} s, still waiting for {waiting}"


def judge_boots(guest, args):
    """At the end of `watch`, if all else went well."""
    problem = wrong_boots(guest.text("normal"), args.boots, not args.optee) if args.boots else None
    if args.boots and not problem:
        print(f"run-qemu: in each of {args.boots} boots: {READY!r}")
    return problem


def self_test():
    """Feeds consoles to the functions that judge them."""
    verusty, optee = b"Verusty 0.1.0, debug build\r\n", b"I/TC: OP-TEE version: 4\r\n"
    off, reset = b"verusty: system off\r\n", b"verusty: system reset\r\n"
    panic = b"PANIC at PC : 0x0"
    bye, again = (b"ERROR:   " + text + b".\r\n" for text in GOODBYES)
    cases = [
        ("no panic", verusty, b"", False),
        ("panic after the power-off", verusty + off + panic, bye, False),
        ("the same with OP-TEE", optee + panic, bye, False),
        ("reset and power-off", verusty + reset + panic + verusty + off + panic, again + bye, False),
        ("no goodbye", verusty + off + panic, b"", True),
        ("before the power-off", verusty + panic + off, bye, True),
        ("before the power-off, and after it", verusty + panic + off + panic, bye, True),
        ("twice in one boot", optee + panic + panic, bye, True),
        ("before any boot", panic, bye, True),
        ("in the second boot", verusty + reset + verusty + panic, again, True),
        ("in the second boot of OP-TEE", optee + panic + optee + panic, again, True),
    ]
    bad = [name for name, secure, normal, want in cases if tf_a_panicked(secure, normal) != want]
    for console, text in FAILURES:
        texts = {name: b"" for name in CONSOLES}
        texts[console] = b"x " + text.encode() + b" x"
        if not failure(texts, FAILURES):
            bad.append(text)

    version = "Verusty 0.1.0, debug build"
    checked = CHECKED + "501 pages mapped as planned, 9000 of 32768 bytes of the stack used"
    lines = [{BOOT[0]: version, BOOT[1]: checked}.get(line, line) for line in POWER_CYCLE_REPORT]
    if wrong_report("\r\n".join(lines).encode()):
        bad.append("the good report was refused")
    broken = [lines[:n] + lines[n + 1:] for n in range(len(lines))]
    broken += [lines[:n] + ["verusty: x"] + lines[n:] for n in range(len(lines) + 1)]
    bad += [f"broken report {n}" for n, report in enumerate(broken) if not wrong_report("\r\n".join(report).encode())]
    probe, ready, found = PROBE.encode(), READY.encode(), RESERVED.encode()
    for normal, boots, good in [
            (probe + ready, 1, True), (probe + b"optee: api uid mismatch", 1, False), (probe, 1, False), (b"", 1, False),
            (ready, 1, False), ((probe + ready) * 2, 2, True), (probe + ready, 2, False),
            (probe + ready + probe, 2, False), ((probe + ready) * 3, 2, False)]:
        if (wrong_boots(normal, boots, False) is None) != good or (wrong_boots(found * boots + normal, boots, True) is None) != good:
            bad.append(f"driver {normal}, {boots} boots")
        if not wrong_boots(normal, boots, True) or not wrong_boots(found * (boots + 1) + normal, boots, True):
            bad.append(f"reserved memory {normal}, {boots} boots")
    # The shell echoes what we type, and that must not look like an answer.
    typed = [line for _, line in POWER_CYCLE_INPUTS + REBIND_INPUTS]
    bad += [f"{line!r} is its own answer" for line in typed for text, _ in POWER_CYCLE_INPUTS[2:]
            if text.strip() in line and text != "login:"]
    for name in bad:
        print(f"run-qemu: self-test: wrong verdict: {name}")
    print(f"run-qemu: self-test {'FAILED' if bad else 'passed'}")
    return 1 if bad else 0


def show_end(name, text):
    print(f"--- end of {name} ---")
    print("\n".join(text.decode(errors="replace").splitlines()[-25:]))


def main():
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    args = parse_args()
    # Turn these into an exception, so that the clean-up below runs.
    for number in (signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT):
        signal.signal(number, lambda number, _: sys.exit(128 + number))
    with tempfile.TemporaryDirectory(prefix="verusty-run-") as folder:
        run = pathlib.Path(folder)
        try:
            make_run_folder(run, args)
            guest = Guest(run, args)
        except (mkimage.ImageError, OSError, struct.error, subprocess.SubprocessError) as error:
            print(f"run-qemu: {error}", file=sys.stderr)
            return 2
        try:
            problem = watch(guest, args) or judge_boots(guest, args)
        finally:
            guest.kill()
            if args.logs:
                logs = pathlib.Path(args.logs)
                logs.mkdir(parents=True, exist_ok=True)
                (logs / "normal.log").write_bytes(guest.text("normal"))
                (logs / "secure.log").write_bytes(guest.text("secure"))
                shutil.copyfile(run / "qemu.log", logs / "qemu.log")
        if problem:
            for console in CONSOLES:
                show_end(f"the {console} console", guest.text(console))
            show_end("QEMU's messages", (run / "qemu.log").read_bytes())
            print(f"run-qemu: FAILED: {problem}")
            return 1
        print("run-qemu: passed")
        return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(130)
