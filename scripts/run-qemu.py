#!/usr/bin/env python3
"""Boot TF-A, a BL32, U-Boot and Linux in QEMU, and check what appears on the two consoles.

  run-qemu.py ELF                Verusty, from its ELF file
  run-qemu.py ELF --rebind       the same, and then takes Linux's driver away from us and gives it back, many times
  run-qemu.py ELF --power-cycle  the same with two cores, each off and on, a reboot and a power-off
  run-qemu.py ELF --client       client/client.c, a client of libteec, runs all its cases against the test TA
  run-qemu.py ELF --kexec        some of these cases, then Linux starts another Linux in its place, and there all cases
  run-qemu.py ELF --measure      it measures the way from the TA to the service, with one instruction for each ns
  run-qemu.py ELF --ffa          Linux's driver reaches us by FF-A, through another TF-A. With all of the above, and with --optee
  run-qemu.py --optee            the OP-TEE of the pinned boot images, as a control. Also with --client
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
import gzip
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

REPO = pathlib.Path(__file__).resolve().parent.parent
MACHINE = "virt,acpi=off,secure=on,mte=off,gic-version=3,virtualization="
KERNEL_ADDRESS = 0x42200000
RAMDISK_ADDRESS = 0x45000000
CONSOLES = ("normal", "secure")
# With --ffa these have to come from a folder of their own. With the TF-A for SMC, Linux would find us all the same.
FFA_IMAGES = ["bl1.bin", "bl2.bin", "bl31.bin", "tos_fw_config.dtb"]
FAILURES = [
    ("normal", "Kernel panic"),
    ("normal", '" handler, esr'),  # an exception in U-Boot
    ("normal", "failed to come online"),  # Linux goes on without the core
    ("normal", "Call trace:"),  # any warning of Linux that it thinks serious
    ("normal", "unregister shm"),  # Linux's TEE driver could not take shared memory back
    ("normal", "Unregister SHM"),  # the same by FF-A, in two steps
    ("normal", "mem_reclaim: 0x"),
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
# The same with --ffa, where the first driver is that of FF-A, which finds a partition for the second one.
FFA_PROBE = {"verusty": "ARM FF-A: Firmware version 1.1 found", "optee": "ARM FF-A: Firmware version 1.2 found"}
READY = "optee: initialized driver"
# Linux has found our memory in the device tree, and maps it nowhere. Also once in a boot. Nothing else would show if
# this were missing, since on QEMU that range is no memory for Linux anyway.
RESERVED = "OF: reserved mem: 0x000000000e100000..0x000000000effffff (15360 KiB) nomap non-reusable verusty@e100000"
# Verusty has compared its page tables with what they should be, and measured its stack.
CHECKED = "verusty: checked: "
# Once in each boot on the secure console. The panic of the boot before may stand in front, on the same line.
START = re.compile(rb"Verusty \d|OP-TEE version:")

# Unbinds Linux's driver and binds it again. Each time it registers memory and has to unregister it. If one of these
# registrations stayed, a later one would be refused: for its cookie, which Linux uses again, or because all 256 are
# in use. The driver says "initialized" even then, since it takes any failure to open its first session as "no such TA".
# So each time a client of libteec opens a session, for which memory is registered as well. It has to hear from us
# (origin 3) that there is no such TA. An unbind waits until nobody uses /dev/teepriv0, so tee-supplicant has to go
# first. Of the kernel's messages only warnings and errors are shown meanwhile, so that many "initialized driver" do
# not look like boots.
REBINDS = 260
REBIND = (f"dmesg -n 5; killall -q tee-supplicant; cd /sys/bus/platform/drivers/optee; d=firmware:optee; n=0; for i in $(seq {REBINDS}); do "
          "echo $d > unbind && [ ! -e /dev/tee0 ] && echo $d > bind && "
          "optee_example_hello_world 2>&1 | grep -q 'failed with code 0xffff0008 origin 0x3$' && n=$((n+1)); done; "
          "dmesg -n 7; echo rebound=$n")
REBOUND = f"rebound={REBINDS}\r\n"
REBIND_INPUTS = [("login:", "root"), ("# ", REBIND)]


def by_ffa(inputs):
    """The same lines for --ffa. There the driver sits on another bus, which numbers its devices."""
    platform = "cd /sys/bus/platform/drivers/optee; d=firmware:optee;"
    return [(text, line.replace(platform, "cd /sys/bus/arm_ffa/drivers/optee; d=$(ls -d arm-ffa-*);")) for text, line in inputs]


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
        CHECKED + r"\d+ pages mapped as planned, \d+ of 98304 bytes of the stack used",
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


# --small-manifest: BL32's manifest says that the image has 256 bytes. TF-A then refuses the entry for the other cores, and
# Verusty has to stop and say why, before Linux starts.
IMAGE_SIZE, SMALL_SIZE = 0xf00000, 0x100
TOO_SMALL = "Is binary_size in the manifest too small?"
STARTED = "Starting kernel"


def with_small_size(manifest):
    """The compiled manifest with another binary_size, which has to be there once. All numbers are of 32 bits, high byte first."""
    size = IMAGE_SIZE.to_bytes(4, "big")
    if manifest.count(size) != 1:
        raise OSError("the manifest does not have the size that docs/BOOT.md asks for")
    return manifest.replace(size, SMALL_SIZE.to_bytes(4, "big"))


def power_cycle_report(ffa):
    """By FF-A nobody tells the manager that the machine is about to stop."""
    return [line for line in POWER_CYCLE_REPORT if not (ffa and line.startswith("verusty: system "))]


# The client. The shell echoes the command, so that must not look like an answer. Only warnings of the kernel are
# shown, so that they do not get in between.
CLIENT = "dmesg -n 5; verusty-client {}"
CLIENT_END = "client: end "
# The cases in client/client.c, in their order. Kept here as well, so that one which disappears is noticed.
CLIENT_CASES = """
    open_close unknown_ta values wrong_command many_sessions temporary_memory registered_memory one_buffer_twice
    empty_memory short_buffer large_memory moving_client two_clients more_clients_than_threads killed_client
""".split()
# Those that need the test TA of Verusty. The first one comes before all others.
CLIENT_CASES_FIRST = ["no_more_buffers"]
# By SMC each of so many buffers would need a place in our table.
CLIENT_CASES_FFA = ["many_small_buffers"]
CLIENT_CASES_OURS = """
    describe session_word refused_open echo bad_system_calls crashes crash_beside_others crash_under_load
""".split()
# For --kexec. The first kernel has to end all its clients, as what they leave open stays open. The last line is only there so
# that we wait for the end of the second client. By FF-A Linux's driver waits in its shutdown until nobody uses
# /dev/teepriv0, so tee-supplicant has to go first, as for an unbind.
CLIENT_CASES_KEXEC = ["registered_memory", "two_clients", "killed_client"]
KEXEC = "killall -q tee-supplicant; sleep 1; verusty-client kexec"
KEXEC_DONE = "after=2\r\n"
KEXEC_FILES = "boot/Image", "boot/initrd"
BOOTED = b"Booting Linux on physical CPU"


def kexec_inputs(kind):
    return [
        ("login:", "root"),
        ("# ", CLIENT.format(" ".join([kind, *CLIENT_CASES_KEXEC]))),
        (CLIENT_END, KEXEC),
        ("login:", "root"),
        ("# ", CLIENT.format(kind)),
        (CLIENT_END, "echo after=$((1+1))"),
    ]


MEASURED = ["empty system call", "service, 0 bytes", "service, 64 bytes", "service, 4096 bytes"]
EL2 = "CPU: All CPU(s) started at EL2"


def client_cases(kind):
    ours = kind != "optee"
    return [*CLIENT_CASES_FIRST * ours, *CLIENT_CASES_FFA * (kind == "verusty-ffa"), *CLIENT_CASES, *CLIENT_CASES_OURS * ours, "vector_registers"]


def console_text(value):
    console, sep, text = value.partition(":")
    if not sep or console not in CONSOLES or not text:
        raise argparse.ArgumentTypeError("write normal:TEXT or secure:TEXT")
    return console, text


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("elf", nargs="?", help="ELF file of Verusty")
    parser.add_argument("--optee", action="store_true", help="run the pinned OP-TEE instead")
    parser.add_argument("--ffa", action="store_true",
                        help="TF-A hands on only calls of FF-A, and Verusty or OP-TEE is the manager of partitions. The images of TF-A "
                        "come from the folder ffa of the stack, or ffa-optee, see docs/TESTING.md")
    parser.add_argument("--bl33", metavar="FILE", help="raw image to run in place of U-Boot, loaded at 0x60000000")
    parser.add_argument("--smp", type=int, metavar="N", help="number of cores (default 1)")
    parser.add_argument("--rebind", action="store_true",
                        help=f"unbind Linux's optee driver and bind it again, {REBINDS} times. Each time a "
                        "client of libteec has to be told that there is no such TA")
    parser.add_argument("--power-cycle", action="store_true",
                        help="with two cores: switch each off and on, reboot, and power off. QEMU has to end by "
                        "itself, and Verusty must report exactly these events. The driver is unbound and bound as with "
                        "--rebind: on each core alone, and with both after the reboot. Implies --dirty")
    parser.add_argument("--client", action="store_true",
                        help="build client/client.c, put it into the guest and run all its cases. Needs a cross "
                        "compiler, $VERUSTY_CC or aarch64-linux-gnu-gcc")
    parser.add_argument("--case", action="append", default=[], choices=client_cases("verusty-ffa")[:-1], metavar="NAME",
                        help="with --client: only this case; may be repeated")
    parser.add_argument("--kexec", action="store_true",
                        help="a few cases of the client, then a kexec with the same kernel, and all cases there. Verusty goes on "
                        "meanwhile, and must not notice")
    parser.add_argument("--measure", action="store_true",
                        help="as --client, but only measure system calls and the service, twice, on one core. QEMU counts "
                        "one ns for each instruction, so this is a lower bound and no time of a real machine")
    parser.add_argument("--small-manifest", action="store_true",
                        help="with --ffa: a manifest with too small an image. Verusty has to stop with a message that says so")
    parser.add_argument("--el2", action="store_true", help="a machine with virtualization=true, where Linux runs at EL2")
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
    args.kind = "optee" if args.optee else "verusty-ffa" if args.ffa else "verusty"
    args.probe = FFA_PROBE["optee" if args.optee else "verusty"] if args.ffa else PROBE
    if args.client or args.measure:
        if args.bl33 or args.inputs or args.expect or args.power_cycle or args.rebind or args.client == args.measure:
            parser.error("--client and --measure fix program, input and expected texts, and only one of them is possible")
        if args.measure and (args.optee or args.smp):
            parser.error("--measure is for Verusty on one core")
        args.inputs = [("login:", "root"), ("# ", CLIENT.format(" ".join(["measure" if args.measure else args.kind, *args.case])))]
    if args.kexec:
        if args.optee or args.bl33 or args.inputs or args.expect or args.power_cycle or args.rebind or args.client or args.measure:
            parser.error("--kexec is for Verusty, and fixes program, input and expected texts")
        args.inputs = kexec_inputs(args.kind)
    if args.small_manifest:
        if args.kexec or not args.ffa or args.optee or args.bl33 or args.inputs or args.expect or args.power_cycle or args.rebind:
            parser.error("--small-manifest is for Verusty by FF-A, and fixes input and expected texts")
        args.expect = [("secure", "Verusty"), ("secure", TOO_SMALL)]
        args.fail.append(("normal", STARTED))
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
    if args.ffa:
        args.inputs = by_ffa(args.inputs)
        if not args.optee:
            # Verusty then leaves out /firmware/optee. With it Linux would try the way by SMC first, and log a failure.
            args.fail.append(("normal", PROBE))
    args.smp = args.smp or 1
    # Looked at when all texts have appeared. A caller with own texts may stop before the probe.
    args.boots = 0 if args.bl33 or args.expect is not None else 2 if args.power_cycle or args.kexec else 1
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
        if args.client or args.measure:
            args.expect.append(("normal", CLIENT_END))
        if args.kexec:
            args.expect.append(("normal", KEXEC_DONE))
        if args.el2:
            args.expect.append(("normal", EL2))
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


def cpio_entry(name, mode, data):
    """One file of a cpio archive, in the format that Linux wants (newc)."""
    # Inode, mode, owner, group, links, time, size, device, device of the node, length of the name, checksum.
    numbers = [1, mode, 0, 0, 1, 0, len(data), 0, 0, 0, 0, len(name) + 1, 0]
    head = b"070701" + b"".join(b"%08x" % n for n in numbers) + name.encode() + b"\0"
    return head + b"\0" * (-len(head) % 4) + data + b"\0" * (-len(data) % 4)


def cpio_file(archive, name):
    """The content of a file in such an archive."""
    at = 0
    while archive[at:at + 6] == b"070701":
        size, name_length = (int(archive[at + 6 + 8 * n:at + 14 + 8 * n], 16) for n in (6, 11))
        found = archive[at + 110:at + 110 + name_length - 1].decode()
        data = (at + 110 + name_length + 3) & ~3
        if found == name:
            return archive[data:data + size]
        at = (data + size + 3) & ~3
    raise OSError(f"no {name} in the root file system")


def add_client(run, kexec):
    """Builds the client against the libteec that is in the guest, and appends a second archive to the root file system.
    Linux unpacks both, so the pinned image stays as it is. With `kexec` a third one has the kernel and the first two."""
    old = (run / "rootfs.cpio.gz").read_bytes()
    library = run / "libteec.so.2"
    library.write_bytes(cpio_file(gzip.decompress(old), "usr/lib/libteec.so.2.0.0"))
    compiler = os.environ.get("VERUSTY_CC", "aarch64-linux-gnu-gcc")
    built = subprocess.run([compiler, "-std=gnu17", "-O2", "-Wall", "-Wextra", "-Wno-missing-field-initializers", "-Werror",
                            REPO / "client" / "client.c", library, "-Wl,--allow-shlib-undefined", "-o", run / "client"],
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if built.returncode:
        raise OSError(f"the client does not build:\n{built.stdout}")
    new = cpio_entry("usr/bin/verusty-client", 0o100755, (run / "client").read_bytes()) + cpio_entry("TRAILER!!!", 0, b"")
    # A new file, since the old one is a link to the pinned image.
    (run / "rootfs.cpio.gz").unlink()
    files = old + gzip.compress(new, 1)
    if kexec:
        contents = (run / "Image").read_bytes(), files
        more = [cpio_entry("boot", 0o040755, b""), *(cpio_entry(name, 0o100644, data) for name, data in zip(KEXEC_FILES, contents))]
        files += gzip.compress(b"".join(more) + cpio_entry("TRAILER!!!", 0, b""), 1)
    (run / "rootfs.cpio.gz").write_bytes(files)


def make_run_folder(run, args):
    replaced = {"bl33.bin"} if args.bl33 else set()
    if args.elf:
        replaced |= {"bl32.bin", "bl32_extra1.bin", "bl32_extra2.bin"}
    stack = pathlib.Path(args.stack).resolve(strict=True)
    files = {file.name: file for file in stack.iterdir() if file.is_file()}
    if args.ffa:
        own = stack / ("ffa-optee" if args.optee else "ffa")
        files |= {name: own / name for name in FFA_IMAGES}
        files |= {file.name: file for file in own.iterdir()}
    for name, file in files.items():
        if name not in replaced:
            (run / name).symlink_to(file.resolve(strict=True))
    if args.elf:
        mkimage.write_images(args.elf, run, args.dirty)
        (run / "bl32_extra2.bin").write_bytes(b"")
    if args.small_manifest:
        manifest = run / "tos_fw_config.dtb"
        data = with_small_size(manifest.read_bytes())
        manifest.unlink()  # a link
        manifest.write_bytes(data)
    if args.bl33:
        shutil.copyfile(args.bl33, run / "bl33.bin")
        return
    if args.client or args.measure or args.kexec:
        add_client(run, args.kexec)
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
            "-append", "console=ttyAMA0,38400 keep_bootcon root=/dev/vda2 ",
            "-machine", MACHINE + ("true" if args.el2 else "false"), *(["-icount", "shift=0"] if args.measure else [])]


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


def tf_a_panicked(secure, normal, ffa=False):
    """Whether TF-A reported a panic, other than the one with which each boot may end. By FF-A Verusty does not say that it ends."""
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
        if not ffa and this_boot.startswith(b"Verusty") and b"verusty: system " not in this_boot:
            return True
    return False


def failure(texts, failures, ffa=False):
    """The first failure on the consoles, or None."""
    for console, text in failures:
        if text.encode() in texts[console]:
            return f"failure text on the {console} console: {text!r}"
    if tf_a_panicked(texts["secure"], texts["normal"], ffa):
        return "TF-A panicked, see the secure console"
    return None


def wrong_report(secure, ffa=False):
    """What Verusty reported wrongly during --power-cycle, or None."""
    report = re.findall(r"Verusty \d[^\r\n]*|verusty: [^\r\n]*", secure.decode(errors="replace"))
    wanted = power_cycle_report(ffa)
    for n, want in enumerate(wanted):
        got = report[n] if n < len(report) else "nothing"
        if not re.fullmatch(want, got):
            return f"report {n + 1} of Verusty should match {want!r}, but is {got!r}"
    if len(report) > len(wanted):
        return f"Verusty reported more than expected: {report[len(wanted)]!r}"
    return None


def wrong_boots(normal, boots, verusty, probe=PROBE):
    """What Linux did wrongly in this many boots, or None. In each it probes its driver once. With Verusty it also
    has to find the reserved memory."""
    probed, ready, reserved = (normal.count(text.encode()) for text in (probe, READY, RESERVED))
    if probed != boots or ready != boots:
        return f"in {boots} boots Linux probed its optee driver {probed} times and initialised it {ready} times"
    if verusty and reserved != boots:
        return f"in {boots} boots Linux found our reserved memory {reserved} times"
    return None


def client_lines(normal):
    """What the client said. The marker is in no command that we type."""
    return [line.split("client: ", 1)[1].strip() for line in normal.decode(errors="replace").splitlines() if "client: " in line]


def wrong_client(normal, kind, only=()):
    """What is wrong with the results of the client, or None. Each case has to be there, once and in its order."""
    lines = [line for line in client_lines(normal) if not line.startswith("note ")]
    names = [name for name in client_cases(kind) if not only or name in only or name == "vector_registers"]
    want = [f"begin {kind}", *(rf"case {name} ok \d+\.\d\d s" for name in names), f"end ok={len(names)} failed=0"]
    for n, pattern in enumerate(want):
        got = lines[n] if n < len(lines) else "nothing"
        if not re.fullmatch(pattern, got):
            return f"line {n + 1} of the client should match {pattern!r}, but is {got!r}"
    if len(lines) > len(want):
        return f"the client goes on after its end: {lines[len(want)]!r}"
    return None


def wrong_kexec(normal, secure, kind):
    """What is wrong with the two clients of --kexec, or with Verusty, which must not start again."""
    boots = normal.split(BOOTED)[1:]
    if len(boots) != 2:
        return f"Linux began {len(boots)} times, not twice"
    if len(START.findall(secure)) != 1:
        return "Verusty began again, so this was no kexec"
    for name, boot, only in [("first", boots[0], CLIENT_CASES_KEXEC), ("second", boots[1], ())]:
        problem = wrong_client(boot, kind, only)
        if problem:
            return f"{name} kernel: {problem}"
    return None


def wrong_measurement(normal):
    """The same for --measure. Both rounds have to agree, and more bytes have to take longer."""
    lines = client_lines(normal)
    want = ["begin measure", *(rf"measured {name}: ([1-9]\d*) ns" for name in MEASURED * 2), "end measured"]
    found = [re.fullmatch(pattern, line) for pattern, line in zip(want, lines)]
    if len(lines) != len(want) or not all(found):
        return f"the measurement is not complete: {lines}"
    ns = [int(match[1]) for match in found[1:-1]]
    first, second = ns[:len(MEASURED)], ns[len(MEASURED):]
    if any(abs(a - b) * 50 > a for a, b in zip(first, second)):
        return f"the two measurements differ by more than 2 percent: {first} and {second}"
    if first != sorted(first):
        return f"more work takes less time: {first}"
    return None


def judge_client(guest, args):
    if not (args.client or args.measure or args.kexec):
        return None
    normal = guest.text("normal")
    for line in client_lines(normal):
        print(f"client: {line}")
    if args.kexec:
        return wrong_kexec(normal, guest.text("secure"), args.kind)
    return wrong_measurement(normal) if args.measure else wrong_client(normal, args.kind, args.case)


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
        # With --small-manifest a panic is what we want, and the expected text is in its message.
        known = [f for f in FAILURES if not (args.small_manifest and f[1] == "verusty: panic")]
        problem = failure(texts, known + args.fail, args.ffa)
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
            return wrong_report(guest.text("secure"), args.ffa) if args.power_cycle else None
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
    problem = wrong_boots(guest.text("normal"), args.boots, not args.optee, args.probe) if args.boots else None
    if args.boots and not problem:
        print(f"run-qemu: in each of {args.boots} boots: {READY!r}")
    return problem


def self_test_client():
    """Good and broken results of the client. Returns what was judged wrongly."""
    bad = []
    for kind in ("verusty", "verusty-ffa", "optee"):
        cases = [f"client: case {name} ok 0.12 s" for name in client_cases(kind)]
        good = ["# dmesg -n 5; verusty-client x", f"client: begin {kind}", *cases, f"client: end ok={len(cases)} failed=0", "# "]
        noted = good[:3] + ["client: note 3 units"] + good[3:]
        for name, lines in [("good", good), ("noted", noted)]:
            if wrong_client("\r\n".join(lines).encode(), kind):
                bad.append(f"client of {kind}, {name}")
        broken = [good[:n] + good[n + 1:] for n in range(1, len(good) - 1)]
        broken += [good[:n] + [good[n]] + good[n:] for n in range(1, len(good) - 1)]
        broken += [good[:n] + [good[n].replace(" ok ", " failed ")] + good[n + 1:] for n in range(2, len(good) - 2)]
        broken += [good[:n] + [good[n + 1], good[n]] + good[n + 2:] for n in range(2, len(good) - 3)]
        broken += [[line.replace("failed=0", "failed=1") for line in good], [line.replace("ok=", "ok=1") for line in good],
                   [line.replace("begin ", "begin x") for line in good], good + good, []]
        bad += [f"client of {kind}, broken result {n}" for n, lines in enumerate(broken)
                if not wrong_client("\r\n".join(lines).encode(), kind)]
    few = b"client: begin optee\nclient: case values ok 0.12 s\nclient: case vector_registers ok 0.12 s\nclient: end ok=2 failed=0\n"
    if wrong_client(few, "optee", ["values"]) or not wrong_client(few, "optee") or not wrong_client(few, "optee", ["echo"]):
        bad.append("only one case")
    if not wrong_client("\r\n".join(good).encode(), "verusty"):
        bad.append("the cases for OP-TEE pass for Verusty")
    if set(client_cases("verusty-ffa")) - set(client_cases("verusty")) != {"many_small_buffers"}:
        bad.append("the case that only FF-A can pass")

    def ran(names):
        return "\r\n".join(["client: begin verusty", *(f"client: case {name} ok 0.12 s" for name in names), f"client: end ok={len(names)} failed=0"]).encode()

    one, all_cases = ran([*CLIENT_CASES_KEXEC, "vector_registers"]), ran(client_cases("verusty"))
    start = b"Verusty 0.1.0, debug build\r\n"
    for normal, secure, good in [
            (BOOTED + one + BOOTED + all_cases, start, True), (BOOTED + one + all_cases, start, False), (BOOTED + one, start, False),
            (BOOTED + one + BOOTED, start, False), (BOOTED + BOOTED + all_cases, start, False), (BOOTED + all_cases + BOOTED + one, start, False),
            (BOOTED + one + BOOTED + all_cases, start * 2, False), (BOOTED + one + BOOTED + all_cases + BOOTED, start, False)]:
        if (wrong_kexec(normal, secure, "verusty") is None) != good:
            bad.append(f"kexec {len(normal)} bytes, {len(secure)}")

    def measured(first, second):
        lines = [f"measured {name}: {ns} ns" for name, ns in zip(MEASURED * 2, first + second)]
        return "\r\n".join(f"client: {line}" for line in ["begin measure", *lines, "end measured"]).encode()

    numbers = [120, 900, 950, 9000]
    for first, second, good in [
            (numbers, numbers, True), (numbers, [121, 910, 940, 9100], True), (numbers, [130, 900, 950, 9000], False),
            (numbers, numbers[:3], False), (numbers, [0, 900, 950, 9000], False), ([950, 900, 960, 9000],) * 2 + (False,)]:
        if (wrong_measurement(measured(first, second)) is None) != good:
            bad.append(f"measurement {first}, {second}")
    if not wrong_measurement(measured(numbers, numbers).replace(b"end measured", b"end failed")):
        bad.append("a failed measurement")

    content = [("a", b"x" * n) for n in range(5)] + [("usr/b", b"data")]
    archive = b"".join(cpio_entry(f"{name}{n}", 0o100644, data) for n, (name, data) in enumerate(content))
    if any(cpio_file(archive, f"{name}{n}") != data for n, (name, data) in enumerate(content)):
        bad.append("a cpio archive")
    return bad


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
    # By FF-A Verusty says nothing before the end, so only the goodbyes on the other console count.
    for name, secure, normal, want in [
            ("no panic", verusty, b"", False), ("after the power-off", verusty + panic, bye, False),
            ("reset and power-off", verusty + panic + verusty + panic, again + bye, False),
            ("no goodbye", verusty + panic, b"", True), ("twice in one boot", verusty + panic + panic, bye, True),
            ("before any boot", panic, bye, True), ("in the second boot", verusty + verusty + panic, again, True)]:
        if tf_a_panicked(secure, normal, True) != want:
            bad.append(f"by FF-A, {name}")
    if not tf_a_panicked(verusty + panic, bye):
        bad.append("a panic by SMC that Verusty did not announce")
    for console, text in FAILURES:
        texts = {name: b"" for name in CONSOLES}
        texts[console] = b"x " + text.encode() + b" x"
        if not failure(texts, FAILURES):
            bad.append(text)

    version = "Verusty 0.1.0, debug build"
    checked = CHECKED + "501 pages mapped as planned, 9000 of 98304 bytes of the stack used"
    good = {}
    for ffa in (False, True):
        lines = [{BOOT[0]: version, BOOT[1]: checked}.get(line, line) for line in power_cycle_report(ffa)]
        good[ffa] = "\r\n".join(lines).encode()
        if wrong_report(good[ffa], ffa):
            bad.append("the good report was refused")
        broken = [lines[:n] + lines[n + 1:] for n in range(len(lines))]
        broken += [lines[:n] + ["verusty: x"] + lines[n:] for n in range(len(lines) + 1)]
        bad += [f"broken report {n}" for n, report in enumerate(broken) if not wrong_report("\r\n".join(report).encode(), ffa)]
    if not wrong_report(good[True], False) or not wrong_report(good[False], True):
        bad.append("the report of one way passes for the other")
    probe, ready, found = PROBE.encode(), READY.encode(), RESERVED.encode()
    for normal, boots, good in [
            (probe + ready, 1, True), (probe + b"optee: api uid mismatch", 1, False), (probe, 1, False), (b"", 1, False),
            (ready, 1, False), ((probe + ready) * 2, 2, True), (probe + ready, 2, False),
            (probe + ready + probe, 2, False), ((probe + ready) * 3, 2, False)]:
        if (wrong_boots(normal, boots, False) is None) != good or (wrong_boots(found * boots + normal, boots, True) is None) != good:
            bad.append(f"driver {normal}, {boots} boots")
        if not wrong_boots(normal, boots, True) or not wrong_boots(found * (boots + 1) + normal, boots, True):
            bad.append(f"reserved memory {normal}, {boots} boots")
    for kind, probe in FFA_PROBE.items():
        ours = kind == "verusty"
        normal = (RESERVED if ours else "").encode() + probe.encode() + READY.encode()
        if wrong_boots(normal, 1, ours, probe) or not wrong_boots(normal, 1, ours) or not wrong_boots(normal, 2, ours, probe):
            bad.append(f"driver of {kind} by FF-A")
        # The other way of the driver was taken, or the other manager answered.
        for other in [PROBE, *(text for text in FFA_PROBE.values() if text != probe)]:
            if not wrong_boots(normal.replace(probe.encode(), other.encode()), 1, ours, probe):
                bad.append(f"{other!r} passes for {kind} by FF-A")
    for inputs in (REBIND_INPUTS, POWER_CYCLE_INPUTS):
        lines = [line for _, line in by_ffa(inputs)]
        if any("platform" in line or "firmware:" in line for line in lines) or not any("arm_ffa" in line for line in lines):
            bad.append("the bus of the driver by FF-A")
    manifest = b"\xd0\x0d\xfe\xed" + IMAGE_SIZE.to_bytes(4, "big") + b"x"
    if with_small_size(manifest) != b"\xd0\x0d\xfe\xed\0\0\x01\0x":
        bad.append("the small manifest")
    for wrong in (b"", manifest * 2):
        try:
            with_small_size(wrong)
            bad.append("a manifest with another size")
        except OSError:
            pass
    bad += self_test_client()
    # The shell echoes what we type, and that must not look like an answer.
    if any(client_lines(CLIENT.format(kind).encode()) for kind in ("verusty", "verusty-ffa", "optee", "measure")):
        bad.append("the command of the client looks like its answer")
    if any(client_lines(line.encode()) or KEXEC_DONE.strip() in line for _, line in kexec_inputs("verusty")):
        bad.append("what --kexec types looks like an answer")
    typed = [line for _, line in POWER_CYCLE_INPUTS + REBIND_INPUTS + by_ffa(POWER_CYCLE_INPUTS)]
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
            problem = watch(guest, args) or judge_boots(guest, args) or judge_client(guest, args)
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
