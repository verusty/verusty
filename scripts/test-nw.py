#!/usr/bin/env python3
"""Builds the normal-world test program, runs it in QEMU against a BL32, and judges the output.

Exit code 0 only if every listed test ran and passed and QEMU powered off by itself.
See docs/TESTING.md.
"""

import argparse
import ctypes
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
TARGET = "aarch64-unknown-none-softfloat"
FROM_STACK = ["bl1.bin", "bl2.bin", "bl31.bin", "bl32_extra2.bin"]
FROM_BL32_DIR = ["bl32.bin", "bl32_extra1.bin"]
QEMU = (
    "qemu-system-aarch64 -nographic -smp 1 -cpu max,sme=off,pauth-impdef=on -d unimp "
    "-semihosting-config enable=on,target=native -m 1057 -bios bl1.bin "
    "-machine virt,acpi=off,secure=on,mte=off,gic-version=3,virtualization=false "
    "-serial mon:stdio -serial file:secure.log"
).split()

# The tests in crates/nwtest/src/tests.rs, in their order. Kept here as well, so that a test which
# disappears from the program is noticed. The random calls alone are 4096.
TESTS = """
    psci_version smccc_version api_uid api_revision api_call_count os_uuid os_revision
    exchange_capabilities exchange_capabilities_refuses_unknown thread_count
    shm_cache_and_notifications unknown_fast unknown_yielding unknown_reserved_bits
    unknown_trusted_app_range forged_secure_returns resume_never_suspended
    hostile_message_pointer hostile_message_contents hostile_registers random_calls
    alive_after_random_calls register_report
""".split()
MIN_SMCS = 4096

# All that Verusty may print on the secure console in a run at stage 0. Then TF-A stops the machine.
STAGE0_REPORT = [
    r"Verusty \d+\.\d+\.\d+, (debug|release) build",
    r"verusty: core 0x0 ready, handing over to TF-A",
    r"verusty: system off",
]
# TF-A panics on purpose while it waits for the power to go, so this may be cut off anywhere.
LAST_WORDS = "PANIC at PC : 0x"

BEGIN = re.compile(r"begin expect=(\w+) tests=(\d+) seed=(0x[0-9a-f]+)")
LIST = re.compile(r"list (\w+)")
TEST = re.compile(r"test (\w+) (passed|failed|ignored)")
END = re.compile(r"end passed=(\d+) failed=(\d+) ignored=(\d+) smcs=(\d+)")


def judge(text, expect, tests=TESTS, min_smcs=MIN_SMCS):
    """Returns the reasons to refuse this transcript, and a summary. No reason means success."""
    errors = []
    begin = end = None
    listed, results = [], {}
    for line in text.splitlines():
        if "nwtest:" not in line:
            continue
        # Anything in front of the marker is a line that something else has begun.
        body = line.split("nwtest:", 1)[1].strip()
        if end:
            errors.append(f"output after the end line: {body}")
        elif body.startswith(("note ", "regs ")):
            pass
        elif body.startswith("panic"):
            errors.append(body)
        elif m := BEGIN.fullmatch(body):
            if begin:
                errors.append("began twice, so the machine was reset")
            begin = m
        elif not begin:
            errors.append(f"line before the begin line: {body}")
        elif m := LIST.fullmatch(body):
            if m[1] in listed:
                errors.append(f"listed twice: {m[1]}")
            listed.append(m[1])
        elif m := TEST.fullmatch(body):
            if m[1] in results:
                errors.append(f"ran twice: {m[1]}")
            elif m[1] not in listed:
                errors.append(f"ran but not listed: {m[1]}")
            results[m[1]] = m[2]
            if m[2] == "failed":
                errors.append(f"failed: {m[1]}")
        elif m := END.fullmatch(body):
            end = m
        else:
            errors.append(f"line not understood: {body}")

    if not begin:
        errors.append("no begin line: the program did not start")
    else:
        if begin[1] != expect:
            errors.append(f"built to expect {begin[1]}, not {expect}")
        if int(begin[2]) != len(listed) or not listed:
            errors.append(f"{begin[2]} tests announced, {len(listed)} listed")
        elif listed != tests:
            differ = sorted(set(listed) ^ set(tests)) or "only in their order"
            errors.append(f"the listed tests are not those that this script knows: {differ}")
    missing = [name for name in listed if name not in results]
    if missing:
        errors.append(f"did not finish: {missing[0]}; tests without a result: {len(missing)}")
    counts = [list(results.values()).count(w) for w in ("passed", "failed", "ignored")]
    if not end:
        errors.append("no end line: the program or the machine stopped early")
    elif [int(end[n]) for n in (1, 2, 3)] != counts:
        errors.append(f"end line says {end[0]}, but the results are {counts}")
    elif int(end[4]) < min_smcs:
        errors.append(f"only {end[4]} SMCs, expected {min_smcs} or more")
    if not counts[0]:
        errors.append("no test passed")
    summary = f"{counts[0]} of {len(listed)} passed, {counts[1]} failed, {counts[2]} ignored"
    ignored = [name for name, result in results.items() if result == "ignored"]
    if ignored:
        summary += f" ({' '.join(ignored)})"
    return errors, summary


def judge_secure(text):
    """Returns the reasons to refuse what Verusty at stage 0 said on the secure console."""
    lines = text.splitlines()
    for n, want in enumerate(STAGE0_REPORT):
        got = lines[n] if n < len(lines) else "nothing"
        if not re.fullmatch(want, got):
            return [f"secure console, line {n + 1}: {got!r} instead of {want!r}"]
    rest = "\n".join(lines[len(STAGE0_REPORT):])
    if not LAST_WORDS.startswith(rest[:len(LAST_WORDS)]) or "erusty" in rest:
        return [f"secure console, after the power-off: {rest[:200]!r}"]
    return []


def build(expect, profile):
    cmd = ["cargo", "build", "-j8", "-p", "nwtest", "--target", TARGET]
    if profile == "release":
        cmd.append("--release")
    if expect == "stage0":
        cmd += ["--features", "expect-stage0"]
    subprocess.run(cmd, cwd=REPO, check=True)
    target_dir = Path(os.environ.get("CARGO_TARGET_DIR", "target"))
    return REPO / target_dir / TARGET / profile / "nwtest"


def objcopy():
    """The one from the pinned Rust toolchain."""
    sysroot = subprocess.run(["rustc", "--print", "sysroot"], cwd=REPO, check=True,
                             stdout=subprocess.PIPE, text=True).stdout.strip()
    found = sorted(Path(sysroot).glob("lib/rustlib/*/bin/llvm-objcopy"))
    if not found:
        sys.exit("llvm-objcopy not found; rust-toolchain.toml asks for llvm-tools")
    return str(found[0])


def die_with_parent():
    """Lets the kernel kill QEMU even if this script is killed and cannot do it."""
    PR_SET_PDEATHSIG = 1
    ctypes.CDLL(None).prctl(PR_SET_PDEATHSIG, signal.SIGKILL)


def run_limited(cmd, cwd, timeout):
    """Runs cmd. Returns its output, and its exit code or None if it had to be killed."""
    with open(cwd / "normal.log", "wb") as log:
        proc = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=log,
                                stderr=subprocess.STDOUT, preexec_fn=die_with_parent)
        try:
            code = proc.wait(timeout)
        except subprocess.TimeoutExpired:
            code = None
        finally:
            if proc.poll() is None:
                proc.kill()
            proc.wait()
    return (cwd / "normal.log").read_text(errors="replace"), code


def test(args):
    stack = os.environ.get("VERUSTY_STACK")
    if not stack:
        sys.exit("VERUSTY_STACK is not set: source scripts/env.sh first")
    stack = Path(stack).resolve()
    bl32_dir = Path(args.bl32_dir).resolve() if args.bl32_dir else stack
    sources = [stack / n for n in FROM_STACK] + [bl32_dir / n for n in FROM_BL32_DIR]
    for path in sources:
        if not path.is_file():
            sys.exit(f"missing: {path}")

    elf = build(args.expect, args.profile)
    work = Path(tempfile.mkdtemp(prefix="nwtest-"))
    try:
        for path in sources:
            (work / path.name).symlink_to(path)
        subprocess.run([objcopy(), "-O", "binary", elf, work / "bl33.bin"], check=True)
        start = time.monotonic()
        text, code = run_limited(QEMU, work, args.timeout)
        seconds = time.monotonic() - start

        errors, summary = judge(text, args.expect)
        secure = work / "secure.log"
        secure_text = secure.read_text(errors="replace") if secure.is_file() else ""
        if args.expect == "stage0":
            errors += judge_secure(secure_text)
        if code is None:
            errors.append(f"QEMU did not power off within {args.timeout} s and was killed")
        elif code != 0:
            errors.append(f"QEMU ended with exit code {code}")
        print(text)
        if errors:
            print("last lines of the secure serial port:")
            print("\n".join(secure_text.splitlines()[-20:]))
        for error in errors:
            print(f"ERROR: {error}")
        verdict = "FAILED" if errors else "OK"
        print(f"{verdict}: expect={args.expect} profile={args.profile} {summary}, {seconds:.1f} s")
        return 1 if errors else 0
    finally:
        if args.keep:
            print(f"kept: {work}")
        else:
            shutil.rmtree(work, ignore_errors=True)


GOOD = """NOTICE:  BL31: something
nwtest: begin expect=optee tests=3 seed=0x1
nwtest: list one
nwtest: list two
nwtest: list three
nwtest: test one passed
nwtest: note some detail
nwtest: test two passed
nwtest: regs x changed: none
nwtest: test three passed
nwtest: end passed=3 failed=0 ignored=0 smcs=9
ERROR:   QEMU System Power off: with GPIO.
"""


def self_test():
    """Feeds broken transcripts to the judges, which must refuse each for the right reason."""
    lines = GOOD.splitlines(keepends=True)

    def without(part):
        assert part in GOOD
        return "".join(line for line in lines if part not in line)

    def replaced(old, new):
        assert old in GOOD
        return GOOD.replace(old, new)

    two_missing = without("test two").replace("passed=3", "passed=2")
    broken = [
        ("empty", "", "no begin line"),
        ("no end line", without("nwtest: end"), "no end line"),
        ("cut off in the end line", GOOD[:GOOD.index(" smcs=9")], "not understood"),
        ("failed test", replaced("two passed", "two failed").replace(
            "passed=3 failed=0", "passed=2 failed=1"), "failed: two"),
        ("failed test, wrong total", replaced("two passed", "two failed"), "failed: two"),
        ("missing test", two_missing, "did not finish: two"),
        ("missing test, wrong total", without("test two"), "end line says"),
        ("missing in list and results", without(" two"), "3 tests announced, 2 listed"),
        ("empty list", "nwtest: begin expect=optee tests=0 seed=0x1\n"
                       "nwtest: end passed=0 failed=0 ignored=0 smcs=0\n", "0 listed"),
        ("panic", replaced("nwtest: test two passed", "nwtest: panic at x"), "panic at x"),
        ("panic after the end", GOOD + "nwtest: panic SYSTEM_OFF returned\n", "after the end"),
        ("reset", "".join(lines[:4]) + GOOD, "began twice"),
        ("test ran twice", replaced("test two passed", "test one passed"), "ran twice"),
        ("unlisted test", replaced("test two passed", "test four passed"), "not listed"),
        ("garbled result", replaced("two passed", "two pa@sed"), "not understood"),
        ("other expectation", replaced("expect=optee", "expect=stage0"), "built to expect"),
        ("all ignored", GOOD.replace(" passed", " ignored").replace(
            "passed=3 failed=0 ignored=0", "passed=0 failed=0 ignored=3"), "no test passed"),
        ("no SMC", replaced("smcs=9", "smcs=0"), "only 0 SMCs"),
        ("too few SMCs", replaced("smcs=9", "smcs=8"), "only 8 SMCs"),
        ("test removed from the program", without(" two").replace("tests=3", "tests=2").replace(
            "passed=3", "passed=2"), "not those that this script knows: ['two']"),
        ("test renamed in the program", GOOD.replace(" two", " four"), "['four', 'two']"),
        ("other order", GOOD.replace("list one", "list x").replace("list two", "list one").replace(
            "list x", "list two"), "only in their order"),
    ]
    # Cut off after every line up to the end line.
    end = next(n for n, line in enumerate(lines) if "nwtest: end" in line)
    broken += [(f"cut off after line {n}", "".join(lines[:n]), "no end line")
               for n in range(end + 1)]

    bad = []
    names = ["one", "two", "three"]
    if judge(GOOD, "optee", names, 9)[0]:
        bad.append("the good transcript was refused")
    one_ignored = replaced("two passed", "two ignored").replace(
        "passed=3 failed=0 ignored=0", "passed=2 failed=0 ignored=1")
    errors, summary = judge(one_ignored, "optee", names, 9)
    if errors or not summary.endswith("1 ignored (two)"):
        bad.append(f"one ignored test: {errors}, {summary}")
    for name, text, reason in broken:
        errors = judge(text, "optee", names, 9)[0]
        if not any(reason in e for e in errors):
            bad.append(f"{name}: expected '{reason}', got {errors}")

    start = ["Verusty 0.1.0, debug build", "verusty: core 0x0 ready, handing over to TF-A"]
    off = "verusty: system off"
    good_secure = [[*start, off], [*start, off, "PANIC a"], [*start, off, "PANIC at PC : 0x0e0a1234", "more"]]
    broken_secure = [
        [], start, [start[0], off], [*start, "verusty: unexpected interrupt 8", off],
        [*start, "verusty: panic on core 0x0: x"], [*start, "PANIC at PC : 0x0e0a1234", off],
        [*start, off, "verusty: exception: x"], [*start, off, "PANIC at PC : 0x0", "verusty: panic"],
        [*start, off, *start, off], ["x", *start, off],
    ]
    for lines_wanted, good in [(good_secure, True), (broken_secure, False)]:
        for transcript in lines_wanted:
            if (not judge_secure("\r\n".join(transcript))) != good:
                bad.append(f"secure console judged wrongly: {transcript}")

    # A program that never ends has to be stopped, and be gone afterwards.
    with tempfile.TemporaryDirectory(prefix="nwtest-") as d:
        script = "echo $$ > pid; echo started; exec sleep 1000"
        text, code = run_limited(["sh", "-c", script], Path(d), 0.5)
        pid = int((Path(d) / "pid").read_text())
        if code is not None or "started" not in text:
            bad.append("the time limit did not work")
        if Path(f"/proc/{pid}").exists():
            bad.append("the program is still there after the time limit")

    for line in bad:
        print(f"ERROR: self-test: {line}")
    print(f"{'FAILED' if bad else 'OK'}: self-test, {len(broken) + len(broken_secure)} broken transcripts")
    return 1 if bad else 0


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    p.add_argument("--expect", choices=["optee", "stage0"], default="optee",
                   help="kind of BL32 (default: optee)")
    p.add_argument("--bl32-dir", metavar="DIR",
                   help="folder with bl32.bin and bl32_extra1.bin (default: $VERUSTY_STACK)")
    p.add_argument("--profile", choices=["debug", "release"], default="debug",
                   help="build of the test program (default: debug)")
    p.add_argument("--timeout", type=float, default=60, help="seconds for QEMU (default: 60)")
    p.add_argument("--keep", action="store_true", help="keep the folder with images and logs")
    p.add_argument("--self-test", action="store_true",
                   help="check that broken transcripts are refused; needs no QEMU")
    args = p.parse_args()
    # So that SIGTERM and SIGHUP run the clean-up as well.
    for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT):
        signal.signal(s, lambda n, _: sys.exit(128 + n))
    try:
        sys.exit(self_test() if args.self_test else test(args))
    except subprocess.CalledProcessError as e:
        sys.exit(f"ERROR: {e}")


if __name__ == "__main__":
    main()
