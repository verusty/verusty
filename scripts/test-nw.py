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
# By FF-A these come from a folder of their own in the stack. TF-A is built for it, and BL32 has a manifest.
FFA_IMAGES = ["bl1.bin", "bl2.bin", "bl31.bin", "tos_fw_config.dtb"]
QEMU = (
    "qemu-system-aarch64 -nographic -cpu max,sme=off,pauth-impdef=on -d unimp "
    "-semihosting-config enable=on,target=native -m 1057 -bios bl1.bin "
    "-machine virt,acpi=off,secure=on,mte=off,gic-version=3,virtualization=false "
    "-serial mon:stdio -serial file:secure.log"
).split()

# The races need a second core.
CORES = 2

# The tests in crates/nwtest/src/tests.rs, in their order. Kept here as well, so that a test which
# disappears from the program is noticed. The random calls alone are 4096.
CALL_TESTS = """
    psci_version smccc_version api_uid api_revision api_call_count os_uuid os_revision
    exchange_capabilities exchange_capabilities_refuses_unknown thread_count
    shm_cache_and_notifications unknown_fast unknown_yielding unknown_reserved_bits
    unknown_trusted_app_range forged_secure_returns resume_never_suspended
    hostile_message_pointer hostile_message_contents hostile_registers random_calls
    alive_after_random_calls
""".split()
# Those that need good messages and registered memory.
MESSAGE_TESTS = """
    open_session_device_pta open_session_unknown_ta open_session_malformed commands_without_session
    unknown_commands message_too_long message_address register_use_unregister register_many_pages
    register_malformed register_bad_list_address register_bad_pages register_circular_list
    register_same_cookie unregister_malformed registered_message_place register_until_full
    more_calls_than_threads random_messages race_message race_page_list race_two_callers
""".split()
# Those with a TA. OP-TEE brings its own.
SESSION_TESTS = """
    session_open_use_close guessed_sessions memory_for_a_ta interrupted_call
    interrupted_call_on_the_second_core core_off_during_a_call forged_tickets answers_to_requests
    waiter_without_wake_up close_during_a_call all_threads_suspended race_for_a_ticket race_two_clients
    calls_beside_a_ta
""".split()
# Those where only Verusty is exact enough, or where OP-TEE does something else.
VERUSTY_SESSION_TESTS = """
    ta_without_room_for_a_request bad_parameters_for_a_ta used_tickets memory_in_use
    message_changes_during_a_call more_sessions_than_room crash_with_others_waiting random_commands
    race_parameters text_of_a_ta system_instructions system_instructions_on_the_second_core
""".split()
# By FF-A. Some of the tests above come again, as they are about messages and not about the way.
FFA_TESTS = """
    ffa_version psci_version smccc_version ffa_ids ffa_buffers ffa_partitions ffa_partition_list
    ffa_unknown_functions ffa_messages ffa_message_place open_session_unknown_ta open_session_malformed
    commands_without_session unknown_commands ffa_share_use_reclaim ffa_bad_registers
    ffa_bad_descriptors ffa_bad_ranges ffa_fragments ffa_handles ffa_reclaim_during_a_call
    ffa_two_handles_for_one_page ffa_full_table ffa_share_race
""".split()
VERUSTY_FFA_TESTS = """
    ffa_features ffa_version_is_a_new_start ffa_every_bit_of_a_descriptor ffa_every_length
    ffa_random_calls
""".split()
TESTS = {
    "optee": CALL_TESTS + MESSAGE_TESTS + SESSION_TESTS + ["register_report"],
    "stage1": CALL_TESTS + MESSAGE_TESTS + ["register_report"],
    "stage2": CALL_TESTS + MESSAGE_TESTS + SESSION_TESTS + VERUSTY_SESSION_TESTS + ["register_report"],
    "optee-ffa": FFA_TESTS + SESSION_TESTS,
    # A message by FF-A always has room for a request.
    "stage2-ffa": FFA_TESTS + VERUSTY_FFA_TESTS + SESSION_TESTS + VERUSTY_SESSION_TESTS[1:] + ["ffa_large_calls_wait"],
}
EXPECT = [name for name in TESTS if not name.endswith("-ffa")]
MIN_SMCS = 4096

# What Verusty has to print on the secure console, in this order. Then TF-A stops the machine. Other lines may
# come in between, unless they sound like a failure. A report after an exception goes on in lines that begin
# with a space.
REPORT = [
    r"Verusty \d+\.\d+\.\d+, (debug|release) build",
    r"verusty: checked: \d+ pages mapped as planned, \d+ of 98304 bytes of the stack used",
    r"verusty: core 0x0 ready\b.*",
    r"verusty: system off",
]
BAD_WORDS = re.compile(r"panic|exception|unexpected|interrupt|error|fail|^\s", re.IGNORECASE)
# What programs at S-EL0 print, and what the kernel says when one of them crashes. The tests make a TA crash, and the
# text of a program can be anything. The kernel must not crash itself.
PROGRAM_LINE = re.compile(r"(TA|service): .*")
CRASH_LINE = re.compile(r"verusty: crash at S-EL0: ESR 0x[0-9a-f]+ PC 0x[0-9a-f]+ FAR 0x[0-9a-f]+")
# What the test TA prints to look like the kernel, as the kernel has to print it: 256 bytes, and all in one line.
FALSE_PANIC = "TA: " + r"\r\nverusty: panic\r\n" + r"\x9b" * (256 - 18)
SVE_LINE = "This chip has SVE. If nothing follows, build TF-A with ENABLE_SVE_FOR_SWD=1"
# TF-A panics on purpose while it waits for the power to go, so this may be cut off anywhere.
LAST_WORDS = "PANIC at PC : 0x"

BEGIN = re.compile(r"begin expect=([\w-]+) tests=(\d+) seed=(0x[0-9a-f]+)")
LIST = re.compile(r"list (\w+)")
TEST = re.compile(r"test (\w+) (passed|failed|ignored)")
END = re.compile(r"end passed=(\d+) failed=(\d+) ignored=(\d+) smcs=(\d+)")


def judge(text, expect, tests, min_smcs=MIN_SMCS):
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


def judge_secure(text, expect):
    """Returns the reasons to refuse what Verusty said on the secure console."""
    programs = expect != "stage1"
    # By FF-A nobody tells us that the machine goes off.
    ffa = expect.endswith("-ffa")
    lines = text.splitlines()
    if not lines or not re.fullmatch(REPORT[0], lines[0]):
        return [f"secure console, line 1: {lines[:1]} instead of {REPORT[0]!r}"]
    missing = REPORT[1:]
    crashes = false_panics = 0

    def judge_programs():
        if programs and not crashes:
            return ["secure console: no crash of a TA, though the tests cause some"]
        if programs and false_panics != 1:
            return [f"secure console: {false_panics} times the text that looks like a panic, not once"]
        return []

    for n, line in enumerate(lines[1:], 2):
        # Programs can only run once a core is ready.
        if programs and len(missing) == 1 and PROGRAM_LINE.fullmatch(line):
            false_panics += line == FALSE_PANIC
            continue
        if programs and len(missing) == 1 and CRASH_LINE.fullmatch(line):
            crashes += 1
            continue
        if programs and n == 2 and line == SVE_LINE:
            continue
        if ffa and len(missing) == 1 and line.startswith("PANIC"):
            return judge_programs() or judge_last_words(lines[n - 1:])
        if BAD_WORDS.search(line):
            return [f"secure console, line {n}: {line!r}"]
        if re.fullmatch(REPORT[0], line):
            return [f"secure console, line {n}: started twice"]
        if re.fullmatch(missing[0], line):
            missing.pop(0)
        if not missing:
            if ffa:
                return [f"secure console, line {n}: {line!r}, though nobody can have said so"]
            return judge_programs() or judge_last_words(lines[n:])
    if ffa and len(missing) == 1:
        return judge_programs()
    return [f"secure console: no line {missing[0]!r}"]


def judge_last_words(lines):
    rest = "\n".join(lines)
    if not LAST_WORDS.startswith(rest[:len(LAST_WORDS)]) or "erusty" in rest:
        return [f"secure console, after the power-off: {rest[:200]!r}"]
    return []


def build(expect, profile):
    cmd = ["cargo", "build", "--locked", "-p", "nwtest", "--target", TARGET]
    if profile == "release":
        cmd.append("--release")
    kind, _, ffa = expect.partition("-")
    features = [f"expect-{kind}"] * (kind != "optee") + ["ffa"] * bool(ffa)
    if features:
        cmd += ["--features", ",".join(features)]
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
    expect = args.expect + "-ffa" * args.ffa
    # With --ffa the original OP-TEE is another build as well, one that is the manager.
    own = stack / ("ffa-optee" if args.expect == "optee" else "ffa") if args.ffa else stack
    default = own if args.expect == "optee" else stack
    bl32_dir = Path(args.bl32_dir).resolve() if args.bl32_dir else default
    sources = {n: stack / n for n in FROM_STACK} | {n: bl32_dir / n for n in FROM_BL32_DIR}
    if args.ffa:
        sources |= {n: own / n for n in FFA_IMAGES}
        if args.expect == "optee":
            sources["bl32_extra2.bin"] = own / "bl32_extra2.bin"
    for path in sources.values():
        if not path.is_file():
            sys.exit(f"missing: {path}")

    elf = build(expect, args.profile)
    work = Path(tempfile.mkdtemp(prefix="nwtest-"))
    try:
        for name, path in sources.items():
            (work / name).symlink_to(path.resolve())
        subprocess.run([objcopy(), "-O", "binary", elf, work / "bl33.bin"], check=True)
        start = time.monotonic()
        text, code = run_limited([*QEMU, "-smp", str(CORES)], work, args.timeout)
        seconds = time.monotonic() - start

        errors, summary = judge(text, expect, TESTS[expect])
        secure = work / "secure.log"
        secure_text = secure.read_text(errors="replace") if secure.is_file() else ""
        if args.expect != "optee":
            errors += judge_secure(secure_text, expect)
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
        print(f"{verdict}: expect={expect} profile={args.profile} {summary}, {seconds:.1f} s")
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
        ("other expectation", replaced("expect=optee", "expect=stage1"), "built to expect"),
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

    checked = "verusty: checked: 501 pages mapped as planned, 9000 of 98304 bytes of the stack used"
    start = ["Verusty 0.1.0, debug build", checked, "verusty: core 0x0 ready, handing over to TF-A"]
    off = "verusty: system off"
    more = "verusty: core 0x1 on, number 1"
    good_secure = [
        [*start, off], [*start, off, "PANIC a"], [*start, off, "PANIC at PC : 0x0e0a1234", "more"],
        [start[0], "verusty: normal memory: 1 range", *start[1:], more, off],
        [*start[:2], "verusty: core 0x0 ready", more, off, "PANIC at PC : 0x0e0a1234", "x"],
    ]
    broken_secure = [
        [], start, [start[0], off], [*start[:2], off], [start[0], start[2], off], [*start, "verusty: unexpected interrupt 8", off],
        [*start, "verusty: panic on core 0x0: x"], [*start, "PANIC at PC : 0x0e0a1234", off],
        [*start, off, "verusty: exception: x"], [*start, off, "PANIC at PC : 0x0", "verusty: panic"],
        [*start, off, *start, off], ["x", *start, off],
        [*start, more], [*start, off, more], [*start[:2], off, start[2]],
        [*start, "verusty: exception: x", off], [*start, "  ESR 0x1", off],
        [*start, "verusty: panic on core 0x1: x", off], [more, *start, off],
        [*start, more, *start, off], [*start, more, off, "verusty: core 0x1 off"],
    ]
    crash = "verusty: crash at S-EL0: ESR 0x9200000f PC 0x40002abc FAR 0xe100000"
    programs = ["TA: created", crash, "service: error, panic", FALSE_PANIC]
    with_programs = [
        [*start, *programs, off], [start[0], SVE_LINE, *start[1:], *programs, off, "PANIC at PC : 0x0e0a1234"],
    ]
    broken_programs = [
        [*start, off], [*start, "TA: created", off], [*programs, *start, off], [start[0], *programs, *start[1:], off],
        [*start, *programs[:3], off], [*start, *programs[:3], "TA: ", "verusty: panic", off], [*start, *programs, FALSE_PANIC, off],
        [*start, *programs], [*start, crash + " x", off], [*start, crash.replace("S-EL0", "S-EL1"), off],
        [*start, *programs, "TA panic", off], [*start, *programs, "verusty: unexpected interrupt 8", off],
        [*start, *programs, " TA: created", off], [*start, *programs, off, "TA: created"],
        [*start, *programs, *start, off],
    ]
    # By FF-A the kernel does not hear of the power-off, and TF-A's last words may be cut off or missing.
    with_programs_ffa = [
        [*start, *programs], [*start, more, *programs, "PANIC a"], [*start, *programs, "PANIC at PC : 0x0e0a1234", "x"],
    ]
    broken_ffa = [
        start, [], start[:2], programs, [*start, *programs, off], [*start, *programs, off, "PANIC at PC : 0x0"],
        [*start[:2], *programs], [*start, *programs[:3]], [*start, *programs, FALSE_PANIC], [*start, "PANIC at PC : 0x0"],
        [*start, *programs, "PANIC in EL3"], [*start, *programs, "PANIC at PC : 0x0", "verusty: panic"],
        [*start, *programs, "verusty: panic on core 0x0: x"], [*start, *programs, "verusty: exception: x"],
        [*start, *programs, "verusty: unexpected interrupt 8"], [*start, *programs, *start],
    ]
    for expect, transcripts, good in [
        ("stage1", good_secure, True), ("stage1", broken_secure, False), ("stage1", with_programs, False),
        ("stage2", with_programs, True), ("stage2", broken_programs + broken_secure, False),
        ("stage2-ffa", with_programs_ffa, True), ("stage2-ffa", broken_ffa, False), ("stage2", with_programs_ffa, False),
    ]:
        for transcript in transcripts:
            if (not judge_secure("\r\n".join(transcript), expect)) != good:
                bad.append(f"secure console of {expect} judged wrongly: {transcript}")

    # The real lists, whole and with one result missing.
    for expect, tests in TESTS.items():
        body = [f"nwtest: begin expect={expect} tests={len(tests)} seed=0x1"]
        body += [f"nwtest: list {name}" for name in tests]
        body += [f"nwtest: test {name} passed" for name in tests]
        body += [f"nwtest: end passed={len(tests)} failed=0 ignored=0 smcs={MIN_SMCS}"]
        for other in TESTS:
            errors = judge("\n".join(body), other, TESTS[other])[0]
            if (not errors) != (other == expect):
                bad.append(f"list of {expect} judged as {other}: {errors}")
        for name in tests:
            errors = judge("\n".join(l for l in body if not l.endswith(f"test {name} passed")),
                           expect, tests)[0]
            if not any(f"did not finish: {name}" in e for e in errors):
                bad.append(f"{expect} without {name}: {errors}")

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
    print(f"{'FAILED' if bad else 'OK'}: self-test, {len(broken) + len(broken_secure) + len(broken_programs) + len(broken_ffa)} broken transcripts")
    return 1 if bad else 0


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    p.add_argument("--expect", choices=EXPECT, default="optee",
                   help="kind of BL32 (default: optee)")
    p.add_argument("--ffa", action="store_true",
                   help="by FF-A, with BL32 as the manager: TF-A from ffa or ffa-optee in $VERUSTY_STACK")
    p.add_argument("--bl32-dir", metavar="DIR",
                   help="folder with bl32.bin and bl32_extra1.bin (default: $VERUSTY_STACK)")
    p.add_argument("--profile", choices=["debug", "release"], default="debug",
                   help="build of the test program (default: debug)")
    p.add_argument("--timeout", type=float, default=120, help="seconds for QEMU (default: 120)")
    p.add_argument("--keep", action="store_true", help="keep the folder with images and logs")
    p.add_argument("--self-test", action="store_true",
                   help="check that broken transcripts are refused; needs no QEMU")
    args = p.parse_args()
    if args.ffa and args.expect == "stage1":
        p.error("FF-A came after stage 1")
    # So that SIGTERM and SIGHUP run the clean-up as well.
    for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT):
        signal.signal(s, lambda n, _: sys.exit(128 + n))
    try:
        sys.exit(self_test() if args.self_test else test(args))
    except subprocess.CalledProcessError as e:
        sys.exit(f"ERROR: {e}")


if __name__ == "__main__":
    main()
