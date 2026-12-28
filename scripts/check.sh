#!/usr/bin/env bash
# All checks: proofs, format, lints, and the image in QEMU. One line for each step; fails if any step fails.
# Independent steps run at the same time, but never more than two QEMU guests.
# Needs the pinned Verus (scripts/install-verus.sh) and the boot images in $VERUSTY_STACK.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
. scripts/env.sh
target=aarch64-unknown-none-softfloat
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-4}"
CARGO_TARGET_DIR=$(realpath -m "${CARGO_TARGET_DIR:-target}")
export CARGO_TARGET_DIR
export CARGO_TERM_COLOR=never
start=$SECONDS
# Each guest needs a folder with 70 MB of images. /tmp can be memory.
export TMPDIR="$CARGO_TARGET_DIR/tmp"
mkdir -p "$TMPDIR" || exit 1
work=$(mktemp -d -t verusty-check-XXXXXX) || exit 1

# Each job gets a process group of its own, so that all of it can be stopped.
set -m
jobs_started=()
stop_jobs() {
    trap - INT TERM HUP
    for pid in "${jobs_started[@]}"; do kill -TERM -- "-$pid" 2>/dev/null; done
    wait
    rm -rf "$work"
    echo "STOPPED"
    exit 130
}
trap stop_jobs INT TERM HUP

# $1: name; the rest: the command. The output is shown only if it fails.
step() {
    local name=$1 log since=$SECONDS
    log="$work/${name//[^a-z0-9]/-}.log"
    shift
    if "$@" >"$log" 2>&1 </dev/null; then
        printf 'ok    %4d s  %s\n' $((SECONDS - since)) "$name"
    else
        # One call, so that jobs which end together do not mix their lines.
        printf 'FAIL  %4d s  %s: %s\n%s\n' $((SECONDS - since)) "$name" "$*" "$(tail -n 40 "$log" | sed 's/^/    | /')"
        return 1
    fi
}

# A folder of its own for the build, so that this long step and the others do not wait for each other.
proofs() {
    CARGO_TARGET_DIR="$CARGO_TARGET_DIR/proofs" step "proofs" scripts/verify.sh
}

lints() {
    local bad=0
    step "format" cargo fmt --all --check -- --color never || bad=1
    step "clippy, image" cargo clippy --locked -p verusty --target $target -- -D warnings || bad=1
    step "clippy, image, release" cargo clippy --locked -p verusty --target $target --release -- -D warnings || bad=1
    step "clippy, programs for S-EL0" cargo clippy --locked -p verusty-user --target $target -- -D warnings || bad=1
    step "clippy, nwtest for OP-TEE" cargo clippy --locked -p nwtest --target $target -- -D warnings || bad=1
    step "clippy, nwtest for stage 1" cargo clippy --locked -p nwtest --target $target --features expect-stage1 -- -D warnings || bad=1
    step "clippy, nwtest for stage 2" cargo clippy --locked -p nwtest --target $target --features expect-stage2 -- -D warnings || bad=1
    step "self-test of test-nw.py" scripts/test-nw.py --self-test || bad=1
    step "self-test of pack.py" scripts/pack.py --self-test || bad=1
    step "self-test of run-qemu.py" scripts/run-qemu.py --self-test || bad=1
    return $bad
}

# One guest at a time, and there are two of these jobs.
guests() {
    local profile=$1 flag=$2 bad=0
    local elf="$CARGO_TARGET_DIR/$target/$profile/verusty" images="$work/$profile"
    mkdir "$images" || return 1
    # Without a new image the rest would test an old one.
    # shellcheck disable=SC2086
    step "build, $profile" cargo build --locked -p verusty --target $target $flag || return 1
    step "image files, $profile" scripts/mkimage.py "$elf" "$images" || return 1
    step "normal-world tests, $profile" \
        scripts/test-nw.py --expect stage2 --bl32-dir "$images" --profile "$profile" || bad=1
    # On one core. Then with two, which it switches off and on, and with a reboot in between.
    step "Linux with one core, $profile" scripts/run-qemu.py "$elf" --rebind || bad=1
    step "Linux boot and power cycle, $profile" scripts/run-qemu.py "$elf" --power-cycle || bad=1
    # A program in Linux uses the test TA. On one core calls can only take turns, on two they meet.
    step "client on two cores, $profile" scripts/run-qemu.py "$elf" --client --smp 2 || bad=1
    if [ "$profile" = release ]; then
        step "client on one core, $profile" scripts/run-qemu.py "$elf" --client || bad=1
        # Linux at EL2, as on machines where it can use KVM.
        step "client with Linux at EL2, $profile" scripts/run-qemu.py "$elf" --client --el2 --smp 2 || bad=1
        step "times of calls, $profile" scripts/run-qemu.py "$elf" --measure || bad=1
    fi
    return $bad
}

proofs & jobs_started+=($!)
lints & jobs_started+=($!)
guests debug "" & jobs_started+=($!)
guests release --release & jobs_started+=($!)

failed=0
for pid in "${jobs_started[@]}"; do wait "$pid" || failed=1; done
rm -rf "$work"
if [ $failed = 0 ]; then
    echo "ALL CHECKS PASSED in $((SECONDS - start)) s"
else
    echo "CHECKS FAILED after $((SECONDS - start)) s"
fi
exit $failed
