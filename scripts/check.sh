#!/usr/bin/env bash
# All checks: proofs, format, lints, and the image in QEMU. One line for each step; fails if any step fails.
# Independent steps run at the same time, but never more than two QEMU guests.
# Needs the pinned Verus (scripts/install-verus.sh), dtc, and the boot images in $VERUSTY_STACK, with the folder ffa that
# docs/TESTING.md describes.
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
    log="$work/${name//[^A-Za-z0-9]/-}.log"
    shift
    if "$@" >"$log" 2>&1 </dev/null; then
        printf 'ok    %4d s  %s\n' $((SECONDS - since)) "$name"
    else
        # One call, so that jobs which end together do not mix their lines.
        printf 'FAIL  %4d s  %s: %s\n%s\n' $((SECONDS - since)) "$name" "$*" "$(tail -n 40 "$log" | sed 's/^/    | /')"
        return 1
    fi
}

# A folder of its own for the build, so that this long step and the others do not wait for each other. One proof at a
# time, since the guests need memory as well, and take as long.
proofs() {
    VERIFY_JOBS=1 CARGO_TARGET_DIR="$CARGO_TARGET_DIR/proofs" step "proofs" scripts/verify.sh
}

# The guests by FF-A get the manifest from the folder of TF-A. It has to be made of ours.
manifest() {
    dtc -I dts -O dtb -o "$work/manifest.dtb" crates/image/manifest.dts && cmp "$work/manifest.dtb" "$VERUSTY_STACK/ffa/tos_fw_config.dtb"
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
    step "clippy, nwtest for OP-TEE by FF-A" cargo clippy --locked -p nwtest --target $target --features ffa -- -D warnings || bad=1
    step "clippy, nwtest for stage 2 by FF-A" cargo clippy --locked -p nwtest --target $target --features expect-stage2,ffa -- -D warnings || bad=1
    step "manifest for TF-A" manifest || bad=1
    step "self-test of test-nw.py" scripts/test-nw.py --self-test || bad=1
    step "self-test of pack.py" scripts/pack.py --self-test || bad=1
    step "self-test of run-qemu.py" scripts/run-qemu.py --self-test || bad=1
    return $bad
}

# Both images first, since each of the two jobs with guests needs both.
images() {
    local profile flag
    for profile in debug release; do
        flag=""; [ $profile = debug ] || flag=--release
        mkdir "$work/$profile" || return 1
        # Without a new image the rest would test an old one.
        # shellcheck disable=SC2086
        step "build, $profile" cargo build --locked -p verusty --target $target $flag || return 1
        step "image files, $profile" scripts/mkimage.py "$CARGO_TARGET_DIR/$target/$profile/verusty" "$work/$profile" || return 1
    done
}

# One guest at a time, and there are two of these jobs: by SMC, and by FF-A with another TF-A. $1: the name; $2: the option.
guests() {
    local way=$1 flag=$2 bad=0 profile elf
    for profile in debug release; do
        elf="$CARGO_TARGET_DIR/$target/$profile/verusty"
        # The test program differs, and both jobs may build it at the same time. So each has a folder for it.
        # shellcheck disable=SC2086
        CARGO_TARGET_DIR="$CARGO_TARGET_DIR/nwtest-$way" step "normal-world tests by $way, $profile" \
            scripts/test-nw.py $flag --expect stage2 --bl32-dir "$work/$profile" --profile "$profile" || bad=1
        # On one core. Then with two, which it switches off and on, and with a reboot in between.
        # shellcheck disable=SC2086
        step "Linux with one core by $way, $profile" scripts/run-qemu.py "$elf" $flag --rebind || bad=1
        # shellcheck disable=SC2086
        step "Linux boot and power cycle by $way, $profile" scripts/run-qemu.py "$elf" $flag --power-cycle || bad=1
        # A program in Linux uses the test TA. On one core calls can only take turns, on two they meet.
        # shellcheck disable=SC2086
        step "client on two cores by $way, $profile" scripts/run-qemu.py "$elf" $flag --client --smp 2 || bad=1
        if [ -n "$flag" ]; then
            step "manifest that is too small, $profile" scripts/run-qemu.py "$elf" --ffa --small-manifest || bad=1
        fi
    done
    # From here on only the release build.
    # shellcheck disable=SC2086
    step "client on one core by $way" scripts/run-qemu.py "$elf" $flag --client || bad=1
    # Linux at EL2, as on machines where it can use KVM.
    # shellcheck disable=SC2086
    step "client with Linux at EL2 by $way" scripts/run-qemu.py "$elf" $flag --client --el2 --smp 2 || bad=1
    # Another Linux takes the place of the first one, and we go on.
    # shellcheck disable=SC2086
    step "kexec by $way" scripts/run-qemu.py "$elf" $flag --kexec --smp 2 || bad=1
    if [ -z "$flag" ]; then
        step "times of calls" scripts/run-qemu.py "$elf" --measure || bad=1
    fi
    return $bad
}

proofs & jobs_started+=($!)
lints & jobs_started+=($!)
images & jobs_started+=($!)
failed=0
if wait $!; then
    guests SMC "" & jobs_started+=($!)
    guests FF-A --ffa & jobs_started+=($!)
else
    failed=1
fi

for pid in "${jobs_started[@]}"; do wait "$pid" || failed=1; done
rm -rf "$work"
if [ $failed = 0 ]; then
    echo "ALL CHECKS PASSED in $((SECONDS - start)) s"
else
    echo "CHECKS FAILED after $((SECONDS - start)) s"
fi
exit $failed
