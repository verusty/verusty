#!/usr/bin/env bash
# The proofs of the verified crates: scan for ways around them, verify, and verify again with Verus' own ban on
# escapes, for the host and for the target. Then the tests of the compiled code on the host.
# Usage: verify.sh [CRATE...]. Without names all of them, and only this counts as a full check. With one name it is
# short enough for a machine that others use too. `core` brings the proofs of vstd with it.
# Two jobs run at the same time, each with a folder for its builds, and together they need up to 4 GB of memory. With
# VERIFY_JOBS=1 they run one after the other, for about 3 GB.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/env.sh
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-8}"
export CARGO_TERM_COLOR=never
target=aarch64-unknown-none-softfloat

# The verified crates, each after those that it uses. For each how many items Verus has to verify, and how many tests
# have to pass. Raise the numbers as the crates grow. Fewer means that something was left out.
known=(core space calls adapter manager)
declare -A min_verified=([core]=174 [space]=141 [calls]=174 [adapter]=415 [manager]=172)
declare -A min_tests=([core]=5 [space]=9 [calls]=4 [adapter]=36 [manager]=24)
# The documents that list theorems, how many these are at least, and the crates where they are.
documents=(docs/THREADS.md docs/TA.md docs/ADAPTER.md docs/FFA.md)
declare -A min_theorems=([docs/THREADS.md]=40 [docs/TA.md]=25 [docs/ADAPTER.md]=42 [docs/FFA.md]=17)
declare -A proven_in=([docs/THREADS.md]="core" [docs/TA.md]="space calls adapter" [docs/ADAPTER.md]="adapter" [docs/FFA.md]="adapter manager")

crates=("$@")
[ $# -gt 0 ] || crates=("${known[@]}")
for crate in "${crates[@]}"; do
    [ -n "${min_verified[$crate]:-}" ] || { echo "FAIL: no verified crate $crate, only ${known[*]}"; exit 2; }
done

# $1: a crate. Looks only at the text.
scan() {
    local src=crates/$1/src file name traits
    [ -f "$src/lib.rs" ] || { echo "FAIL: no $src/lib.rs"; exit 1; }

    # Anything that Verus would believe without a proof. A line that is only a comment does not count.
    if grep -rnE '\b(assume|admit|assume_new|assume_new_fallback)[[:space:]]*\(|\baxiom\b|external_body|external_fn_specification|external_type_specification|external_trait|assume_specification|verifier::external|verifier\(external|assume_termination|no_decreases|may_not_terminate|not\(verus|\bunsafe\b' \
        --include='*.rs' "$src" | grep -vE '^[^:]+:[0-9]+:[[:space:]]*//'; then
        echo "FAIL: $src must not contain proof escapes"
        exit 1
    fi

    # Verus skips what is outside of its macro. There may only be imports, modules and a few attributes,
    # each on a line of its own. Conditions could hide code from Verus, or a check from the compiler, so
    # inside the macro there are none, and outside only on modules and imports for proofs and tests.
    # No block comments, since this scan would not see them. tests.rs is not part of the kernel.
    if ! find "$src" -name '*.rs' ! -name tests.rs -print0 | xargs -0 awk '
    function fail() { print FILENAME ":" FNR ": " $0; bad = 1 }
    FNR == 1 { inside = 0; only = "" }
    /^[[:space:]]*\/\// || /^[[:space:]]*$/ { next }
    /\/\*/ || inside && /(^|[^a-z_])cfg/ { fail(); next }
    /^verus! \{$/ && only == "" { inside = 1; next }
    /^\} \/\/ verus!$/ { inside = 0; next }
    inside { next }
    only == "tests" { if ($0 != "mod tests;") fail(); only = ""; next }
    only == "proofs" && !/^(pub mod [a-z_]+|use [^;]*);$/ { fail(); only = ""; next }
    { only = "" }
    /^#\[cfg\(test\)\]$/ { only = "tests"; next }
    /^#\[cfg\((verus_only|any\(verus_only, test\))\)\]$/ { only = "proofs"; next }
    /^#!\[no_std\]$/ || /^#!?\[allow\([a-z_, ]+\)\]$/ || /^pub mod [a-z_]+;$/ || /^use [^;]*;$/ { next }
    { fail() }
    END { exit bad }'; then
        echo "FAIL: code that is not verified, or not in every build"
        exit 1
    fi

    # A trait function without a body is believed: its contract is an axiom until something implements it. So there are
    # only these four traits, none contains a lemma, and example.rs of the same crate has to meet the contract.
    if ! awk '
    /^[[:space:]]*\/\// { next }
    /(^|[^a-z_])trait[[:space:]]/ { if ($0 !~ /^pub trait (Glue|Hardware|PageList|Manager) \{$/) { print FILENAME ":" FNR ": " $0; bad = 1 } inside = 1 }
    inside && /(^|[^a-z_])(proof|axiom|broadcast)([^a-z_]|$)/ { print FILENAME ":" FNR ": " $0; bad = 1 }
    /^\}/ { inside = 0 }
    END { exit bad }' "$src"/*.rs; then
        echo "FAIL: $src has a trait that is not known here, or a lemma in one"
        exit 1
    fi
    traits=$(sed -nE 's/^pub trait ([A-Za-z]+) .*/\1/p' "$src"/*.rs)
    for name in $traits; do
        grep -qE "^impl $name for " "$src/example.rs" || { echo "FAIL: $src/example.rs does not implement $name"; exit 1; }
    done

    # A file that lib.rs does not name is not verified.
    for file in "$src"/*.rs; do
        name=$(basename "$file" .rs)
        case $name in lib) continue ;; esac
        grep -qE "^(pub )?mod $name;$" "$src/lib.rs" || { echo "FAIL: $src/lib.rs leaves out $name"; exit 1; }
    done
    if [ -n "$(find "$src" -mindepth 2 -name '*.rs')" ]; then
        echo "FAIL: this script expects all files of $1 in one folder"
        exit 1
    fi
    # Without this line cargo verus skips the whole crate.
    grep -A1 '^\[package.metadata.verus\]$' "crates/$1/Cargo.toml" | grep -qx 'verify = true' \
        || { echo "FAIL: crates/$1 is not marked for verification"; exit 1; }
}

# $1: a document. Every theorem that it names must exist, or be a statement that contracts of functions keep.
theorems() {
    local doc=$1 sources=() names name crate
    for crate in ${proven_in[$doc]}; do sources+=("crates/$crate/src"/*.rs); done
    names=$(sed -nE '/^## ([0-9]+\. )?The theorems/,/^## /p' "$doc" | grep '^|' | cut -d'|' -f2 | grep -oE '`[a-z_]+`' | tr -d '`' || true)
    [ "$(wc -w <<<"$names")" -ge "${min_theorems[$doc]}" ] || { echo "FAIL: too few theorems in $doc"; exit 1; }
    for name in $names; do
        grep -qE "^ *pub (proof|open spec) fn $name\(" "${sources[@]}" || { echo "FAIL: $doc names $name, which is not there"; exit 1; }
    done
}

# $1: what this run is; $2: the crate that it must verify; the rest: the command.
# `cargo clean`, since a cached build verifies nothing.
run() {
    local name=$1 crate=$2 out count
    shift 2
    cargo clean --quiet --package="verusty-$crate" --locked
    cargo clean --quiet --package="verusty-$crate" --locked --target "$target"
    out=$("$@" 2>&1) || { echo "$out"; echo "FAIL: $name: $crate"; exit 1; }
    # The last result is that of the crate. Before it may come that of vstd.
    count=$(sed -nE 's/^verification results:: ([0-9]+) verified, 0 errors.*/\1/p' <<<"$out" | tail -n 1)
    if [ "${count:-0}" -lt "${min_verified[$crate]}" ]; then
        echo "$out"
        echo "FAIL: $name: only ${count:-0} items of $crate were verified, not ${min_verified[$crate]}"
        exit 1
    fi
    echo "$name: $crate $count verified, 0 errors"
}

for crate in "${crates[@]}"; do scan "$crate"; done
echo "scan: no escapes in ${crates[*]}"
# A document counts when all crates that it speaks of are checked.
for doc in "${documents[@]}"; do
    complete=1
    for crate in ${proven_in[$doc]}; do [[ " ${crates[*]} " == *" $crate "* ]] || complete=0; done
    if [ $complete = 1 ]; then
        theorems "$doc"
        echo "theorems of $doc: all there"
    fi
done

# The rest: crates. Proofs, and then the tests.
check() {
    local crate profile out passed
    for crate in "$@"; do
        if [ "$crate" = core ]; then
            # Here only vstd counts, on which all crates rest. The next run is stricter for the crate itself. Cargo keeps
            # the result for vstd, so it is verified once in each target folder.
            run "verify, with vstd" core cargo verus verify --package=verusty-core --locked
        fi
        # The ban cannot be applied to vstd, so `focus` leaves vstd out.
        run "verify --no-cheating" "$crate" cargo verus focus "--package=verusty-$crate" --locked -- --no-cheating
        # The kernel is built for this target, and usize or a condition could differ.
        run "verify --no-cheating, $target" "$crate" cargo verus focus "--package=verusty-$crate" --locked --target "$target" -- --no-cheating
    done
    for profile in "" --release; do
        for crate in "$@"; do
            # shellcheck disable=SC2086
            out=$(cargo test -p "verusty-$crate" --locked $profile 2>&1) || { echo "$out"; echo "FAIL: tests of $crate $profile"; exit 1; }
            passed=$(sed -nE 's/^test result: ok\. ([0-9]+) passed.*/\1/p' <<<"$out" | awk '{ n += $1 } END { print n + 0 }')
            if [ "$passed" -lt "${min_tests[$crate]}" ]; then
                echo "$out"
                echo "FAIL: only $passed tests of $crate ${profile:-(debug)} passed, not ${min_tests[$crate]}"
                exit 1
            fi
            echo "tests of $crate ${profile:-(debug)}: $(grep 'test result' <<<"$out" | grep -oE '[0-9]+ passed; [0-9]+ failed' | grep -v '^0 passed; 0' | paste -sd, | sed 's/,/, /g')"
        done
    done
}

# About the same work for each job.
one=()
two=()
for crate in "${crates[@]}"; do
    case $crate in core | space | calls) one+=("$crate") ;; *) two+=("$crate") ;; esac
done
pids=()
if [ ${#one[@]} -gt 0 ]; then
    CARGO_TARGET_DIR="$CARGO_TARGET_DIR/one" check "${one[@]}" &
    pids+=($!)
    # A failure shows again below.
    [ "${VERIFY_JOBS:-2}" != 1 ] || wait $! || true
fi
if [ ${#two[@]} -gt 0 ]; then
    CARGO_TARGET_DIR="$CARGO_TARGET_DIR/two" check "${two[@]}" &
    pids+=($!)
fi
# Each job says itself what failed.
bad=0
for pid in "${pids[@]}"; do wait "$pid" || bad=1; done
[ $bad = 0 ] || exit 1
if [ "${crates[*]}" = "${known[*]}" ]; then
    echo "ALL PROOFS CHECKED"
else
    echo "CHECKED: ${crates[*]}. A full check has no names."
fi
