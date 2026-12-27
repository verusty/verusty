#!/usr/bin/env bash
# The proofs of the core and of the adapter: scan for ways around them, verify, and verify again with Verus'
# own ban on escapes, for the host and for the target. Then the tests of the compiled code on the host.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/env.sh
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-8}"
export CARGO_TERM_COLOR=never
target=aarch64-unknown-none-softfloat

# The verified crates, each after those that it uses. For each the document with its theorems, how many these are
# at least, how many items Verus has to verify, and how many tests have to pass. Raise the numbers as the crates
# grow. Fewer means that something was left out.
crates=(core adapter)
declare -A doc=([core]=docs/THREADS.md [adapter]=docs/ADAPTER.md)
declare -A min_theorems=([core]=40 [adapter]=27)
declare -A min_verified=([core]=172 [adapter]=218)
declare -A min_tests=([core]=5 [adapter]=19)

# $1: a crate. Looks only at the text.
scan() {
    local src=crates/$1/src file name names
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

    # A trait function without a body is believed: its contract is an axiom until something implements it. The one trait
    # is `Glue`. crates/adapter/src/example.rs has to meet its contract, and it contains no lemma.
    if ! awk '
    /^[[:space:]]*\/\// { next }
    /(^|[^a-z_])trait[[:space:]]/ { if (FILENAME !~ /\/machine\.rs$/ || $0 != "pub trait Glue {") { print FILENAME ":" FNR ": " $0; bad = 1 } inside = 1 }
    inside && /(^|[^a-z_])(proof|axiom|broadcast)([^a-z_]|$)/ { print FILENAME ":" FNR ": " $0; bad = 1 }
    /^\}/ { inside = 0 }
    END { exit bad }' "$src"/*.rs; then
        echo "FAIL: $src has a trait other than Glue, or a lemma in it"
        exit 1
    fi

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

    # Every theorem that the document names must exist.
    names=$(sed -n '/^## The theorems/,/^## /p' "${doc[$1]}" | grep '^|' | cut -d'|' -f2 | grep -oE '`[a-z_]+`' | tr -d '`' || true)
    [ "$(wc -w <<<"$names")" -ge "${min_theorems[$1]}" ] || { echo "FAIL: too few theorems in ${doc[$1]}"; exit 1; }
    for name in $names; do
        grep -qE "^ *pub proof fn $name\(" "$src"/*.rs || { echo "FAIL: ${doc[$1]} names $name, which is not there"; exit 1; }
    done
}

# $1: what this run is; $2: the crates that it must verify, in this order; the rest: the command.
# `touch`, since a cached build verifies nothing.
run() {
    local name=$1 list=$2 out counts line crate
    shift 2
    for crate in $list; do touch "crates/$crate/src/lib.rs"; done
    out=$("$@" 2>&1) || { echo "$out"; echo "FAIL: $name"; exit 1; }
    # One result for each crate. Before them may come that of vstd, which the last crates do not hide.
    counts=$(sed -nE 's/^verification results:: ([0-9]+) verified, 0 errors.*/\1/p' <<<"$out" | tail -n "$(wc -w <<<"$list")")
    line=
    for crate in $list; do
        read -r count || count=0
        if [ "${count:-0}" -lt "${min_verified[$crate]}" ]; then
            echo "$out"
            echo "FAIL: $name: only ${count:-0} items of $crate were verified"
            exit 1
        fi
        line+=" $crate $count verified, 0 errors;"
    done <<<"$counts"
    echo "$name:${line%;}"
}

for crate in "${crates[@]}"; do scan "$crate"; done
echo "scan: no escapes in ${crates[*]}"

all=${crates[*]}
packages=("${crates[@]/#/--package=verusty-}")
# Here only vstd counts, on which both crates rest. The next run is stricter for the crates themselves. Cargo keeps
# the result for vstd, so it is verified once in each target folder.
run "verify, with vstd" core cargo verus verify --package=verusty-core --locked
# The ban cannot be applied to vstd, so `focus` leaves vstd out.
run "verify --no-cheating" "$all" cargo verus focus "${packages[@]}" --locked -- --no-cheating
# The kernel is built for this target, and usize or a condition could differ.
run "verify --no-cheating, $target" "$all" cargo verus focus "${packages[@]}" --locked --target "$target" -- --no-cheating

for profile in "" --release; do
    for crate in "${crates[@]}"; do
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
echo "ALL PROOFS CHECKED"
