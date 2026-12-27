#!/usr/bin/env bash
# The proofs of the core: scan for ways around them, verify, and verify again with Verus' own ban on
# escapes, for the host and for the target. Then the tests of the compiled code on the host.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/env.sh
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-8}"
src=crates/core/src
doc=docs/THREADS.md
target=aarch64-unknown-none-softfloat
# Raise this as the crate grows. Fewer means that something was left out.
min_verified=172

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

# A file that lib.rs does not name is not verified.
for file in "$src"/*.rs; do
    name=$(basename "$file" .rs)
    case $name in lib) continue ;; esac
    grep -qE "^(pub )?mod $name;$" "$src/lib.rs" || { echo "FAIL: lib.rs leaves out $name"; exit 1; }
done
if [ -n "$(find "$src" -mindepth 2 -name '*.rs')" ]; then
    echo "FAIL: this script expects all files of the core in one folder"
    exit 1
fi

# Every theorem that the document names must exist.
names=$(sed -n '/^## The theorems/,/^## /p' "$doc" | grep '^|' | cut -d'|' -f2 | grep -oE '`[a-z_]+`' | tr -d '`' || true)
[ "$(wc -w <<<"$names")" -ge 40 ] || { echo "FAIL: no list of theorems in $doc"; exit 1; }
for name in $names; do
    grep -qE "^pub proof fn $name\(" "$src"/*.rs || { echo "FAIL: $doc names $name, which is not there"; exit 1; }
done

# $1: what this run is; the rest: the command. `touch`, since a cached build verifies nothing.
run() {
    local name=$1 out count
    shift
    touch "$src/lib.rs"
    out=$("$@" 2>&1) || { echo "$out"; echo "FAIL: $name"; exit 1; }
    # The last result is that of the core. Before it may come that of vstd.
    count=$(sed -nE 's/^verification results:: ([0-9]+) verified, 0 errors.*/\1/p' <<<"$out" | tail -1)
    if [ "${count:-0}" -lt "$min_verified" ]; then
        echo "$out"
        echo "FAIL: $name: only ${count:-0} items were verified"
        exit 1
    fi
    echo "$name: $count verified, 0 errors"
}

run "verify" cargo verus verify -p verusty-core --locked
# The ban cannot be applied to vstd, so `focus` leaves vstd out.
run "verify --no-cheating" cargo verus focus -p verusty-core --locked -- --no-cheating
# The kernel is built for this target, and usize or a condition could differ.
run "verify --no-cheating, $target" cargo verus focus -p verusty-core --locked --target "$target" -- --no-cheating

for profile in "" --release; do
    # shellcheck disable=SC2086
    out=$(cargo test -p verusty-core --locked $profile 2>&1) || { echo "$out"; echo "FAIL: tests $profile"; exit 1; }
    echo "tests ${profile:-(debug)}: $(grep -m1 'test result' <<<"$out")"
done
echo "ALL PROOFS CHECKED"
