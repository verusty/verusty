#!/usr/bin/env bash
# Install the pinned Verus release (x86-64 Linux) and its Rust toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/env.sh
if [ ! -x "$VERUS_ROOT/verus-x86-linux/verus" ]; then
    mkdir -p "$VERUS_ROOT"
    zip="$VERUS_ROOT/verus.zip"
    curl -fsSLo "$zip" "https://github.com/verus-lang/verus/releases/download/release/$VERUS_VERSION/verus-$VERUS_VERSION-x86-linux.zip"
    echo "$VERUS_SHA256  $zip" | sha256sum -c
    unzip -q "$zip" -d "$VERUS_ROOT"
    rm "$zip"
fi
rustup toolchain install   # reads rust-toolchain.toml
verus --version
