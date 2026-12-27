# Source this file. Single place where the Verus version is pinned.
# Keep in step with rust-toolchain.toml and the vstd version in Cargo.toml.
VERUS_VERSION=0.2026.12.20.7c69201
VERUS_SHA256=eadaef1792343e7bb8c220d63411d228d898085f5a66bca79e15754cf443b365
VERUS_ROOT="$HOME/.local/opt/verus/$VERUS_VERSION"
export PATH="$VERUS_ROOT/verus-x86-linux:$PATH"
# Pinned boot images of everything around Verusty: TF-A, U-Boot, Linux, root file system.
export VERUSTY_STACK="${VERUSTY_STACK:-$HOME/.local/opt/verusty/stack}"
