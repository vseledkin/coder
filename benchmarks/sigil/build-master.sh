#!/bin/sh
# Build the original pre-policy CLI from the pinned local object, never a
# moving branch, an existing binary, or a network checkout. Run at repo root.
set -eu
revision=24456e37bd46c7a54856c8239e55cd7fb267697e
if ! git cat-file -e "$revision^{commit}" 2>/dev/null; then
    echo "Missing pinned master commit $revision; cannot run historical comparison" >&2
    exit 1
fi
source_dir=$(mktemp -d "${TMPDIR:-/tmp}/coder-full.XXXXXXXX")
trap 'rm -rf "$source_dir"' EXIT
git archive --format=tar "$revision" Cargo.toml Cargo.lock src > "$source_dir/source.tar"
tar -xf "$source_dir/source.tar" -C "$source_dir"
# The snapshot predates rust-toolchain.toml. Invoke the wrapper from the
# trusted root, under its pin, with a separate Cargo output directory.
export CARGO_TARGET_DIR="$PWD/target/mbx/sigil-master/$revision"
./scripts/mbx-cargo build --locked --offline --manifest-path "$source_dir/Cargo.toml" --bin coder >&2
printf '%s\n' "$CARGO_TARGET_DIR/debug/coder"
