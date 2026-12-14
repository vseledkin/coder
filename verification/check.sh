#!/bin/sh
# The Rust tests capture data. Lean checks both the design and those exact data.
set -eu
cd "$(dirname "$0")/.."
mkdir -p target/verification
dir=$(mktemp -d "$PWD/target/verification/run.XXXXXXXX")
export CODER_TEST_RECEIPTS="$dir"
printf 'Verification evidence in %s\n' "$dir"
git rev-parse HEAD > "$dir/revision" 2>/dev/null || echo unknown > "$dir/revision"
git status --porcelain > "$dir/changes" 2>/dev/null || :
(cd verification && lake build && lake env lean --version > "$dir/toolchain")
cat "$dir/toolchain"
"${CARGO:-cargo}" --version >> "$dir/toolchain"
# Both profiles share the proof cache. Neither can replace target/debug/coder
# while a parity suite or a developer is using it.
export CARGO_TARGET_DIR="$PWD/target/verification/build"
"${CARGO:-cargo}" test --locked --all-features
mkdir "$dir/minimal"
CODER_TEST_RECEIPTS="$dir/minimal" "${CARGO:-cargo}" test --locked --no-default-features \
    --test cli -- --exact terminal::secure_websocket_first_turn_negotiates_tls_and_survives_a_failed_handshake
cmp "$dir/tls.json" "$dir/minimal/tls.json"
cd verification
cp Audit.lean "$dir/Replay.lean"
for name in agent tls fallback recovery effort startup discovery bindings launch preferences choices refresh branch budgets drafts navigation; do
    file="$dir/$name.json"
    # Only arrays of unsigned decimal numbers may enter the proof source.
    test -s "$file" || { echo "Missing $name observations" >&2; exit 1; }
    if LC_ALL=C grep -q '[^][0-9,]' "$file"; then
        echo "Invalid $name observation" >&2
        exit 1
    fi
    printf '\ntheorem %sAgrees : Coder.%s = %s := by decide\nrun_cmd Lean.Elab.Command.liftCoreM <| audit [``%sAgrees]\n' \
        "$name" "$name" "$(cat "$file")" "$name" >> "$dir/Replay.lean"
done
lake env lean -DwarningAsError=true "$dir/Replay.lean" > "$dir/replay.log" 2>&1 ||
    { cat "$dir/replay.log"; exit 1; }
cat "$dir/replay.log"

# Negative control. A dead composer following both handshakes must fail.
sed 's/\[\[22,1,22,1\],\[1,0\]\]/[[22,1,22,1],[0,0]]/' "$dir/Replay.lean" > "$dir/Mutation.lean"
if lake env lean "$dir/Mutation.lean" > "$dir/mutation.log" 2>&1 ||
    ! grep -Fq 'Coder.tls = [[22, 1, 22, 1], [0, 0]]' "$dir/mutation.log" ||
    ! grep -q 'is false' "$dir/mutation.log"; then
    cat "$dir/mutation.log"
    echo 'Expected Lean to reject the changed TLS outcome' >&2
    exit 1
fi
echo 'Lean rejected the changed terminal outcome as expected.'

# Reproduce the old -c bug by picking the newer script over a local chat.
sed '/^theorem launchAgrees /s/\[0,1,1,1\]/[0,1,1,2]/' "$dir/Replay.lean" > "$dir/LaunchMutation.lean"
if lake env lean "$dir/LaunchMutation.lean" > "$dir/launch-mutation.log" 2>&1 ||
    ! grep -Fq 'Coder.launch =' "$dir/launch-mutation.log" ||
    ! grep -q 'is false' "$dir/launch-mutation.log"; then
    cat "$dir/launch-mutation.log"
    echo 'Expected Lean to reject continuation of the scripted task' >&2
    exit 1
fi
echo 'Lean rejected the changed session selection as expected.'

# A busy draft survives recovery, but clipboard captures cannot enter recall.
sed '/^theorem draftsAgrees /s/0,1,1,1,0,1,1,1,0,0/0,1,1,1,0,1,1,1,0,1/' "$dir/Replay.lean" > "$dir/DraftMutation.lean"
if lake env lean "$dir/DraftMutation.lean" > "$dir/draft-mutation.log" 2>&1 ||
    ! grep -Fq 'Coder.drafts =' "$dir/draft-mutation.log" ||
    ! grep -q 'is false' "$dir/draft-mutation.log"; then
    cat "$dir/draft-mutation.log"
    echo 'Expected Lean to reject a clipboard marker in recall' >&2
    exit 1
fi
echo 'Lean rejected the changed clipboard recall as expected.'
