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
run_tests() {
    report=$1
    shift
    "${CARGO:-cargo}" test --locked "$@" > "$report" || { cat "$report"; exit 1; }
    cat "$report"
}
"${CARGO:-cargo}" test --locked --all-features -- --list --format terse > "$dir/compiled.log"
run_tests "$dir/all.log" --all-features -- --format pretty --color never
mkdir "$dir/minimal"
CODER_TEST_RECEIPTS="$dir/minimal" run_tests "$dir/minimal/run.log" --no-default-features \
    --test cli -- --format pretty --color never --exact terminal::secure_websocket_first_turn_negotiates_tls_and_survives_a_failed_handshake
cmp "$dir/tls.json" "$dir/minimal/tls.json"
mode=standalone
if test -d external/FreeHand-main; then
    mode=reference
    run_tests "$dir/reference.log" --all-features -- --ignored --format pretty --color never
fi
cd verification
lake env lean -DwarningAsError=true --run "$PWD/Suite.lean" "$dir" "$mode"
# Dropping one passing test must fail even though all remaining tests passed.
mkdir "$dir/missing"
cp "$dir/compiled.log" "$dir/missing/"
sed '/^test terminal::foreground_shell_during_inference \.\.\. ok$/d' "$dir/all.log" > "$dir/missing/all.log"
if lake env lean --run "$PWD/Suite.lean" "$dir/missing" "$mode" > "$dir/missing.log" 2>&1 ||
    ! grep -Fq 'Missing [terminal::foreground_shell_during_inference]' "$dir/missing.log"; then
    cat "$dir/missing.log"
    echo 'Expected Lean to detect a missing Rust result' >&2
    exit 1
fi
echo 'Lean rejected the missing Rust result as expected.'
cp Audit.lean "$dir/Replay.lean"
cp ../src/shell/policy.rs "$dir/policy.rs"
cp ../src/terminal/origin.rs "$dir/origin.rs"
cat >> "$dir/Replay.lean" <<'EOF'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem checkedManualSource : (include_str "policy.rs") = Coder.Manual.source := by decide
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedManualSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedInputSource : (include_str "origin.rs") = Coder.Steering.source := by decide
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedInputSource]
EOF
while IFS= read -r name; do
    file="$dir/$name.json"
    # Only arrays of unsigned decimal numbers may enter the proof source.
    test -s "$file" || { echo "Missing $name observations" >&2; exit 1; }
    if LC_ALL=C grep -q '[^][0-9,]' "$file"; then
        echo "Invalid $name observation" >&2
        exit 1
    fi
    printf '\ntheorem %sAgrees : Coder.%s = %s := by decide\nrun_cmd Lean.Elab.Command.liftCoreM <| audit [``%sAgrees]\n' \
        "$name" "$name" "$(cat "$file")" "$name" >> "$dir/Replay.lean"
done < "$dir/observations"
lake env lean -s65536 -DwarningAsError=true "$dir/Replay.lean" > "$dir/replay.log" 2>&1 ||
    { cat "$dir/replay.log"; exit 1; }
cat "$dir/replay.log"

# Changing the Rust predicate must fail even with unchanged observation files.
sed 's/!private \&\&/private \&\&/' "$dir/policy.rs" > "$dir/changed.rs"
sed -e 's/include_str "policy.rs"/include_str "changed.rs"/' -e '/^theorem .*Agrees /,$d' \
    "$dir/Replay.lean" > "$dir/ChangedSource.lean"
if lake env lean -s65536 "$dir/ChangedSource.lean" > "$dir/source-mutation.log" 2>&1 ||
    ! grep -Fq 'Coder.Manual.source' "$dir/source-mutation.log" ||
    ! grep -q 'is false' "$dir/source-mutation.log"; then
    cat "$dir/source-mutation.log"
    echo 'Expected Lean to reject the changed manual shell policy' >&2
    exit 1
fi
echo 'Lean rejected the changed Rust policy as expected.'

# Negative control. A dead composer following both handshakes must fail.
sed 's/\[\[22,1,22,1\],\[1,0\]\]/[[22,1,22,1],[0,0]]/' "$dir/Replay.lean" > "$dir/Mutation.lean"
if lake env lean -s65536 "$dir/Mutation.lean" > "$dir/mutation.log" 2>&1 ||
    ! grep -Fq 'Coder.tls = [[22, 1, 22, 1], [0, 0]]' "$dir/mutation.log" ||
    ! grep -q 'is false' "$dir/mutation.log"; then
    cat "$dir/mutation.log"
    echo 'Expected Lean to reject the changed TLS outcome' >&2
    exit 1
fi
echo 'Lean rejected the changed terminal outcome as expected.'

# Reproduce the old -c bug by picking the newer script over a local chat.
sed '/^theorem launchAgrees /s/\[0,1,1,1\]/[0,1,1,2]/' "$dir/Replay.lean" > "$dir/LaunchMutation.lean"
if lake env lean -s65536 "$dir/LaunchMutation.lean" > "$dir/launch-mutation.log" 2>&1 ||
    ! grep -Fq 'Coder.launch =' "$dir/launch-mutation.log" ||
    ! grep -q 'is false' "$dir/launch-mutation.log"; then
    cat "$dir/launch-mutation.log"
    echo 'Expected Lean to reject continuation of the scripted task' >&2
    exit 1
fi
echo 'Lean rejected the changed session selection as expected.'

# A busy draft survives recovery, but clipboard captures cannot enter recall.
sed '/^theorem draftsAgrees /s/0,1,1,1,0,1,1,1,0,0/0,1,1,1,0,1,1,1,0,1/' "$dir/Replay.lean" > "$dir/DraftMutation.lean"
if lake env lean -s65536 "$dir/DraftMutation.lean" > "$dir/draft-mutation.log" 2>&1 ||
    ! grep -Fq 'Coder.drafts =' "$dir/draft-mutation.log" ||
    ! grep -q 'is false' "$dir/draft-mutation.log"; then
    cat "$dir/draft-mutation.log"
    echo 'Expected Lean to reject a clipboard marker in recall' >&2
    exit 1
fi
echo 'Lean rejected the changed clipboard recall as expected.'

# Reintroduce the first provisional reply after a disconnected continuation.
{
    echo 'import Coder'
    sed -n '/^theorem steeringAgrees /s/\[5,2,1,0,0,0,0,/[5,2,1,1,0,0,0,/p' "$dir/Replay.lean"
} > "$dir/RollbackMutation.lean"
if lake env lean -s65536 "$dir/RollbackMutation.lean" > "$dir/rollback-mutation.log" 2>&1 ||
    ! grep -Fq 'Coder.steering =' "$dir/rollback-mutation.log" ||
    ! grep -q 'is false' "$dir/rollback-mutation.log"; then
    cat "$dir/rollback-mutation.log"
    echo 'Expected Lean to reject the stale reply after disconnect' >&2
    exit 1
fi
echo 'Lean rejected the stale reply after disconnect as expected.'
