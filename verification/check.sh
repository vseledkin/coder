#!/bin/sh
# The Rust tests capture data. Lean checks both the design and those exact data.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-10}"
cd "$(dirname "$0")/.."
case ${1:-implementation} in
    model|implementation) phase=${1:-implementation} ;;
    *) echo "Expected model or implementation" >&2; exit 2 ;;
esac
mkdir -p target/verification
dir=$(mktemp -d "$PWD/target/verification/$phase.XXXXXXXX")
printf 'Verification evidence in %s\n' "$dir"
git rev-parse HEAD > "$dir/revision" 2>/dev/null || echo unknown > "$dir/revision"
git status --porcelain > "$dir/changes" 2>/dev/null || :
(cd verification && lake build && lake env lean --version > "$dir/toolchain")
cat "$dir/toolchain"
(cd verification && CODER_PROOF_INDEX="$dir/proof-index.tsv" lake env lean -DwarningAsError=true ProofIndex.lean)
(cd verification && lake env lean -DwarningAsError=true --run CheckCatalog.lean "$dir")
(cd verification && lake env lean -DwarningAsError=true --run Scenarios.lean > "$dir/scenarios.txt")
(cd verification && lake env lean -DwarningAsError=true --run Scenarios.lean terminal > "$dir/terminal.txt")
if test "$phase" = model; then
    (cd verification && lake env lean -DwarningAsError=true Audit.lean) > "$dir/model.log" 2>&1 ||
        { cat "$dir/model.log"; exit 1; }
    grep '^System inventory:' "$dir/model.log"
    grep '^Audited .* theorem declarations' "$dir/model.log"
    echo "Lean audited $(grep -c '^Coder\.' "$dir/model.log") model declarations."
    exit 0
fi

# Only a full checkout can enumerate workspace targets and operational scripts.
python3 -B verification/coverage/attribution.py --indexes "$dir"
python3 -B verification/coverage/matrix.py --indexes "$dir" > "$dir/coverage.tsv"
python3 -B verification/coverage/probe.py --indexes "$dir" > "$dir/coverage-controls.log" ||
    { cat "$dir/coverage-controls.log"; exit 1; }
head -1 "$dir/coverage-controls.log"
python3 -B verification/coverage/check_profiles.py --probe
python3 -B verification/coverage/boundaries.py --indexes "$dir"
python3 -B verification/coverage/check_supplement.py --matrix "$dir/coverage.tsv" --probe
# Replay also audits all model declarations alongside the observed equalities.
cmp "$dir/scenarios.txt" tests/product-scenarios.json || {
    echo "Review the Lean journey in $dir/scenarios.txt and update tests/product-scenarios.json." >&2
    exit 1
}
cmp "$dir/terminal.txt" tests/terminal-scenarios.json || {
    echo "Review the Lean journey in $dir/terminal.txt and update tests/terminal-scenarios.json." >&2
    exit 1
}
unset SIGIL_TEST_RECEIPTS
export CODER_TEST_RECEIPTS="$dir"
# Both profiles share the proof cache. Neither can replace target/debug/coder
# while a parity suite or a developer is using it.
export CARGO_TARGET_DIR="$PWD/target/mbx/verification"
mbx_cargo=./scripts/mbx-cargo
cargo --version >> "$dir/toolchain"
"$mbx_cargo" --version >> "$dir/toolchain"
if test "${CODER_VERIFY_CODEX:-0}" = 1; then
    "$mbx_cargo" build --locked --all-features
fi
python3 verification/catalog_evidence.py "$dir" "$CARGO_TARGET_DIR/debug/coder"
run_tests() {
    report=$1
    shift
    "$mbx_cargo" test --locked "$@" > "$report" || { cat "$report"; exit 1; }
    cat "$report"
}
# The default workspace member is the CLI, not the interpreter. Exercise
# adversarial graph transitions separately from the CLI result inventory.
(
    unset CODER_TEST_RECEIPTS
    "$mbx_cargo" test --locked -p sigil-runtime
    # Separate discovery and one fresh directory per library receipt owner.
    stage="$dir/sigil"
    mkdir "$stage"
    "$mbx_cargo" test --locked -p sigil-runtime --lib -- --list --format terse --exact \
        tests::mixed_runtime tests::handles::private_handles > "$stage/compiled.log"
    capture_sigil() {
        mkdir "$stage/$2"
        (SIGIL_TEST_RECEIPTS="$stage/$2" run_tests "$stage/$2.log" -p sigil-runtime --lib \
            -- --exact "$1" --format pretty --color never)
    }
    capture_sigil tests::mixed_runtime mixedRuntime
    capture_sigil tests::handles::private_handles privateHandles
)
# Scope runs CPU-only egui tests; neither executable starts a window here.
mkdir "$dir/viewer"
SCOPE_TEST_RECEIPTS="$dir/viewer" "$mbx_cargo" test --locked -p coder-observe -p coder-scope -p scope-window
"$mbx_cargo" test --locked -p coder-scope --example scope_live
"$mbx_cargo" tree --locked -p coder-scope --edges normal,build --prefix none > "$dir/scope-tree"
if grep -Eq '^(coder|sigil-runtime) ' "$dir/scope-tree"; then
    echo 'Execution must remain outside the standalone viewer build' >&2
    exit 1
fi
"$mbx_cargo" tree --locked -p coder --edges normal,build --prefix none > "$dir/cli-tree"
if grep -Eq '^(coder-scope|coder-observe|eframe|egui|egui-winit|winit) ' "$dir/cli-tree"; then
    echo 'Desktop dependencies must not enter the default Coder build' >&2
    exit 1
fi
"$mbx_cargo" test --locked --all-features -- --list --format terse > "$dir/compiled.log"
# Snapshot the editor prerequisite independently of the test result. The
# reference-only pass must never provision external tools on a cold checkout.
editor=bundled
if test "${NVIM_BIN+x}" = x; then editor=custom; fi
if test -d "target/neovim/v1/$editor"; then touch "$dir/neovim-ready"; fi
# Bind the first completed Rust batch to the exact literals handed to replay.
# Keep the seal in this shell, never in a prior or user-selected evidence root.
rust_custody() {
    python3 -I -B -S - "$dir" "$@" <<'PY'
from hashlib import sha256
from pathlib import Path
import json
import stat
import sys

root = Path(sys.argv[1])
mode = sys.argv[2]
if mode == 'empty':
    if any(root.glob('*.json')):
        sys.exit('Unexpected receipt before core tests')
    sys.exit(0)
if mode == 'capture':
    files = [*root.glob('*.json'), *root.glob('sigil/*/*.json')]
elif mode == 'replay':
    names = (root / 'observations').read_text().splitlines()
    if not all(n.isascii() and n.isalpha() for n in names):
        sys.exit('Invalid final observation name')
    if len(set(n.casefold() for n in names)) != len(names):
        sys.exit('Duplicate final observation')
    files = [root / (n + '.json') for n in names[:int(sys.argv[3])]]
    lines = set((root / 'Replay.lean').read_bytes().splitlines())
else:
    sys.exit('Unknown Rust custody phase')

rows = []
for file in files:
    info = file.lstat()
    if (not stat.S_ISREG(info.st_mode) or not info.st_size
            or (mode == 'capture' and info.st_nlink != 1)):
        sys.exit('Invalid Rust receipt slot')
    raw = file.read_bytes()
    rows.append((file.name, info.st_dev, info.st_ino, sha256(raw).hexdigest()))
    if mode == 'replay':
        prefix = f'theorem {file.stem}Agrees : Coder.{file.stem} = '.encode()
        if prefix + raw + b' := by decide' not in lines:
            sys.exit('Missing or changed Rust comparison')
if not rows:
    sys.exit('Empty Rust receipt batch')
print(sha256(json.dumps(sorted(rows)).encode()).hexdigest())
PY
}
rust_custody empty
run_tests "$dir/all.log" --all-features -- --format pretty --color never
rust_capture=$(rust_custody capture)
mkdir "$dir/minimal"
# POSIX shells may retain assignments made before a shell function. Never
# let the minimal witness redirect subsequent reference or example receipts.
(CODER_TEST_RECEIPTS="$dir/minimal" run_tests "$dir/minimal/run.log" --no-default-features \
    --test cli -- --format pretty --color never --exact terminal::secure_websocket_first_turn_negotiates_tls_and_survives_a_failed_handshake)
cmp "$dir/tls.json" "$dir/minimal/tls.json"
mode=standalone
if test -d external/FreeHand-main; then
    mode=reference
    run_tests "$dir/reference.log" --all-features -- --ignored --skip neovim:: --format pretty --color never
fi
cd verification
lake env lean -DwarningAsError=true --run "$PWD/Suite.lean" "$dir" "$mode"
rust_count=$(wc -l < "$dir/observations")
# Dropping one passing test must fail even though all remaining tests passed.
mkdir "$dir/missing"
cp "$dir/compiled.log" "$dir/missing/"
if test -f "$dir/neovim-ready"; then touch "$dir/missing/neovim-ready"; fi
sed '/^test terminal::foreground_shell_during_inference \.\.\. ok$/d' "$dir/all.log" > "$dir/missing/all.log"
if lake env lean --run "$PWD/Suite.lean" "$dir/missing" "$mode" > "$dir/missing.log" 2>&1 ||
    ! grep -Fq 'Missing [terminal::foreground_shell_during_inference]' "$dir/missing.log"; then
    cat "$dir/missing.log"
    echo 'Expected Lean to detect a missing Rust result' >&2
    exit 1
fi
echo 'Lean rejected the missing Rust result as expected.'
# Keep the CLI control intact; vary only the library inputs to these checks.
bad="$dir/bad-sigil"
mkdir "$bad"
cp "$dir/compiled.log" "$dir/all.log" "$bad/"
if test -f "$dir/neovim-ready"; then touch "$bad/neovim-ready"; fi
cp -R "$dir/sigil" "$bad/"
reject_sigil() {
    if lake env lean --run "$PWD/Suite.lean" "$bad" "$mode" > "$dir/$1.log" 2>&1 ||
        ! grep -Fq "$2" "$dir/$1.log"; then
        echo "Expected Suite to reject $1: $2" >&2
        exit 1
    fi
}
sed '/^tests::handles::private_handles: test$/d' "$dir/sigil/compiled.log" > "$bad/sigil/compiled.log"
reject_sigil missing-sigil-owner 'compiled inventory mismatch. Missing [tests::handles::private_handles]'
cp "$dir/sigil/compiled.log" "$bad/sigil/"
sed '/^test tests::mixed_runtime \.\.\. ok$/d' "$dir/sigil/mixedRuntime.log" > "$bad/sigil/mixedRuntime.log"
reject_sigil missing-sigil 'mixedRuntime.log passed mismatch. Missing [tests::mixed_runtime]'
cp "$dir/sigil/mixedRuntime.log" "$bad/sigil/"
mv "$bad/sigil/privateHandles/privateHandles.json" "$bad/sigil/privateHandles/mixedRuntime.json"
reject_sigil wrong-sigil 'privateHandles files mismatch. Missing [privateHandles.json], unexpected [mixedRuntime.json]'
# The release checker consumes Python 3.11+ and OpenSSH, not Cargo. Keep its
# receipt separate from the exact Rust inventory audited in Suite.lean.
(cd .. && python3 verification/release_evidence.py) > "$dir/releaseGate.json"
echo releaseGate >> "$dir/observations"
python3 install_probe.py > "$dir/installPlan.json"
echo installPlan >> "$dir/observations"
# Finish builds and test-owned receipts before launching any direct binaries.
# Keep package feature sets separate and preserve the minimal TLS CLI above.
(cd .. && "$mbx_cargo" test --locked --example cache_replay)
(cd .. && CODER_TEST_RECEIPTS="$dir" CODER_TRAJECTORY_BINARY="$CARGO_TARGET_DIR/debug/coder" "$mbx_cargo" test --quiet --locked --example trajectory -- --include-ignored)
(cd .. && CODER_TEST_RECEIPTS="$dir" "$mbx_cargo" test --quiet --locked --example build_reuse)
lake env lean -DwarningAsError=true --run CheckSigil.lean ../benchmarks/sigil/cases.json
(cd .. && "$mbx_cargo" build --locked -p coder-observe --example scope_replay --example scope_stream --example scope_producer)
(cd .. && "$mbx_cargo" build --locked -p coder-scope --example scope_live)
(cd .. && "$mbx_cargo" build --locked --example context_once --example cache_replay --example trajectory \
    --example work_planner --example sigil_replay --example sigil_full --example usage_repair)
(cd .. && python3 -B verification/evidence.py "$dir")
# Host doubles, loopback CLI and native Cargo install. Do not use a real
# Harbor environment, inherited credentials or an installed user prefix.
(cd .. && env -i PATH=/usr/bin:/bin "$(command -v python3)" -I -B -S verification/harbor_local.py --offline "$CARGO_TARGET_DIR/debug/coder" "$dir/adapter-offline")
ln "$dir/adapter-offline/harborLocal.json" "$dir/harborLocal.json"
echo harborLocal >> "$dir/observations"
(cd .. && env -i PATH=/usr/bin:/bin "$(command -v python3)" -I -B -S verification/harbor_local.py --loopback "$CARGO_TARGET_DIR/debug/coder" "$dir/adapter-loopback")
ln "$dir/adapter-loopback/harborLocalLoopback.json" "$dir/harborLocalLoopback.json"
echo harborLocalLoopback >> "$dir/observations"
(cd .. && python3 -I -B -S verification/installed_local.py "$dir") > "$dir/installedLocal.json"
echo installedLocal >> "$dir/observations"
# This inventory remains independent of the concurrent producer plan.
printf '%s\n' scopeReplay scopeStream scopeProducer scopeDispatch scopeEdges >> "$dir/observations"
cp "$dir/viewer/scopeCatalog.json" "$dir/scopeCatalog.json"
echo scopeCatalog >> "$dir/observations"
cp "$dir/viewer/scopeNavigation.json" "$dir/scopeNavigation.json"
echo scopeNavigation >> "$dir/observations"
cp "$dir/viewer/scopeAttach.json" "$dir/scopeAttach.json"
echo scopeAttach >> "$dir/observations"
for check in scopeTelemetry scopeHub scopeAppearance scopeHeader scopeInspector scopeSessions scopeSelection scopeBackground scopeLayout scopeFooter scopeResume scopeActivity scopeAttachOrder; do
    cp "$dir/viewer/$check.json" "$dir/$check.json"
    echo "$check" >> "$dir/observations"
done
printf '%s\n' semanticReplay checkpointReplay adaptiveReplay continuationReplay >> "$dir/observations"
echo trajectoryEvidence >> "$dir/observations"
echo coordinatorDecisions >> "$dir/observations"
echo trialCustody >> "$dir/observations"
echo liveRoutes >> "$dir/observations"
echo cleanupDecisions >> "$dir/observations"
echo taskAdmission >> "$dir/observations"
echo schedulerRepair >> "$dir/observations"
echo configMigration >> "$dir/observations"
echo milestoneBudget >> "$dir/observations"
echo milestoneGrades >> "$dir/observations"
echo paretoFront >> "$dir/observations"
echo workPlanner >> "$dir/observations"
printf '%s\n' sigilGraph sigilReplay sigilFrames sigilFull sigilLoopback sigilRecovery sigilTools sigilRepair sigilProjection sigilSteered sigilManual sigilCheckpoint sigilQueue sigilDisconnect sigilStorage sigilBilling sigilReplacement sigilProgress sigilJoint sigilOverhead sigilLease >> "$dir/observations"
printf '%s\n' buildReuse usageRepair evidencePool fixtureOrder >> "$dir/observations"
# Suite registered these names separately from the CLI. Publish without
# replacing a prior receipt, after the other example and test producers.
for id in mixedRuntime privateHandles; do
    src="$dir/sigil/$id/$id.json"
    if test "$(grep -Fxc "$id" "$dir/observations")" != 1 ||
        test ! -f "$src" || test ! -s "$src" || test -L "$src"; then
        echo "Expected one registered, regular, nonempty $id receipt" >&2
        exit 1
    fi
    ln "$src" "$dir/"
done
(cd .. && python3 -B verification/coverage/external.py --indexes "$dir" --receipts "$dir" --probe)
printf '10000 9000 0 0 0 10 1 0 0 0 19000\n' | lake env lean --run VerifyUsage.lean > "$dir/cache-price.txt"
grep -qx '1 19000' "$dir/cache-price.txt"
if printf '10000 9000 0 0 0 10 1 0 0 0 100000\n' | lake env lean --run VerifyUsage.lean > "$dir/cache-price-invalid.log" 2>&1 ||
    ! grep -q 'Per-request price mismatch' "$dir/cache-price-invalid.log"; then
    echo 'Expected Lean to reject a cache-blind journal price' >&2
    exit 1
fi
printf '%s\n' '512 384 25 5 2 10 1 12 20 40 1834' '513 384 25 5 2 20 2 24 40 60 3648' |
    lake env lean --run VerifyUsage.lean > "$dir/cache-tiers.txt"
grep -qx '2 5482' "$dir/cache-tiers.txt"
if printf '%s\n' '512 384 25 5 2 10 1 12 20 40 1835' '513 384 25 5 2 20 2 24 40 60 3647' |
    lake env lean --run VerifyUsage.lean > "$dir/cache-offset.log" 2>&1 ||
    ! grep -q 'Per-request price mismatch' "$dir/cache-offset.log"; then
    echo 'Expected Lean to reject offsetting price errors with the right sum' >&2
    exit 1
fi
if printf '%s\n' '513 384 25 26 2 20 2 24 40 60 3648' |
    lake env lean --run VerifyUsage.lean > "$dir/cache-duration.log" 2>&1 ||
    ! grep -q 'Invalid cache partition or price' "$dir/cache-duration.log"; then
    echo 'Expected Lean to reject a write duration beyond the total' >&2
    exit 1
fi
lake env python3 -B contract_probe.py > "$dir/contract-controls.log" ||
    { cat "$dir/contract-controls.log"; exit 1; }
python3 -B control_probe.py > "$dir/controlPool.json"
echo controlPool >> "$dir/observations"
cp Audit.lean "$dir/Replay.lean"
cp ../src/trace/delta.rs "$dir/delta.rs"
cp ../src/transport/faults.rs "$dir/faults.rs"
cp ../src/hooks/plan.rs "$dir/hooks.rs"
cp ../src/invocation.rs "$dir/invocation.rs"
cp ../src/chat/choice.rs "$dir/choice.rs"
cp ../src/progress/reminder.rs "$dir/reminder.rs"
cp ../src/terminal/vi/count.rs "$dir/count.rs"
cp ../src/stats/duplicates.rs "$dir/duplicates.rs"
cp ../src/git/registration.rs "$dir/registration.rs"
cp ../src/transport/retry/plan.rs "$dir/plan.rs"
cp ../src/project/trust.rs "$dir/trust.rs"
cp ../src/history/selection.rs "$dir/selection.rs"
cp ../src/maintenance/retention.rs "$dir/retention.rs"
cp ../src/mcp/outcome.rs "$dir/outcome.rs"
cp ../src/mcp/pagination.rs "$dir/pagination.rs"
cp ../src/mcp/persistent/framing.rs "$dir/framing.rs"
cp ../src/terminal/paste.rs "$dir/paste.rs"
cp ../src/usage/partition.rs "$dir/partition.rs"
cp ../src/usage/evidence.rs "$dir/evidence.rs"
cp ../src/shell/policy.rs "$dir/policy.rs"
cp ../src/agent/options.rs "$dir/options.rs"
cp ../src/terminal/vt/reports/policy.rs "$dir/terminal.rs"
cp ../src/images/boundary.rs "$dir/image.rs"
cp ../src/history/playback.rs "$dir/playback.rs"
cp ../src/session/recovery.rs "$dir/recovery.rs"
cp ../src/compaction/boundary.rs "$dir/boundary.rs"
cp ../src/agent/admission.rs "$dir/admission.rs"
cp ../src/terminal/origin.rs "$dir/origin.rs"
# Check selected Sigil source fragments, not the semantics of the whole fixture.
sed -n '/^[[:space:]]*overflow[.]/p; /^[[:space:]]*forced[.]/p; /^[[:space:]]*recover[.]/p' ../benchmarks/sigil/coder.sgl > "$dir/overflow.sgl"
sed -n '/^[[:space:]]*finish[.]final/p; /^[[:space:]]*final[.]ready/p; /^[[:space:]]*queue[.]/p' ../benchmarks/sigil/coder.sgl > "$dir/goal.sgl"
sed -n '/^[[:space:]]*finish[.]empty/p' ../benchmarks/sigil/coder.sgl > "$dir/empty.sgl"
sed -n '/^[[:space:]]*finish[.]empty/p' ../benchmarks/sigil/retry.sgl > "$dir/retry-edges.sgl"
cmp "$dir/empty.sgl" "$dir/retry-edges.sgl" || {
    echo 'Sigil retry edges differ between the scripted slice and the Coder graph.' >&2
    exit 1
}
# Audit.lean builds kernel-checked proofs of the source equalities.
cat >> "$dir/Replay.lean" <<'EOF'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedSigilCompactionSource : (include_str "overflow.sgl") = Coder.SigilCompaction.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedSigilCompactionSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedSigilGoalSource : (include_str "goal.sgl") = Coder.SigilGoal.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedSigilGoalSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedSigilCoderSource : (include_str "empty.sgl") = Coder.SigilCoder.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedSigilCoderSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedTraceDeltaSource : (include_str "delta.rs") = Coder.TraceDelta.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedTraceDeltaSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedVimSource : (include_str "count.rs") = Coder.Vim.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedVimSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedProgressSource : (include_str "reminder.rs") = Coder.Progress.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedProgressSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedChoiceSource : (include_str "choice.rs") = Coder.Choice.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedChoiceSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedFaultsSource : (include_str "faults.rs") = Coder.Faults.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedFaultsSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedHooksSource : (include_str "hooks.rs") = Coder.Hooks.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedHooksSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedInvocationSource : (include_str "invocation.rs") = Coder.Invocation.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedInvocationSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedImportsSource : (include_str "duplicates.rs") = Coder.Imports.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedImportsSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedWorktreeSource : (include_str "registration.rs") = Coder.Worktree.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedWorktreeSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedRetrySource : (include_str "plan.rs") = Coder.Retry.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedRetrySource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedTrustSource : (include_str "trust.rs") = Coder.Trust.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedTrustSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedSelectionSource : (include_str "selection.rs") = Coder.Selection.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedSelectionSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedRetentionSource : (include_str "retention.rs") = Coder.Retention.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedRetentionSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedToolResultSource : (include_str "outcome.rs") = Coder.ToolResult.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedToolResultSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedPaginationSource : (include_str "pagination.rs") = Coder.Pagination.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedPaginationSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedFramingSource : (include_str "framing.rs") = Coder.Framing.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedFramingSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedPasteSource : (include_str "paste.rs") = Coder.Paste.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedPasteSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedPricingSource : (include_str "partition.rs") = Coder.Pricing.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedPricingSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedAccountingSource : (include_str "evidence.rs") = Coder.Accounting.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedAccountingSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem checkedManualSource : (include_str "policy.rs") = Coder.Manual.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedManualSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedInputSource : (include_str "origin.rs") = Coder.Steering.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedInputSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedSpendingSource : (include_str "admission.rs") = Coder.Spending.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedSpendingSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedCompactionSource : (include_str "options.rs") = Coder.Compaction.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedCompactionSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedPairsSource : (include_str "boundary.rs") = Coder.Pairs.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedPairsSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedJournalSource : (include_str "recovery.rs") = Coder.Journal.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedJournalSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedPlaybackSource : (include_str "playback.rs") = Coder.Playback.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedPlaybackSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedTerminalSource : (include_str "terminal.rs") = Coder.Terminal.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedTerminalSource]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checkedImageBoundarySource : (include_str "image.rs") = Coder.ImageBoundary.source := by check_source
run_cmd Lean.Elab.Command.liftCoreM <| audit [``checkedImageBoundarySource]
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
rust_replay=$(rust_custody replay "$rust_count")
if test "$rust_capture" != "$rust_replay"; then
    echo 'Rust receipt changed between capture and replay' >&2; exit 1
fi
echo "Checking $(grep -c '^theorem checked.*Source ' "$dir/Replay.lean") source files and $(grep -c '^theorem .*Agrees ' "$dir/Replay.lean") behavior comparisons in Lean..."
lake env lean -s65536 -DwarningAsError=true "$dir/Replay.lean" > "$dir/replay.log" 2>&1 ||
    { cat "$dir/replay.log"; exit 1; }
cat "$dir/replay.log"
echo 'Checking that changed policies and observations fail verification...'

# Record shell-quoted arguments verbatim. Multiple checks may target the
# same theorem; their plan index, not the theorem name, identifies each job.
plan="$dir/controls.plan"
reject_changed_source() {
    printf '%s\0' source "$1" "$2" "$3" "$4" "${5:-rs}" >> "$plan"
}
reject_changed_source SigilGoal goal 's/queue.delivered   -> turn/queue.delivered   -> ask/' 'bypassing BeginTurn on a goal continuation' sgl
reject_changed_source SigilCompaction overflow 's/overflow.repeat   -> fail ContextFull/overflow.repeat   -> forced/' 'a second consecutive forced compaction in Sigil' sgl
reject_changed_source SigilCoder empty 's/consecutive_empty < 3/consecutive_empty < 4/' 'a fourth empty reply in the Sigil graph' sgl
reject_changed_source TraceDelta delta 's/keep <= len/keep >= len/' 'a prefix longer than the previous request'
reject_changed_source Faults faults 's/!terminal \&\&/terminal \&\&/' 'retrying terminal provider faults'
reject_changed_source Hooks hooks 's/if blocking/if !blocking/' 'an inverted blocking hook policy'
reject_changed_source Invocation invocation 's/print || session/print \&\& session/' 'a subcommand overriding a print task'
reject_changed_source Choice choice 's/if index == 0/if index == 1/' 'routing a tool call from choice one'
reject_changed_source Progress reminder 's/self.sent >= MAX_REMINDERS/self.sent > MAX_REMINDERS/' 'a fourth reminder during uninterrupted silence'
reject_changed_source Vim count 's/1) [*] motion/1) + motion/' 'adding Vim counts instead of multiplying'
reject_changed_source Imports duplicates 's/!previous_complete/previous_complete/' 'partial usage replacing a complete record'
reject_changed_source Worktree registration 's/"prunable"/"unused"/' 'a stale checkout accepted as live'
reject_changed_source Retry plan 's/if !advised/if advised/' 'a server retry without backoff advice after request exhaustion'
reject_changed_source Trust trust 's/_ => None,/_ => Some(true),/' 'an unknown trust setting granting project access'
reject_changed_source Selection selection 's/!prefix.trim().is_empty()/true/' 'a blank session ID bypassing validation'
reject_changed_source Retention retention 's/marker.strip_suffix.*unwrap_or(marker)/marker.trim()/' 'trimming whitespace from a live snapshot path'
reject_changed_source ToolResult outcome 's/_ => bail!(.*),/_ => Ok(false),/' 'a malformed tool result accepted as success'
reject_changed_source Pagination pagination 's/bail!("Invalid tools.*array");/return Ok(found);/' 'a malformed MCP page treated as the end of a list'
reject_changed_source Framing framing 's/    read_line(/    stream.shutdown(std::net::Shutdown::Write)?; read_line(/' 'a write shutdown before reading a queued reply'
reject_changed_source Paste paste 's/!text.starts_with("!!")/text.starts_with("!!")/' 'a reversed private paste guard'
reject_changed_source Pricing partition 's/checked_sub(cached)?/saturating_sub(cached)/' 'overlapping cache reads treated as free input'
reject_changed_source Accounting evidence 's/map_or(empty,/map_or(true,/' 'absent usage treated as zero for a paid call'
reject_changed_source Manual policy 's/!private \&\&/private \&\&/' 'the inverted shell privacy check'
reject_changed_source Compaction options 's/"tools",/"unused",/' 'a tool override in Chat Completions'
reject_changed_source Terminal terminal 's/recognized.min/recognized.max/' 'a report consuming the start of the draft'
reject_changed_source ImageBoundary image 's/\.all(/.any(/' 'an image suffix accepted on one punctuation character'
reject_changed_source Playback playback 's/call_id == result_id/call_id != result_id/' 'a result assigned to the wrong tool call'
reject_changed_source Journal recovery 's/current == pending/current != pending/' 'a stale checkpoint replacing newer counters'
reject_changed_source Pairs boundary 's/!pending/pending/' 'a cut with pending tool calls'
reject_changed_source Spending admission 's/total < limit/total <= limit/' 'the inclusive cost comparison'

reject_changed_observation() {
    printf '%s\0' observation "$1" '' "$3" "$2" '' >> "$plan"
}

reject_changed_observation fixtureOrder 'publishing fixture completions instead of input order' 's/7,4,7,2,5,1,3/7,4,7,3,2,5,1/'
reject_changed_observation evidencePool 'overbooking the Sigil comparison workers' 's/4,3,1,1/5,3,1,1/'
reject_changed_observation evidencePool 'publishing an incomplete Sigil evidence bundle' 's/18,1,1,1,3/17,1,1,1,3/'
reject_changed_observation controlPool 'counting the same worker result twice' 's/1,0,0,0,0,0/1,0,1,0,0,0/'
reject_changed_observation effortSources 'replacing provider options with the catalog' 's/1,0,4,7,8,9/2,0,1,3/'
reject_changed_observation effortSources 'borrowing effort options from another account' 's/2,0,1,3\],\[4,0,2,3,4,5,6\]\]/1,0,4,7,8,9],[4,0,2,3,4,5,6]]/'
reject_changed_observation effortPicker 'capping the Astra menu at max' 's/1,2,3,4,5,6,7,7/1,2,3,4,5,5/'
reject_changed_observation effortPicker 'downgrading persistent on the wire' 's/6,7,7/6,7,5/'
reject_changed_observation voiceSpaceDraft 'restoring a shortcut space through undo' 's/1086,32,32,1087/1086,32,32,32,1087/'
reject_changed_observation voiceSpaceDraft 'removing a user space with the gesture' 's/1090,32,1087/1090,1087/'
reject_changed_observation voiceSpaces 'opening the microphone before ruling out a third tap' 's/0,0,0,1,1,0\]/1,0,0,0,1,0]/'
reject_changed_observation voiceSpaces 'sending on triple Space instead of muting' 's/1,0,0,1,1,0\],\[0,0,1,0,1,0\]/1,0,0,1,1,0],[0,0,0,0,0,1]/'
reject_changed_observation voiceStatus "showing voice on while muted" 's/1,109,117,116,101,100\]/1,111,110]/'
reject_changed_observation voiceOptions "undimming the voice argument brackets" 's/9,1\],\[91,111/9,0],[91,111/'
reject_changed_observation voiceMute "starting a recording while muted" 's/1,0,2\]/0,1,0]/'
reject_changed_observation voiceControls "submitting a stale final after muting" 's/0,1,1,1,0\]/0,1,1,0,1]/'
reject_changed_observation voiceBindings "restoring a deleted voice binding" 's/1,0\],\[116,121,112,101,100,32,114,101,100,32,103/0,1],[116,121,112,101,100,32,114,101,100,32,103/'
reject_changed_observation voiceBindings "sending a draft on spoken review" 's/0,0\],\[116,121,112,101,100,32,114,101,100\]/0,1],[116,121,112,101,100,32,114,101,100]/'
reject_changed_observation voiceBindings "keeping dictated words on spoken cancel" 's/0,0\],\[116,121,112,101,100\]/0,0],[116,121,112,101,100,32,114,101,100]/'
reject_changed_observation voiceCommands "deleting a typed draft with a spoken count" 's/116,121,112,101,100\],\[\],\[0,0,1/116,121,112,101],[],[0,0,1/'
reject_changed_observation voiceCommands "submitting instead of switching voice off" 's/1,0,0\],\[116,121,112/1,0,1],[116,121,112/'
reject_changed_observation voiceSubmit "sending speech beyond Go go go" 's/70,105,120\],\[\],\[70,105,120\]/70,105,120],[],[70,105,120,32,105,103,110,111,114,101]/'
reject_changed_observation voiceSubmit "submitting the same dictation twice" 's/1,1\],\[70,105,120/1,2],[70,105,120/'
reject_changed_observation scopeReplay "losing one concurrent analyst" 's/400,3,2,0/400,2,1,0/'
reject_changed_observation scopeReplay "finishing analysts in submission order" 's/2100,3,2,32/2100,3,2,23/'
reject_changed_observation scopeReplay "joining by finish order" 's/2500,4,2,32,23/2500,4,2,32,32/'
reject_changed_observation scopeReplay "verifying an unchecked answer" 's/3600,5,2,32,23,1,0,0/3600,5,2,32,23,1,1,0/'
reject_changed_observation scopeReplay "showing a failed validation as verified" 's/1,4200,6,2,32,23,1,0,1/1,4200,6,2,32,23,1,1,0/'
reject_changed_observation scopeReplay "exposing a future retry" 's/2,999,3,2,0/2,999,3,2,2/'
reject_changed_observation scopeReplay "turning cancellation into verification" 's/2,1800,4,3,2,1,1,1,0/2,1800,4,3,2,1,1,0,1/'
reject_changed_observation scopeStream "reapplying a duplicate wait event" 's/7,2,0,2,1,1,1\],\[7,2,0,2,1,1,1/7,2,0,2,1,1,1],[7,2,0,3,1,1,1/'
reject_changed_observation scopeStream "committing a prefix across a hole" 's/7,1,1,2,1,1,1/7,1,1,3,1,1,0/'
reject_changed_observation scopeStream "accepting a snapshot below the gap floor" 's/7,0,1,5,2,1,0/7,2,1,8,3,1,0/'
reject_changed_observation scopeStream "committing a truncated snapshot" 's/7,0,1,5,2,1,0\],\[7,2,1,10/7,2,1,10,3,1,0],[7,2,1,10/'
reject_changed_observation scopeStream "mixing two independent runs" 's/8,1,0,0,0,0,0/8,1,1,12,4,1,0/'
reject_changed_observation scopeStream "losing a gap after a zero-cursor snapshot" 's/9,2,1,1,1,1,0/9,2,0,1,1,1,0/'
reject_changed_observation scopeProducer "losing the eviction marker" 's/1,4,0,1,1,0,0,0,0/1,4,0,0,1,0,0,0,0/'
reject_changed_observation scopeProducer "rejecting the oldest retained sequence" 's/3,4,1,1,0,3,2,2,3/3,4,1,1,1,0,0,0,0/'
reject_changed_observation scopeProducer "serving a future cursor" 's/8,8,9,0,1,0,0,0,0/8,8,9,0,0,9,0,0,0/'
reject_changed_observation scopeProducer "reading through an expired prefix" 's/1,8,3,1,1,0,0,0,0/1,8,3,1,0,8,1,8,8/'
reject_changed_observation scopeProducer "consuming history on a prior read" 's/8,8,1,0,0,3,2,2,3/8,8,1,0,0,4,2,3,4/'
reject_changed_observation scopeProducer "advancing an idle reader" 's/1,1,1,0,0,1,0,0,0/1,1,1,0,0,2,0,0,0/'
reject_changed_observation scopeTelemetry "publishing unsettled usage" 's/\[3,0\]/[3,1]/'
reject_changed_observation scopeTelemetry "accepting regressed time" 's/\[14,0\]/[14,1]/'
reject_changed_observation scopeTelemetry "accepting impossible cache evidence" 's/\[9,0\]/[9,1]/'
reject_changed_observation scopeTelemetry "changing measured zero to rejection" 's/\[8,1\]/[8,0]/'
reject_changed_observation scopeHeader "adding a second inset to the Dock icon" 's/1,512,50/1,512,100/'
reject_changed_observation scopeHeader "overlapping the native window controls" 's/2,82,94/2,82,78/'
reject_changed_observation scopeAppearance "overriding explicit light with the OS theme" 's/\[1,2,1\]/[1,2,2]/'
reject_changed_observation scopeAppearance "leaving system light panels dark" 's/\[3,1,1\]/[3,1,2]/'
reject_changed_observation scopeLayout "retaining pointer focus on a theme button" 's/\[2,1,0\]/[2,1,1]/'
reject_changed_observation scopeLayout "failing to restore side-by-side panes" 's/\[2,0,0\]/[2,1,0]/'
reject_changed_observation scopeFooter "keeping the sidebar open on footer click" 's/\[0,0,0\]/[1,0,0]/'
reject_changed_observation scopeFooter "showing a live connection over saved metadata" 's/\[1,6,0\]/[1,1,0]/'
reject_changed_observation scopeFooter "losing the footer reconnect action" 's/\[1,5,1\]/[1,5,0]/'
reject_changed_observation scopeInspector "using context from the previous attempt" 's/\[7,5,8,9\]/[7,1,8,9]/'
reject_changed_observation scopeInspector "attaching a retry consumer to the first attempt" 's/\[3,1,4\]/[3,1,4,8]/'
reject_changed_observation scopeInspector "showing another node source line" 's/\[0,22\]/[0,23]/'
reject_changed_observation scopeSessions "displaying a replay before attachment" 's/\[0,0,0\]/[0,0,1]/'
reject_changed_observation scopeSessions "inserting an example among terminal rows" 's/\[2,1,0\]/[2,2,0]/'
reject_changed_observation scopeSessions "losing the live row while browsing details" 's/\[1,1,0\]/[1,0,0]/'
reject_changed_observation scopeBackground 'losing background progress' 's/\[3,1,1\]/[1,1,1]/'
reject_changed_observation scopeBackground 'inventing an active dispatch after disconnect' 's/\[3,1,2\]/[3,1,1]/'
reject_changed_observation scopeBackground 'replacing saved details during reconnect' 's/\[1,1,0\]/[1,0,0]/'
reject_changed_observation scopeBackground 'double counting overlapping dispatches' 's/\[1,2,0\],\[1,0,1\],\[4,1,3\]/[1,2,0],[1,0,1],[7,1,3]/'
reject_changed_observation scopeBackground 'hiding a failed dispatch behind a connected link' 's/\[2,0,0\],\[1,0,1\],\[4,1,3\]/[2,0,0],[1,0,1],[4,1,1]/'
reject_changed_observation scopeBackground 'confusing local cursor with lifetime dispatch position' 's/\[1,1,5\]/[7,1,5]/'
reject_changed_observation scopeBackground 'inventing inspectable history after a gap' 's/\[2,0,1\]/[2,0,0]/'
reject_changed_observation scopeBackground 'ignoring peer termination behind the selected graph' 's/\[2,0,4\]/[2,0,1]/'
reject_changed_observation scopeBackground 'forgetting incomplete history on stream end' 's/\[2,0,1\],\[2,0,4\],\[2,1,6\]/[2,0,1],[2,0,4],[2,1,4]/'
reject_changed_observation scopeSelection "ignoring a second saved row click" 's/\[3,1,2\]/[3,1,1]/'
reject_changed_observation scopeSelection "leaving details over a live graph" 's/\[4,2,0\]/[4,2,2]/'
reject_changed_observation scopeSelection "keeping stale session details" 's/\[7,2,0\]/[7,2,1]/'
reject_changed_observation scopeHub "replacing an active session" 's/\[2,0\]/[2,1]/'
reject_changed_observation scopeHub "displacing a full live panel" 's/\[5,0\]/[5,1]/'
reject_changed_observation scopeHub "reconnecting into a different slot" 's/\[4,1\]/[4,2]/'
reject_changed_observation documentationChecks 'accepting an absent guide section' 's/0,0,0,0/0,0,0,1/'
reject_changed_observation documentationChecks 'accepting an image without alt text' 's/1,1,0,0/1,1,0,1/'
reject_changed_observation deliveryWindow 'accepting a foreign session delivery' 's/6,17,1,2,18,0/6,17,1,2,18,1/'
reject_changed_observation deliveryWindow 'accepting a repeated finalization' 's/1,16,1,1,17,0/1,16,1,1,17,1/'
reject_changed_observation deliveryWindow 'sending without BeginTurn' 's/2,17,1,4,18,0/2,17,1,4,18,1/'
reject_changed_observation deliveryWindow 'consuming one final answer twice' 's/2,17,1,2,18,0/2,17,1,2,18,1/'
reject_changed_observation deliveryWindow 'delivering after an exhausted begin' 's/5,17,1,2,18,0/5,17,1,2,18,1/'
reject_changed_observation deliveryWindow 'reusing the first send visit ID' 's/3,18,1,4,26,1/3,18,1,4,10,1/'
reject_changed_observation deliveryWindow 'dropping the permitted continuation callback' 's/0,3,4,1,2,3,4,1/0,3,4,1,3,4,1/'
reject_changed_observation pendingImage 'reusing an unrelated billing stamp' 's/1,1,1,100,80,5,7/1,1,0,100,80,5,7/'
reject_changed_observation pendingImage 'losing the last output unit on recovery' 's/1,8,28,1,1,0,1,8/1,8,27,1,1,0,1,8/'
reject_changed_observation pendingImage 'committing a recorded preview without its debit' 's/4,1,1,1,100,80,5,7,1,0,0,0,0,0,0,0,0,0,1,0,1,7,27,1/4,1,1,1,100,80,5,7,1,0,0,0,0,0,0,0,0,0,1,0,1,7,27,2/'
reject_changed_observation pendingImage 'reapplying a debit on reopen' 's/1,7,27,2,1,0,1,7/2,14,54,2,1,0,1,7/'
reject_changed_observation pendingImage 'duplicating usage after the second reopen' 's/1,8,28,1,1,0,1,8,1,0,1]/1,8,28,1,1,0,2,8,1,0,1]/'
reject_changed_observation scopeRevoke 'suppressing live replacement replay' 's/0,0,1,2,1,1/0,0,1,0,1,1/'
reject_changed_observation scopeRevoke 'pairing after terminal close' 's/1,1,0,0,0,0/1,1,1,0,0,0/'
reject_changed_observation scopeRevoke 'releasing buffered history after close during pairing' 's/2,1,1,0,0,0/2,1,1,1,0,0/'
reject_changed_observation scopeRevoke 'reviving an ended grant' 's/2,1,1,0,0,0/2,0,1,0,0,0/'
reject_changed_observation scopeReadOnly 'issuing an extra POST while live' 's/1,0,2,1,1,2,54,1,5,1,2,1,2,1/1,0,3,1,1,2,54,1,5,1,2,1,2,1/'
reject_changed_observation scopeReadOnly 'replaying a completed Send at late attach' 's/2,0,2,1,1,2,54,1,5,0,1,1,2,1/2,0,2,1,1,2,54,1,5,0,2,1,2,1/'
reject_changed_observation scopeReadOnly 'reporting a detached reader as complete' 's/3,0,2,1,1,2,54,1,5,1,1,0,0,0/3,0,2,1,1,2,54,1,5,1,1,0,0,1/'
reject_changed_observation scopeReadOnly 'retaining a refused update' 's/1,1,2,1,0,2,54,0,3,1,2,1,2,1/1,1,2,1,1,2,54,0,3,1,2,1,2,1/'
reject_changed_observation scopeReadOnly 'losing a usage record at late attach' 's/2,1,2,1,0,2,54,0,3,0,1,1,2,1/2,1,2,1,0,1,54,0,3,0,1,1,2,1/'
reject_changed_observation scopeReadOnly 'rolling back usage on observer loss' 's/3,1,2,1,0,2,54,0,3,1,1,0,0,0/3,1,2,1,0,2,27,0,3,1,1,0,0,0/'
reject_changed_observation scopeReadOnly 'finishing a refused goal after reader loss' 's/3,1,2,1,0,2,54,0,3,1,1,0,0,0/3,1,2,1,0,2,54,1,3,1,1,0,0,0/'
reject_changed_observation refreshIdentity 'retaining the old provider session on explicit reconnect' 's/0,0,1,0,0,0,0,1,1,1,46,81/0,0,0,0,0,0,0,1,1,1,46,81/'
reject_changed_observation refreshIdentity 'omitting conversion on an endpoint change' 's/0,1,1,1,1,1,1,0,0,0,0,54/0,1,1,0,1,1,1,0,0,0,0,54/'
reject_changed_observation refreshIdentity 'accepting a changed peer route' 's/1,1,1,1,1,1,1,0,0,0,0,54/1,1,1,1,1,0,1,0,0,0,0,54/'
reject_changed_observation refreshIdentity 'writing on an incompatible refresh' 's/0,1,1,1,1,1,1,0,0,0,0,54/0,1,1,1,1,1,0,0,0,0,0,54/'
reject_changed_observation refreshIdentity 'sending to the old endpoint after a switch' 's/1,1,1,1,1,1,1,0,0,0,0,54/1,1,1,1,1,1,1,0,0,1,0,54/'
reject_changed_observation refreshIdentity 'using stale usage after compatible refresh' 's/1,0,1,0,0,0,0,1,1,1,46,81/1,0,1,0,0,0,0,1,1,1,73,81/'
reject_changed_observation refreshIdentity 'discarding peer usage at completion' 's/0,0,1,0,0,0,0,1,1,1,46,81/0,0,1,0,0,0,0,1,1,1,46,54/'
reject_changed_observation lockIdentity 'ignoring the replacement failure' 's/0,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,0,1,0,1,27,1,1,0/0,1,1,1,0,1,0,0,1,1,1,1,0,0,0,0,0,1,0,1,27,1,1,0/'
reject_changed_observation lockIdentity 'treating lock replacement as ordinary contention' 's/0,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,0,1,0,1,27,1,1,0/0,1,1,1,1,1,1,0,1,1,1,1,0,0,0,0,0,1,0,1,27,1,1,0/'
reject_changed_observation lockIdentity 'allowing a stale writer to change the journal' 's/1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,0,1,0,1,27,1,1,1/1,1,1,1,1,1,0,0,1,1,0,1,0,0,0,0,0,1,0,1,27,1,1,1/'
reject_changed_observation lockIdentity 'sending with a replaced lock' 's/0,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,0,1,0,1,27,1,1,0/0,1,1,1,1,1,0,0,1,1,1,1,0,0,1,0,0,1,0,1,27,1,1,0/'
reject_changed_observation lockIdentity 'losing exclusion during a valid retry' 's/0,0,1,1,0,0,0,0,1,0,0,0,1,1,1,73,1,1,1,2,54,2,2,0/0,0,1,1,0,0,0,0,1,0,0,0,1,1,1,73,0,1,1,2,54,2,2,0/'
reject_changed_observation lockIdentity 'dropping the second controller charge' 's/1,0,1,1,0,0,0,0,1,0,0,0,1,1,1,73,1,1,1,2,54,2,2,2/1,0,1,1,0,0,0,0,1,0,0,0,1,1,1,73,1,1,1,2,54,1,2,2/'
reject_changed_observation leaseHandoff 'allowing the busy writer to alter the session' 's/0,0,0,1,27,1,1,0,73,2,1,1,1,1,1/0,0,0,1,27,1,1,0,73,2,1,1,1,0,1/'
reject_changed_observation leaseHandoff 'losing the editable draft on contention' 's/0,0,0,1,27,1,1,0,73,2,1,1,1,1,1,1,0/0,0,0,1,27,1,1,0,73,2,1,1,1,1,1,0,0/'
reject_changed_observation leaseHandoff 'retrying without explicit submission' 's/0,0,0,1,27,1,1,0,73,2,1,1,1,1,1,1,0,2/0,0,0,1,27,1,1,0,73,2,1,1,1,1,1,1,1,2/'
reject_changed_observation leaseHandoff 'sending with a stale goal balance' 's/0,0,0,1,27,1,1,0,73,2,1,1,1,1,1,1,0,2,54,2,2,0,0,46,1/0,0,0,1,27,1,1,0,73,2,1,1,1,1,1,1,0,2,54,2,2,0,0,73,1/'
reject_changed_observation leaseHandoff 'admitting work at the exact spending cap' 's/0,0,1,1,27,1,1,0,73,2,1,1,1,1,1,1,0,2,54,2,2,0,1,0/0,0,1,1,27,1,1,0,73,2,1,1,1,1,1,1,0,2,54,2,2,0,0,0/'
reject_changed_observation leaseHandoff 'losing a posting across controllers' 's/0,1,0,1,27,1,1,0,73,2,1,1,1,1,1,1,0,2,54,2,2,1,0,46,1,3,3,81,3,3,1/0,1,0,1,27,1,1,0,73,2,1,1,1,1,1,1,0,2,54,2,2,1,0,46,1,3,3,81,3,2,1/'
reject_changed_observation goalPending 'inventing a reply for an aborted request' 's/1,0,0,1,1,0,1,0,0/1,1,27,1,1,0,1,1,1/'
reject_changed_observation goalPending 'dropping an interrupted reserved charge' 's/1,0,1,0,0,1,1,27/1,0,1,0,0,1,0,0/'
reject_changed_observation goalPending 'charging the ordinary follow-up to the paused goal' 's/2,1,27,1,0,0,2,2,2/2,1,38,1,0,0,2,2,2/'
reject_changed_observation goalPending 'sending the returned draft instead of restoring it' 's/1,0,1,1,1,1,1,27/1,0,1,1,0,2,1,27/'
reject_changed_observation goalPending 'appending a reminder despite queued input' 's/27,1,0,0,2,2,2/27,1,0,1,2,2,2/'
reject_changed_observation systemTurns 'reversing the two native reminders' 's/0,100,4,3,3,3,81,0,3,2,2,73,3,46/0,100,4,3,3,3,81,0,3,2,3,46,2,73/'
reject_changed_observation systemTurns 'accepting completion at exact exhaustion' 's/1,81,4,3,3,3,81,1,3,2/1,81,4,3,3,3,81,0,3,2/'
reject_changed_observation systemTurns 'posting another reminder at the turn limit' 's/0,100,2,0,2,2,54,2,2,1/0,100,2,0,2,2,54,2,2,2/'
reject_changed_observation systemTurns 'sending after immediate completion' 's/1,100,4,1,1,1,27,0,1,0/1,100,4,1,2,1,27,0,1,0/'
reject_changed_observation systemTurns 'forgetting the first debit in the next reminder' 's/2,54,3,27/2,54,3,54/'
reject_changed_observation systemGoalHistory 'delivering a continuation before settlement' 's/10,20,30,20,30,20,40/10,30,20,20,30,20,40/'
reject_changed_observation systemGoalHistory 'creating another user prompt on the native loop' 's/10,20,30,20,30,20]/10,20,30,20,10,30,20]/'
reject_changed_observation systemGoalHistory 'posting a duplicate charge at the Sigil budget boundary' 's/1,54,2,2,54,/1,54,2,3,81,/'
reject_changed_observation goalRuns 'charging cached input twice on a Sigil goal' 's/1,0,2,54,/1,0,2,214,/'
reject_changed_observation goalRuns 'continuing past a token budget' 's/1,1,1,27,/1,1,2,27,/'
reject_changed_observation goalRuns 'overriding the budget with model completion' 's/1,3,2,54,0,1/1,3,2,54,1,0/'
reject_changed_observation goalControls 'retaining a cleared objective' 's/1,1,1,0,0/1,1,1,1,0/'
reject_changed_observation goalBatch 'launching a late shell after an accepted pause' 's/0,1,1,27,6,1,2,1,0,0/0,1,1,27,6,2,2,1,1,0/'
reject_changed_observation goalBatch 'silently dropping the authorized command before a stop' 's/1,0,1,27,6,1,2,1,0,0/1,0,1,27,6,0,2,0,0,0/'
reject_changed_observation goalBatch 'overwriting an accepted blocker with a later completion' 's/1,2,3,81,6,1,2/1,0,3,81,6,1,1/'
reject_changed_observation goalBatch 'running Bash at exact token exhaustion' 's/0,3,1,27,6,0,2,0,0,0/0,3,1,27,6,1,2,1,0,0/'
reject_changed_observation goalBatch 'treating missing budgeted usage as permission to launch' 's/1,4,1,0,6,0,2,0,0,0/1,4,1,0,6,1,2,1,0,0/'
reject_changed_observation goalWorkspace 'running the next shell call after goal completion' 's/1,3,73,54,1,0,0/1,3,73,54,2,1,0/'
reject_changed_observation goalResumeModel 'resetting goal units when switching models' 's/0,55,2,27,54/0,55,2,27,27/'
reject_changed_observation goalResumeModel 'forgetting the earlier charge after restart' 's/1,55,2,27,54,2,3/1,55,2,27,54,2,2/'
reject_changed_observation goalResumeModel 'reversing journal model order on resume' 's/0,55,2,27,54,2,3,1,0,1/0,55,2,27,54,2,3,1,1,0/'
reject_changed_observation goalResumeModel 'sending despite saved cap exhaustion' 's/1,55,1,27,27,1,1,0,0/1,55,1,27,54,2,3,1,0,1/'
reject_changed_observation goalResumeModel 'overriding exhaustion with resumed completion' 's/0,54,2,27,54,2,3,2/0,54,2,27,54,2,3,1/'
reject_changed_observation goalCacheEvidence 'mistaking absent reads for measured zero' 's/0,1,2,44,1,1,110,80,14,1,0/0,1,2,44,0,1,110,80,14,1,1/'
reject_changed_observation goalCacheEvidence 'accepting completion at the exact token limit' 's/1,0,2,44,0,1,110/1,0,2,44,0,0,110/'
reject_changed_observation goalCacheEvidence 'crediting more reads than the reported input' 's/0,2,2,27,1,2,110,80/0,2,2,27,1,2,110,91/'
reject_changed_observation goalCacheEvidence 'discarding the prior goal charge after overlapping writes' 's/1,3,2,27,1,2,110/1,3,2,0,1,2,110/'
reject_changed_observation goalCacheEvidence 'dropping valid reads when output is absent' 's/1,4,2,27,1,2,110,88/1,4,2,27,1,2,110,80/'
reject_changed_observation goalCacheEvidence 'marking empty input as uncertain' 's/0,5,2,34,0,0,100/0,5,2,34,1,0,100/'
reject_changed_observation goalCacheEvidence 'treating an absent usage report as complete' 's/1,7,2,27,1,2,100,80,7,0/1,7,2,27,1,2,100,80,7,1/'
reject_changed_observation goalCacheEvidence 'double counting included cache writes in goal units' 's/0,8,2,36,0,0,110/0,8,2,38,0,0,110/'
reject_changed_observation goalQuoteBoundary 'dropping the provider quote at the cap' 's/0,40000,5800,1,1,27,5800,34200/0,40000,5800,1,1,27,5800,0/'
reject_changed_observation goalQuoteBoundary 'continuing Sigil at exact quote exhaustion' 's/1,40000,5800,1,1,27/1,40000,5800,2,2,54/'
reject_changed_observation goalQuoteBoundary 'charging the provider quote as an additional expense' 's/0,50000,5800,1,1,27,5800/0,50000,5800,1,1,27,55800/'
reject_changed_observation goalQuoteBoundary 'refusing an affordable goal continuation' 's/0,30000,5800,2,2,54/0,30000,5800,1,1,27/'
reject_changed_observation goalQuoteBoundary 'discarding the protected difference after another reply' 's/1,30000,5800,2,2,54,11200,24200/1,30000,5800,2,2,54,11200,0/'
reject_changed_observation goalSpending 'resetting the spending cap on goal resume' 's/1,1,27,1/1,2,27,0/'
reject_changed_observation sigilGoalDenied 'giving a Sigil goal an ungranted shell' 's/2,0,0,0,27/3,1,2,1,27/'
reject_changed_observation scopeGuidance "opening Sessions without explaining the missing graph" 's/0,1,1,1,0,0/0,1,0,1,0,0/'
reject_changed_observation scopeGuidance "sending a busy Scope command to the model" 's/1,1,1,1,0,0/1,1,1,1,0,1/'
reject_changed_observation scopeGrant "dropping an explicitly bound Bash feed" 's/1,1,2,1/1,1,2,0/'
reject_changed_observation scopeGrant "transferring a Bash observation to a new chat" 's/1,0,2,0/1,0,2,1/'
reject_changed_observation scopeGrant "losing observation when tools are disabled" 's/1,1,0,1/1,1,0,0/'
reject_changed_observation scopeGrant "accepting an unrequested workspace grant" 's/0,1,2,0/0,1,2,1/'
reject_changed_observation scopeAttach "authorizing a foreign PID" 's/0,191,0/0,191,1/'
reject_changed_observation scopeAttach "accepting a wrong challenge" 's/0,127,0/0,127,1/'
reject_changed_observation scopeAttach "closing a caller before its child" 's/1,3,0/1,3,1/'
reject_changed_observation scopeAttach "reopening a closed stream" 's/1,15,0/1,15,1/'
reject_changed_observation scopeActivity "moving on a new request" 's/0,33,1,0,70/0,33,0,1,70/'
reject_changed_observation scopeActivity "changing expanded zoom on jump" 's/1,33,0,1,70/1,33,0,1,100/'
reject_changed_observation scopeResume "counting a replayed iteration twice" 's/5,2,3,0,0/5,3,3,0,0/'
reject_changed_observation scopeResume "showing a stale spinner on disconnect" 's/3,1,0,1,0/3,1,2,1,0/'
reject_changed_observation scopeLate "losing the active parent on late attachment" 's/33,2,1,1/33,2,0,1/'
reject_changed_observation scopeNavigation "using the wrong zoom step" 's/115,230,120,60/125,250,120,60/'
reject_changed_observation scopeNavigation "changing magnification on recenter" 's/115,230,0,0/100,200,0,0/'
reject_changed_observation scopeNavigation "resetting position with zoom" 's/100,200,103,51/100,200,0,0/'
reject_changed_observation scopeNavigation "restoring the old 60 percent zoom floor" 's/\[10,20,0,0\]/[60,120,0,0]/'
reject_changed_observation scopeNavigation "exceeding the zoom ceiling" 's/1000,2000,0,0/1100,2200,0,0/'
reject_changed_observation scopeCatalog "opening twice on held window lease" 's/2,2/2,1/'
reject_changed_observation scopeCatalog "accepting a redirected window lease" 's/3,0/3,1/'
reject_changed_observation scopeCatalog "changing the newest saved session" 's/4,3,9,1,1/4,3,8,1,1/'
reject_changed_observation scopeCatalog "exceeding the local session cap" 's/5,100/5,101/'
reject_changed_observation scopeEdges "linking a child as a control successor" 's/1,8,7,2/1,8,7,1/'
reject_changed_observation scopeEdges "routing the continuation from the child" 's/1,9,7,1/1,9,8,1/'
reject_changed_observation scopeEdges "linking a repeated probe to the earlier call" 's/2,26,25,2/2,26,7,2/'
reject_changed_observation scopeEdges "losing the edge to the failed send" 's/2,31,30,1/2,31,0,0/'
reject_changed_observation scopeDispatch "showing a nested visit as its caller" 's/1,14,8,32,1,0/1,14,7,7,1,0/'
reject_changed_observation scopeDispatch "claiming a return before the child finishes" 's/1,15,8,32,2,0/1,15,7,7,2,0/'
reject_changed_observation scopeDispatch "moving an activation between runs" 's/2,61,31,12,1,0/1,61,31,12,1,0/'
reject_changed_observation scopeDispatch "reporting a failed send as returned" 's/2,62,31,12,3,0/2,62,31,12,2,0/'
reject_changed_observation policyReplay "dropping a pinned user prompt" 's/1,0,1,1/0,0,1,1/'
reject_changed_observation coreReplay "dropping a pinned requirement in Core" 's/1,0,0,1,1/0,0,0,1,1/'
reject_changed_observation coreEdges "hiding a failed Cargo command without new evidence" 's/4,0,3,0/4,3,3,0/'
reject_changed_observation cacheChoices "rewriting a prefix on a price tie" 's/0,1,0,0/0,1,1,0/'
reject_changed_observation cacheWire "discarding a discounted prefix" 's/1,0,1/0,1,0/'
reject_changed_observation checkpointReplay "an expired prefix credited as a cache hit" 's/0,256,0,0,0,640/0,256,0,384,0,640/'
reject_changed_observation checkpointReplay "a price tie triggering a checkpoint" 's/16,16,0/16,16,1/'
reject_changed_observation adaptiveReplay "missing telemetry triggering economic reset" 's/0,1,0,1,2,2/0,1,1,1,2,2/'
reject_changed_observation adaptiveReplay "crediting hindsight to the online controller" 's/1,0,28,26/1,0,26,26/'
reject_changed_observation continuationReplay "rounding away fractional continuation savings" 's/2,7,36,34,1/2,7,36,34,0/'
reject_changed_observation continuationReplay "learning a duration from an interrupted attempt" 's/5,10,60,70,0/6,12,72,84,0/'
reject_changed_observation riskReplay "accepting a risk-adjusted tie" 's/1,1,0,0/1,1,1,0/'
reject_changed_observation nativePolicies "dropping fresh tool evidence in checkpoint mode" 's/1,0,1,1/1,0,1,0/'
reject_changed_observation trajectoryEvidence "counting missing telemetry as accounted" 's/1,1,0,1/1,1,1,1/'
reject_changed_observation coordinatorDecisions "passing an ungraded ACP completion" 's/1,1,0,0,0,1/1,1,1,0,0,0/'
reject_changed_observation trialCustody "accepting a different job" 's/0,1,1,2,60,1,/0,1,1,2,60,0,/'
reject_changed_observation trialCustody "confusing a rehearsal with live execution" 's/1,1,1,2,60,1,1,/1,1,1,2,60,1,0,/'
reject_changed_observation trialCustody "omitting the final charge" 's/0,1,1,2,60,1,1,1,1,1,1,2,14,14,2,2,/0,1,1,2,60,1,1,1,1,1,1,2,14,14,2,1,/'
reject_changed_observation trialCustody "scoring a failed probe as passing" 's/1,1,1,2,60,1,1,1,1,1,1,2,14,14,/1,1,1,2,60,1,1,1,1,1,1,2,14,13,/'
reject_changed_observation trialCustody "losing the economic projection" 's/2,1,1,2,60,1,1,1,1,1,1,2,14,14,2,2,1,1,1,/2,1,1,2,60,1,1,1,1,1,1,2,14,14,2,2,1,1,0,/'
reject_changed_observation trialCustody "forgetting the second cached reading" 's/3,1,1,2,60,1,1,1,1,1,1,2,14,14,2,2,1,1,1,1,1,6000,1024,/3,1,1,2,60,1,1,1,1,1,1,2,14,14,2,2,1,1,1,1,1,6000,0,/'
reject_changed_observation trialCustody "ending a limited exchange normally" 's/0,1,1,1,60,1,1,2,/0,1,1,1,60,1,1,1,/'
reject_changed_observation trialCustody "passing the interrupted exchange" 's/1,1,1,1,60,1,1,2,0,0,2,/1,1,1,1,60,1,1,2,0,0,1,/'
reject_changed_observation trialCustody "grading an interrupted candidate" 's/2,1,1,1,60,1,1,2,0,0,2,0,/2,1,1,1,60,1,1,2,0,0,2,2,/'
reject_changed_observation trialCustody "discarding the retained repair" 's/3,1,1,1,60,1,1,2,0,0,2,0,0,0,1,1,1,1,1,1,1,3000,0,0,30,0,1,1\]/3,1,1,1,60,1,1,2,0,0,2,0,0,0,1,1,1,1,1,1,1,3000,0,0,30,0,1,0]/'
reject_changed_observation trialCustody "publishing a different limited measurement" 's/0,1,1,1,60,1,1,2,0,0,2,0,0,0,1,1,1,1,0,1,1,3000,0,0,30,0,1,/0,1,1,1,60,1,1,2,0,0,2,0,0,0,1,1,1,1,0,1,1,3000,0,0,30,0,0,/'
reject_changed_observation trialCustody "reusing a trial session" 's/4,8,/4,7,/'
reject_changed_observation trialCustody "reusing an occupied batch" 's/4,8,1,/4,8,0,/'
reject_changed_observation trialCustody "losing a changed journal" 's/4,8,1,1,1,/4,8,1,1,0,/'
reject_changed_observation trialCustody "removing an unrelated file" 's/4,8,1,1,1,1,1,/4,8,1,1,1,1,0,/'
reject_changed_observation trialCustody "losing the saved submission" 's/4,8,1,1,1,1,1,1,1,/4,8,1,1,1,1,1,1,0,/'
reject_changed_observation trialCustody "deleting before verified publication" 's/4,8,1,1,1,1,1,1,1,1,/4,8,1,1,1,1,1,1,1,0,/'
reject_changed_observation trialCustody "confusing interruption with incomplete records" 's/4,8,1,1,1,1,1,1,1,1,1,1,/4,8,1,1,1,1,1,1,1,1,1,0,/'
reject_changed_observation trialCustody "pooling unequal profiles" 's/4,8,1,1,1,1,1,1,1,1,1,1,1,/4,8,1,1,1,1,1,1,1,1,1,1,0,/'
reject_changed_observation trialCustody "dispatching a planned trial" 's/4,8,1,1,1,1,1,1,1,1,1,1,1,1,/4,8,1,1,1,1,1,1,1,1,1,1,1,0,/'
reject_changed_observation trialCustody "ignoring a task-specific turn bound" 's/4,8,1,1,1,1,1,1,1,1,1,1,1,1,1\]/4,8,1,1,1,1,1,1,1,1,1,1,1,1,0]/'
reject_changed_observation liveRoutes "substituting an API key for missing Codex authorization" 's/1,1,1,0,1,0/1,1,1,0,1,1/'
reject_changed_observation cleanupDecisions "cleaning up before journal persistence" 's/1,1,1,1,0,0/1,1,1,1,0,1/'
reject_changed_observation taskAdmission "admitting a planned task for execution" 's/0,1,1,1,0/0,1,1,1,1/'
reject_changed_observation schedulerRepair "a stale lease finishing a reissued job" 's/42\],\[\],\[8,4/42],[41],[8,4/'
reject_changed_observation configMigration "letting stale seconds override modern milliseconds" 's/25,3,1,300/4000,3,1,300/'
reject_changed_observation milestoneBudget "renewing the full turn limit at each milestone" 's/70,5,14/70,5,70/'
reject_changed_observation milestoneGrades "ignoring the failed bridge checkpoint" 's/1,0,1,1,0/1,0,1,1,1/'
reject_changed_observation paretoFront "putting a failed repair on the Pareto frontier" 's/22,1,0,0/22,1,0,1/'
reject_changed_observation sigilFrames "a repeated child frame on the second turn" 's/10,10,12,0,0/3,3,5,0,0/'
reject_changed_observation sigilFrames "a summary send before a blocked later chunk" 's/0,0,0,0,1,2,3,11/0,1,0,0,1,2,3,11/'
reject_changed_observation sigilFrames "discarding an invalid summary receipt" 's/0,2,2,0,1,2,3/0,2,1,0,1,2,3/'
reject_changed_observation sigilFull "a default Full call lost after a cutoff" 's/0,6,0,6,0,6/0,5,0,6,0,6/'
reject_changed_observation sigilFull "Sigil skipping Full cost recheck" 's/0,1,0,1,0,1,1,1/0,1,0,1,0,1,1,0/'
reject_changed_observation sigilLoopback "a resumed request missing the prior exchange" 's/0,1,2,3,4/0,1,2,1,4/'
reject_changed_observation sigilLoopback "an unaccounted completed refusal" 's/3,1,1,1,1/3,1,0,1,1/'
reject_changed_observation sigilLoopback "a fabricated receipt after interrupted transport" 's/5,1,0,1,1/5,1,1,1,1/'
reject_changed_observation sigilLoopback "a dropped receipt after a reported failure" 's/5,1,1,1,1/5,1,0,1,1/'
reject_changed_observation sigilLoopback "a fabricated graph reply after a reported failure" 's/5,1,1,1,1/5,1,1,1,2/'
reject_changed_observation sigilRecovery "a summary sent before checking a pending later chunk" 's/0,1,0,0,0,1,0,1,1,2,3,11/0,1,1,0,0,1,0,1,1,2,3,11/'
reject_changed_observation sigilRecovery "a second forced replacement before decode" 's/1,2,1,1,1,0,1,1/1,2,2,2,2,0,1,1/'
reject_changed_observation sigilRecovery "a main request after reaching the summary cap" 's/3,0,1,1,1,0,0,1/3,1,1,1,1,0,0,1/'
reject_changed_observation sigilRecovery "a summary charge that omits the cache discount" 's/4,9,10,1,89/4,9,10,1,97/'
reject_changed_observation sigilTools "launching an incomplete cutoff call" 's/0,2,2,2,1,1,0,1,4/0,2,2,2,2,2,0,1,2/'
reject_changed_observation sigilTools "launching part of a duplicate batch" 's/1,1,1,0,0,0,0/1,1,1,1,1,1,0/'
reject_changed_observation sigilTools "replaying an interrupted tool after restart" 's/0,2,2,1,1,2,1,1,7/0,2,2,2,2,3,1,1,1/'
reject_changed_observation sigilRepair "a new model turn for a reasoning resend" 's/0,3,2,2,1,0,0,0,1/0,3,2,3,1,0,0,0,1/'
reject_changed_observation sigilRepair "stripping an image instead of restoring accepted history" 's/0,3,2,3,0,1,0,0,1/0,3,2,3,0,0,1,0,1/'
reject_changed_observation sigilRepair "discarding malformed response usage" 's/1,2,2,2,0,0,0,0,1/1,2,1,2,0,0,0,0,1/'
reject_changed_observation sigilProjection "sending after a pinned projection failure" 's/\[0,0,0,0,0,0\]/[1,1,0,0,0,0]/'
reject_changed_observation sigilProjection "restoring original evidence twice" 's/\[3,3,0,1,1,0\]/[3,3,0,2,2,0]/'
reject_changed_observation sigilProjection "summarizing despite a fitting projection" 's/\[1,1,0,0,0,0\]/[1,1,1,0,0,0]/'
reject_changed_observation sigilTools "inferring no physical effect from a missing exit code" 's/4,1,1,1,0,1,0,9,7/4,1,1,1,0,0,0,9,7/'
reject_changed_observation sigilProjection "forcing a summary after a pinned provider overflow" 's/\[1,0,0,0,0,0\]/[1,0,1,0,0,0]/'
reject_changed_observation sigilSteered "a missing acknowledged input after refusal" 's/2,3,1,1,2,3,4,3,6/2,3,1,1,2,3,4,6/'
reject_changed_observation sigilSteered "billing a split continuation twice on resume" 's/3,4,1,1,2,3,4,5,3,6/3,5,1,1,2,3,4,5,3,6/'
reject_changed_observation sigilManualSession "falling back to native manual compaction" 's/2,1,2,4,1,1,2/0,0,2,4,1,1,2/'
reject_changed_observation sigilManualSession "sending a summary with an unenforceable cap" 's/2,1,1,3,0,2,2/2,1,2,4,1,1,2/'
reject_changed_observation sigilManualSession "submitting a manual command as a user prompt" 's/2,1,2,4,1,1,2/2,1,2,4,1,1,3/'
reject_changed_observation sigilManual "dropping the original ambiguous submission after explicit retry" 's/2,1,1,2,1/2,1,0,2,1/'
reject_changed_observation sigilManual "bypassing admission for an explicit retry" 's/1,0,1,2,0/2,1,1,2,1/'
reject_changed_observation sigilCheckpoint "trusting a measurement for a stale prefix" 's/1,1,1,1,2,3,4,5,6,7,8,4,9,10/0,0,0,1/'
reject_changed_observation sigilCheckpoint "ignoring a matching usage checkpoint" 's/0,0,0,1/1,1,1,1,2,3,4,5,6,7,8,4,9,10/'
reject_changed_observation sigilProjection "archiving pinned evidence without a summary" 's/\[0,0,0,0,0,0\]/[0,0,0,0,0,1]/'
reject_changed_observation sigilQueue "omitting deferred delivery after a final answer" 's/2,3,2,1,1,2/2,3,2,0,0,2/'
reject_changed_observation sigilQueue "spending another turn for a queued message past the limit" 's/1,2,2,0,0,1,4/2,3,2,1,1,2/'
reject_changed_observation sigilQueue "losing the note at the turn limit" 's/1,2,2,0,0,1,4/1,2,2,0,0,1/'
reject_changed_observation sigilQueue "draining a cutoff at the final answer site" 's/2,3,2,1,0,2/2,3,2,1,1,2/'
reject_changed_observation sigilDisconnect "settling an abandoned socket continuation" 's/1,2,2,0,3,1,2/1,2,3,2,3,1,2/'
reject_changed_observation sigilDisconnect "reordering the restored queue after disconnect" 's/3,4,3/3,3,4/'
reject_changed_observation sigilBilling "turning unresolved usage into a complete receipt" 's/1,1,1,2,2,1,1,0,0,1,0/1,1,1,2,2,1,0,0,0,1,1/'
reject_changed_observation sigilBilling "posting the recovered outbox twice" 's/1,2,1,3,3,1,0,0,0,1,1/1,2,2,4,3,1,0,0,0,1,1/'
reject_changed_observation sigilBilling "resending a summary after a journal interruption" 's/1,1,1,2,2,1,0,0,0,1,1/2,1,1,2,2,1,0,0,0,1,1/'
reject_changed_observation sigilReplacement "archiving the same replacement twice" 's/1,3,1,3,3,1,0,1,1,1/1,3,1,3,3,2,0,1,1,1/'
reject_changed_observation sigilReplacement "retaining a stale checkpoint on first reopen" 's/1,2,1,2,2,1,0,1,1,1/1,2,1,2,2,1,1,1,1,1/'
reject_changed_observation sigilLease "masking a busy task as a generic failure" 's/2,1,0,0,1,2,3/1,0,0,0,1,2,3/'
reject_changed_observation sigilLease "a contender changing the owner's files" 's/2,1,0,0,1,2,3/2,1,1,0,1,2,3/'
reject_changed_observation sigilLease "a rejected contender sending a request" 's/2,1,0,0,1,2,3/2,1,0,1,1,2,3/'
reject_changed_observation sigilLease "dropping the owner's answer on resume" 's/2,1,0,0,1,2,3/2,1,0,0,1,2,2/'
reject_changed_observation sigilOverhead "skipping the nested measure visit" 's/0,1,20,1,0/0,1,19,1,0/'
reject_changed_observation sigilOverhead "counting exhaustion as a new request" 's/2,2,36,2,0/2,3,36,3,0/'
reject_changed_observation sigilOverhead "submitting a summary during a below-threshold probe" 's/0,6,106,6,0/0,6,106,6,1/'
reject_changed_observation sigilClock "polling before 60 seconds of silence" 's/0,1,0,2,0,0,1/0,1,2,0,0,0,1/'
reject_changed_observation sigilClock "retaining the prior reminder budget across queued delivery" 's/0,1,0,2,0,0,1/0,1,0,2,0,0,3/'
reject_changed_observation sigilClock "reusing the old deadline after queued delivery" 's/0,1,0,2,0,0,1/0,1,0,2,0,1,0/'
reject_changed_observation sigilJoint "treating acknowledged steering as delivered without continuation" 's/6,6,6,5,0,3,0/6,6,6,5,2,1,0/'
reject_changed_observation sigilJoint "ignoring ordinary queued delivery when polling progress" 's/7,7,7,6,0,3,1,0,0,0,0,0,0,1/7,7,7,6,0,3,1,0,0,0,0,0,1,1/'
reject_changed_observation sigilJoint "missing a posting for a continued tool response" 's/7,7,8,6,2,1,1/7,7,7,6,2,1,1/'
reject_changed_observation sigilJoint "counting a continuation as a second progress poll" 's/7,7,8,6,2,1,1/8,7,8,6,2,1,1/'
reject_changed_observation sigilJoint "losing a second reminder after unacknowledged notes" 's/12,12,12,11,0,3,2/12,12,12,11,0,3,1/'
reject_changed_observation sigilProtocol "using Chat instead of the configured Responses route" 's/3,1,1,0,0/3,0,0,1,1/'
reject_changed_observation sigilProtocol "admitting a gateway as a direct route" 's/7,1,1,0,0/7,0,0,1,1/'
reject_changed_observation sigilWire "counting Chat cache hits twice" 's/0,0,2,2,80,8/0,0,2,2,88,8/'
reject_changed_observation sigilWire "ignoring Anthropic cache creation" 's/1,0,2,2,80,8,4/1,0,2,2,76,8,0/'
reject_changed_observation sigilWire "accepting a refused Chat reply" 's/0,2,1,1,40,8,0,2,1,2/0,2,1,1,40,8,0,2,1,0/'
reject_changed_observation sigilWire "dropping usage on an invalid Messages response" 's/1,3,1,1,40,8/1,3,1,0,0,0/'
reject_changed_observation sigilWireStreams "losing the final streamed Chat usage" 's/0,1,2,2,80,8/0,1,2,1,40,8/'
reject_changed_observation sigilWireStreams "offering tools after a streamed Messages resume" 's/80,8,4,4,2,1,0/80,8,4,4,2,1,1/'
reject_changed_observation sigilWireSummaries "publishing a refused Chat summary" 's/1,0,1,0,1,0,2,1,2,71/1,0,1,0,1,1,2,1,2,71/'
reject_changed_observation sigilWireSummaries "running a main Messages request after an unpriced summary" 's/2,1,1,0,1,0,3,1,2,71/2,1,1,1,1,0,3,1,2,71/'
reject_changed_observation sigilTtyCap "executing the second reserved tool on cancellation" 's/1,1,1,1,0,0,1/1,2,2,1,1,0,1/'
reject_changed_observation sigilTtyCap "admitting a restart at the spent cap" 's/1,1,1,1,0,0,1/1,1,1,1,0,1,1/'
reject_changed_observation sigilTtyCap "losing the unlaunched output slot" 's/0,0,2,2,8,2/0,0,1,2,8,2/'
reject_changed_observation sigilSteerBudget "charging a continuation as a new create" 's/0,2,3,1,1,0/0,3,3,1,1,0/'
reject_changed_observation sigilSteerBudget "sending a queued note after reaching the cap" 's/2,1,1,0,0,1,1,1/2,2,2,0,1,0,1,0/'
reject_changed_observation sigilSteerBudget "enabling live steering with a spending limit" 's/3,2,2,0,1,0/3,2,2,1,0,0/'
reject_changed_observation sigilTask "replacing the headless result on a follow-up" 's/2,2,8,1,1,1/2,2,8,1,1,0/'
reject_changed_observation sigilTask "carrying Sigil into an unselected task restart" 's/2,3,8,1,1,1/3,3,8,1,1,1/'
reject_changed_observation sigilTask "duplicating task.md during restart" 's/1,2,1,1,0,0/1,2,2,1,0,0/'
reject_changed_observation sigilTaskLease "allowing a busy task contender to write" 's/2,1,2,1,0/2,0,2,1,0/'
reject_changed_observation sigilTaskLease "publishing a competing message after a kill" 's/2,1,2,1,0/2,1,2,1,1/'
reject_changed_observation sigilTaskLease "double billing an interrupted task" 's/1,8,1,1/2,16,1,1/'
reject_changed_observation sigilTaskAdmission "combining a task graph with Bash" 's/2,2,0,0,0/2,0,0,1,1/'
reject_changed_observation sigilTaskAdmission "using a non-Responses task route" 's/7,1,1,0,0/7,0,0,1,1/'
reject_changed_observation sigilTaskStops "turning a controlled task cap into an error" 's/0,1,0,1,0,0,1/0,1,1,0,0,0,1/'
reject_changed_observation sigilTaskStops "executing unsolicited Bash in a marked task" 's/1,1,1,0,0,0,1/1,1,1,0,1,1,1/'
reject_changed_observation sigilTaskSpending "resetting the task budget on restart" 's/0,1,2,0,2,1,1,1,1,8/0,0,2,1,3,2,1,1,1,8/'
reject_changed_observation sigilTaskSpending "retrying a task with unknown usage" 's/2,2,1,0,1,1,0,0,0,0/0,2,2,0,2,1,0,0,0,0/'
reject_changed_observation sigilTaskSpending "treating measured unpriced task usage as free" 's/0,2,1,0,1,1,0,1,1,8/0,0,1,1,2,2,1,1,1,8/'
reject_changed_observation sigilTty "offering Bash while the terminal menu is off" 's/1,1,0,1,1,0,1/1,1,1,1,1,0,1/'
reject_changed_observation sigilTty "sending a private terminal command to the model" 's/1,1,0,1,1,0,1/1,1,0,1,1,1,1/'
reject_changed_observation sigilTty "saving a temporary Sigil tool grant" 's/8,3,1,0/8,3,1,1/'
reject_changed_observation sigilTtyCancel "relaunching the interrupted terminal tool" 's/1,1,1,1,1,1,0,0/1,1,2,2,2,1,0,0/'
reject_changed_observation sigilTtyCancel "sending a restored terminal draft" 's/0,0,2,8,2/0,1,3,8,2/'
reject_changed_observation sigilTtyCancel "duplicating the settled cancellation posting" 's/0,0,2,8,2/0,0,3,16,2/'
reject_changed_observation sigilTtyAdmission "granting an interactive agent to a pipe" 's/0,1,0,0/0,0,1,1/'
reject_changed_observation sigilTtyAdmission "granting terminal tools without consent" 's/16,1,0,0/16,0,1,1/'
reject_changed_observation sigilTtySwitch "carrying a terminal grant into a fork" 's/1,1,1,0,0,1,1/1,1,1,1,1,1,1/'
reject_changed_observation sigilTtySwitch "erasing a native grant during a Sigil reload" 's/2,1,1,0,0,1,1/2,1,1,0,0,0,0/'
reject_changed_observation sigilTtyMoved "running a foreground command after workspace replacement" 's/1,0,0,0,1,1/1,0,0,1,1,1/'
reject_changed_observation sigilTtyMoved "running a model command after workspace replacement" 's/1,0,0,0,1,1/1,1,1,0,1,1/'
reject_changed_observation sigilTtyMoved "retaining terminal access across a changed connection" 's/1,1,0,0,0,1,1/1,1,1,1,1,1,1/'
reject_changed_observation sigilTtyCompact "advertising a terminal tool during summarization" 's/1,1,0,0,1,3/1,1,1,0,1,3/'
reject_changed_observation sigilTtyCompact "revoking the parent grant after a summary" 's/1,1,0,0,1,3/1,1,0,0,0,3/'
reject_changed_observation sigilEditorReset "keeping an interrupted editor broker" 's/1,1,1,1,5,5,3/1,2,1,0,5,5,3/'
reject_changed_observation sigilEditorReset "rejecting the first prompt after cancellation" 's/1,1,1,1,5,5,3/1,0,1,0,3,3,2/'
reject_changed_observation sigilEditor "cancelling both editor prompts" 's/2,2,1,2,1,3,16/2,2,2,1,1,3,16/'
reject_changed_observation sigilEditor "relaunching a cancelled editor command on replay" 's/2,2,1,1,1,1/2,2,2,2,1,1/'
reject_changed_observation sigilEditor "losing the second editor cache posting" 's/1,3,16/1,3,8/'
reject_changed_observation sigilEditorMcp "losing the live MCP worker between prompts" 's/1,2,1,1,6/1,1,1,1,6/'
reject_changed_observation sigilEditorMcp "retaining the previous MCP worker on restart" 's/1,2,1,1,6/1,2,3,1,6/'
reject_changed_observation sigilEditorMcp "sharing a busy editor lease" 's/1,2,1,1,6/1,2,1,0,6/'
reject_changed_observation sigilEditorSelection "accepting unauthorized editor Bash" 's/0,1,0/0,0,1/'
reject_changed_observation sigilEditorSelection "accepting editor registrations with only Bash consent" 's/9,1,0/9,0,1/'
reject_changed_observation sigilEditorReopen "replaying private history before binding admission" 's/1,1,1,0,2/1,1,1,2,2/'
reject_changed_observation sigilEditorReopen "restoring a saved Bash grant on editor reload" 's/2,0,1,2/2,1,1,2/'
reject_changed_observation sigilEditorChanged "writing in a substituted editor directory" 's/0,1,1,0,0,1,1/0,1,1,1,1,1,1/'
reject_changed_observation sigilEditorChanged "accepting a different live editor broker" 's/1,1,1,0,0,1,1/1,0,0,1,1,1,1/'
reject_changed_observation sigilEditorChanged "dropping a decoded posting after binding loss" 's/1,1,1,0,0,1,1/1,1,1,0,0,0,1/'
reject_changed_observation sigilEditorHook "running an editor command after hook refusal" 's/1,1,1,0,1,2,1/1,1,0,1,1,2,1/'
reject_changed_observation sigilAgentAdmission "launching a workspace without explicit shell consent" 's/0,1,0,0/0,0,1,1/'
reject_changed_observation sigilAgentAdmission "accepting an unreviewed workspace program" 's/2,1,0,0/2,0,1,1/'
reject_changed_observation sigilAgentAdmission "inheriting a workspace grant on continue" 's/3,1,0,0/3,0,1,1/'
reject_changed_observation sigilMoved "launching in a replaced workspace" 's/1,0,0,1,1/1,1,1,1,1/'
reject_changed_observation sigilMoved "dropping completed usage on grant loss" 's/1,0,0,1,1/1,0,0,0,1/'
reject_changed_observation sigilWorkspace "running an unknown command in a mixed batch" 's/0,2,3,3,2,1,2/0,2,3,3,3,1,2/'
reject_changed_observation sigilWorkspace "launching an incomplete workspace write" 's/0,2,1,1,0,0,2/0,2,1,1,1,1,2/'
reject_changed_observation sigilWorkspace "advertising the tool after tool-free resume" 's/2,0,3,2,8/2,1,3,2,8/'
reject_changed_observation sigilWorkspace "sending a workspace request beyond the turn cap" 's/1,1,1,1,1,1,1,0,2,2,8/1,2,1,1,1,1,2,0,3,2,8/'
reject_changed_observation sigilAgentCut "relaunching the unconfirmed graph shell operation" 's/3,83,1,0,1,0,1,1,1,0,1/3,83,1,0,1,0,1,1,2,0,2/'
reject_changed_observation sigilAgentCut "duplicating the interrupted agent posting on resume" 's/6,86,1,1,1,1,0,1/6,86,1,1,1,1,0,2/'
reject_changed_observation sigilAgentCancel "executing the remaining tool after cancellation" 's/130,1,1,1,2,2,2/130,1,2,2,2,2,2/'
reject_changed_observation sigilAgentCancel "admitting the contender during a running tool" 's/130,1,1,1,2,2,2/130,0,1,1,2,2,2/'
reject_changed_observation sigilAgentClip "losing the extra character on an odd output limit" 's/10,2,5,3/10,2,6,2/'
reject_changed_observation sigilAgentDuplicate "executing the first call in a duplicate batch" 's/1,0,0,1,1/1,1,1,1,1/'
reject_changed_observation sigilAuthority "saving a grant after a blocked tools menu" 's/1,0,0,1,1,0,0,2/1,0,1,1,1,0,0,2/'
reject_changed_observation sigilAuthority "replaying history during rejected editor reload" 's/1,0,0,1,1,0,0,2/1,0,0,1,1,2,0,2/'
reject_changed_observation sigilAuthority "registering a rejected editor server" 's/1,0,0,1,1,0,0,2/1,0,0,1,1,0,1,2/'
reject_changed_observation sigilHandoff "inheriting shell authority from the interrupted native prompt" 's/1,81,0,0,0,0,1,1,0,0,0,0,0,1,0,1/1,81,0,0,0,0,1,1,0,0,0,0,0,1,1,1/'
reject_changed_observation sigilHandoff "relaunching the unconfirmed native effect at handoff" 's/3,83,1,0,1,0,1,1,1,0,1/3,83,1,0,1,0,1,1,2,0,2/'
reject_changed_observation sigilHandoff "posting the original billing identity twice on graph handoff" 's/6,86,1,1,1,1,0,1/6,86,1,1,1,1,0,2/'
reject_changed_observation sigilProgress "omitting a reminder after a visible update and five silent tools" 's/12,12,12,11,2/12,12,12,11,1/'
reject_changed_observation sigilProgress "emitting a disabled reminder" 's/6,6,6,5,0/6,6,6,5,1/'
reject_changed_observation sigilProgress "polling again on a reasoning resend" 's/6,7,6,5,1/7,7,6,5,1/'
reject_changed_observation sigilProgress "sending an extra request for a reminder past the turn cap" 's/5,5,5,5,0/5,6,5,5,1/'
reject_changed_observation sigilGrants "inheriting a shell grant in the Sigil terminal" 's/1,1\],\[0,0/1,1],[1,1/'
reject_changed_observation sigilGrants "silently revoking a saved shell grant" 's/0,0\],\[1,1/0,0],[0,0/'
reject_changed_observation sigilProvider "charging a provider retry" 's/0,2,1,0,1,1,1,8/0,2,1,0,2,1,1,8/'
reject_changed_observation sigilProvider "using a server request retry on HTTP 429" 's/0,2,0,1,1,1,1,8/0,2,1,0,1,1,1,8/'
reject_changed_observation sigilProvider "restarting a request batch after rate limiting" 's/1,3,0,2,0,1,0,0/1,4,1,2,0,1,0,0/'
reject_changed_observation sigilProvider "resetting the wait cap between server retry batches" 's/1,3,1,1,0,1,0,0/1,4,2,1,0,1,0,0/'
reject_changed_observation sigilProvider "dropping usage on a completed refusal" 's/2,1,0,0,1,1,0,8/2,1,0,0,0,1,0,0/'
reject_changed_observation sigilProvider "treating partial output as a completed answer" 's/0,2,0,0,2,1,1,8/0,1,0,0,1,1,1,8/'
reject_changed_observation sigilToolCut "equating a start event with physical execution" 's/2,82,1,0,0,0,1/2,82,1,0,1,0,1/'
reject_changed_observation sigilToolCut "trusting an uncheckpointed physical result" 's/3,83,1,0,1,0,1/3,83,1,0,1,1,0/'
reject_changed_observation sigilToolCut "losing a recorded result before tool end" 's/4,84,1,0,1,1,0/4,84,1,0,1,0,1/'
reject_changed_observation sigilToolCut "relaunching a tool after its journal end" 's/5,85,1,1,1,1,0,1,1,1,1/5,85,1,1,1,1,0,1,2,2,2/'
reject_changed_observation sigilToolCut "posting the reserved model call twice after restart" 's/6,86,1,1,1,1,0,1/6,86,1,1,1,1,0,2/'
reject_changed_observation sigilToolCut "merging a stale tool tail after transcript commit" 's/7,87,1,1,1,1,0,1,1,1,1,1,1,0/7,87,1,1,1,1,0,1,1,1,1,1,1,1/'
reject_changed_observation sigilHistory "charging a repeated reasoning rejection" 's/1,4,3,2,1,0,0,1,1,0/1,4,3,3,1,0,0,1,1,0/'
reject_changed_observation sigilHistory "consuming another turn on a reasoning resend" 's/0,4,3,3,1,0,0,1,1,1/0,4,4,3,1,0,0,1,1,1/'
reject_changed_observation sigilHistory "dropping the previous answer on rollback" 's/0,4,4,3,0,1,0,1,1,1/0,4,4,3,0,1,0,0,1,1/'
reject_changed_observation sigilHistory "sending a stripped attachment beyond the turn cap" 's/2,3,3,2,0,0,1,0,1,0/0,4,4,3,0,0,1,0,1,1/'
reject_changed_observation sigilDeferred "sending a queued prompt at the spending limit" 's/1,1,1,1,0/2,2,2,0,1/'
reject_changed_observation sigilSpending "retrying a blank after reaching the spending limit" 's/1,1,1,0,1,1,1,1,1,8/0,1,2,0,2,1,1,1,1,8/'
reject_changed_observation sigilSpending "resetting the spending limit on prompt restart" 's/0,1,2,0,2,1,1,1,1,8/0,0,2,1,3,2,1,1,1,8/'
reject_changed_observation sigilSpending "treating an unpriced receipt as free" 's/0,2,1,0,1,1,0,1,1,8/0,0,1,1,2,2,1,1,1,8/'
reject_changed_observation sigilSpending "turning absent cache telemetry into measured zero" 's/0,2,1,0,1,1,0,0,0,0/0,2,1,0,1,1,0,0,1,0/'
reject_changed_observation sigilAdmission "starting a session with an unreviewed graph" 's/1,0,0/0,1,1/'
reject_changed_observation sigilPrint "falling back to native print mode" 's/0,3,3,1/0,3,3,0/'
reject_changed_observation sigilPrint "charging an exhausted print turn" 's/2,2,2,1/2,2,3,1/'
reject_changed_observation sigilTerminal "submitting a recovered draft after restart" 's/2,1,1,1,1,2,2,1,1,0/2,1,1,1,1,2,2,1,1,1/'
reject_changed_observation sigilTerminal "losing partial output on terminal restart" 's/2,1,1,1,1,2,2,1/2,1,0,1,1,2,2,1/'
reject_changed_observation sigilTerminal "publishing an interrupted graph as successful" 's/2,1,1,1,1,2,2,1/2,1,1,1,1,2,2,2/'
reject_changed_observation sigilAcp "cancelling the wrong editor session" 's/3,1,1,1,1,1,1,1,1,3,2/3,1,0,1,1,1,1,1,1,3,2/'
reject_changed_observation sigilAcp "duplicating a partial on editor replay" 's/3,1,1,1,1,1,1,1,1,3,2/3,1,1,2,1,1,1,1,1,3,2/'
reject_changed_observation sigilAcp "moving a receipt between editor sessions" 's/3,1,1,1,1,1,1,1,1,3,2/3,1,1,1,1,1,1,2,0,3,2/'
reject_changed_observation sigilPublishCut "inventing a result at process exit" 's/86,1,2,0,2,3,1,2,1,4/86,1,2,1,2,3,1,2,1,4/'
reject_changed_observation sigilPublishCut "resending an already committed answer" 's/86,1,2,0,2,3,1,2,1,4/86,1,2,0,3,3,2,3,1,4/'
reject_changed_observation sigilPublishCut "republishing a result on reopen" 's/86,1,2,0,2,3,1,2,1,4/86,1,2,0,2,3,1,2,2,4/'
reject_changed_observation sigilPublication "publishing a terminal result from a saved answer" 's/1,1,0/1,1,1/'
reject_changed_observation sigilTools "settling a failed prefix checkpoint before reopen" 's/0,2,2,1,1,2,1,1,7,1,0/0,2,2,1,1,2,1,1,7,1,1/'
reject_changed_observation sigilIntent "posting a debit for an unsent summary" 's/0,0,0,0,0,0/0,0,1,1,0,1/'
reject_changed_observation sigilIntent "forgetting an older uncertain submission" 's/1,0,0,1,1,0/1,0,0,0,0,0/'
reject_changed_observation sigilStorage "discarding the original transcript after a failed archive" 's/0,1,1,1,1,0,1,0,1/0,1,1,1,1,0,1,0,0/'
reject_changed_observation sigilStorage "masking forced archive failure as context full" 's/1,1,1,1,0,0,1,0,1/0,1,1,1,0,0,1,0,1/'
reject_changed_observation sigilStorage "erasing the settled summary receipt after archive failure" 's/1,1,1,1,0,0,1,0,1/1,1,1,0,0,0,1,0,1/'
reject_changed_observation sigilGraph "a Sigil edge bypassing Ask" 's/3,1,4,0/3,1,5,0/'
reject_changed_observation sigilReplay "a fourth scripted call after three blanks" 's/1,3,1,2,3,4/1,4,1,2,3,4/'
reject_changed_observation sigilReplay "Sigil reporting success after three blanks" 's/1,3,1,2,3,4/0,3,1,2,3,4/'
reject_changed_observation workPlanner "omitting the paid merge from a four-worker wave" 's/4,1,188,15,300/4,1,160,15,300/'
reject_changed_observation harborLocal "invoking before setup" 's/\[0,2,2,/[0,2,1,/'
reject_changed_observation harborLocal "reserving setup after the first await" 's/\[0,3,0,1,/[0,3,0,0,/'
reject_changed_observation harborLocal "allowing concurrent setup" 's/\[0,4,3,/[0,4,1,/'
reject_changed_observation harborLocal "allowing premature upload" 's/\[0,5,2,/[0,5,1,/'
reject_changed_observation harborLocal "confusing identity with environment equality" 's/\[0,7,4,/[0,7,1,/'
reject_changed_observation harborLocal "spending the run on foreign rejection" 's/\[0,7,4,1,1,1,/[0,7,4,1,1,0,/'
reject_changed_observation harborLocal "keeping authority throughout task upload" 's/\[0,8,0,1,1,0,/[0,8,0,1,1,1,/'
reject_changed_observation harborLocal "reentering during upload" 's/\[0,9,4,/[0,9,1,/'
reject_changed_observation harborLocal "billing a zero turn task" 's/\[0,10,1,1,1,0,3,1,1,1,1,1,2,1,/[0,10,1,1,1,0,3,1,1,1,1,1,2,2,/'
reject_changed_observation harborLocal "treating invalid configuration as a controlled stop" 's/\[1,10,7,1,1,0,3,1,1,1,2,1,4,/[1,10,7,1,1,0,3,1,1,1,2,1,2,/'
reject_changed_observation harborLocal "publishing after failed staging" 's/\[2,6,6,1,0,/[2,6,6,1,1,/'
reject_changed_observation harborLocal "executing an unuploaded task" 's/\[3,10,6,1,1,0,3,1,1,0,0,/[3,10,6,1,1,0,3,1,1,0,1,/'
reject_changed_observation harborLocal "refunding a failed upload" 's/\[3,11,4,/[3,11,1,/'
reject_changed_observation harborLocal "reusing setup after missing binary" 's/\[4,12,3,/[4,12,1,/'
reject_changed_observation harborLocalLoopback "dropping the uploaded template" 's/\[5,6,1,1,1,1,3,/[5,6,1,1,1,1,2,/'
reject_changed_observation harborLocalLoopback "losing task logs" 's/\[5,10,1,1,1,0,3,1,1,1,1,1,/[5,10,1,1,1,0,3,1,1,1,1,0,/'
reject_changed_observation harborLocalLoopback "dropping the final debit" 's/\[5,10,1,1,1,0,3,1,1,1,1,1,1,3,/[5,10,1,1,1,0,3,1,1,1,1,1,1,2,/'
reject_changed_observation harborLocalLoopback "replaying a completed task" 's/\[5,11,4,/[5,11,1,/'
reject_changed_observation harborLocalLoopback "reporting turn cutoff as success" 's/\[6,10,1,1,1,0,3,1,1,1,1,1,2,/[6,10,1,1,1,0,3,1,1,1,1,1,1,/'
reject_changed_observation harborLocalLoopback "losing the edit on a turn stop" 's/\[6,10,1,1,1,0,3,1,1,1,1,1,2,2,2,1\]/[6,10,1,1,1,0,3,1,1,1,1,1,2,2,2,0]/'
reject_changed_observation harborLocalLoopback "dispatching beyond the spending stop" 's/\[7,10,1,1,1,0,3,1,1,1,1,1,3,2,2,/[7,10,1,1,1,0,3,1,1,1,1,1,3,2,3,/'
reject_changed_observation harborLocalLoopback "misidentifying the spending guard" 's/\[7,10,1,1,1,0,3,1,1,1,1,1,3,/[7,10,1,1,1,0,3,1,1,1,1,1,2,/'
reject_changed_observation harborLocalLoopback "inventing a debit for transport failure" 's/\[8,10,7,1,1,0,3,1,1,1,2,1,4,1,/[8,10,7,1,1,0,3,1,1,1,2,1,4,2,/'
reject_changed_observation harborLocalLoopback "dropping the failed physical attempt" 's/\[8,10,7,1,1,0,3,1,1,1,2,1,4,1,2,/[8,10,7,1,1,0,3,1,1,1,2,1,4,1,1,/'
reject_changed_observation installedLocal "assuming helpers installed with CLI" 's/\[0,0,1,/[0,0,3,/'
reject_changed_observation installedLocal "denying intact path" 's/\[1,1,0,/[1,1,1,/'
reject_changed_observation installedLocal "accepting identical shadow binary" 's/\[2,1,2,/[2,1,0,/'
reject_changed_observation installedLocal "launching from empty path" 's/\[3,1,1,/[3,1,0,/'
reject_changed_observation installedLocal "losing installed version" 's/\[4,2,0,1,/[4,2,0,2,/'
reject_changed_observation installedLocal "losing help flags" 's/\[5,2,0,2,/[5,2,0,1,/'
reject_changed_observation installedLocal "opening state on mixed launch" 's/\[6,2,2,3,0\]/[6,2,2,3,1]/'
reject_changed_observation installedLocal "ignoring installed record" 's/\[7,2,1,6,/[7,2,1,4,/'
reject_changed_observation installedLocal "allowing rebuild from a moved executable" 's/\[8,2,0,4,/[8,2,0,6,/'
reject_changed_observation installedLocal "losing restored authorization" 's/\[9,2,1,6,/[9,2,1,4,/'
reject_changed_observation installedLocal "allowing a foreign bin list" 's/\[10,2,0,4,/[10,2,0,6,/'
reject_changed_observation installedLocal "using missing checkout" 's/\[11,2,1,5,/[11,2,1,6,/'
reject_changed_observation installedLocal "losing record after failed update" 's/\[12,0,1,1,1\]/[12,0,1,1,0]/'
reject_changed_observation installedLocal "accepting changed installed bytes" 's/\[13,1,3,/[13,1,0,/'
reject_changed_observation installPlan 'omitting Scope from make install' 's/\[\[1,1,1\]/[[1,1,0]/'
reject_changed_observation buildReuse "claiming local reuse with zero hits" 's/1,0,0,0,0/1,0,0,0,1/'
reject_changed_observation usageRepair "replaying the last settled payment twice" 's/524\],\[31/524],[38/'
reject_changed_observation semanticReplay "losing the shipping deadline in the core view" 's/5,0,6,0,8,0,9,0/5,0,8,0,9,0/'
reject_changed_observation markedProjection "accepting a missing context note" 's/1,0,0,0/1,1,0,0/'
reject_changed_observation releaseGate 'publishing without immutable releases' 's/\[1,0,/[1,1,/'
reject_changed_observation imageOwners 'a missing image taking the next attachment' \
    's/\[2\],\[3,3\]/[2,3],[3]/'
reject_changed_observation terminalJourney 'a different screenshot in the resumed terminal request' \
    's/\[3,0,8,1,1,0,2,1,0,1,2,1,/[3,0,8,1,1,0,2,1,0,1,2,2,/'
reject_changed_observation productRuns 'an extra execution on a denied launch' \
    's/\[4,0,1,1,2,0,5,2,1,1,/[4,0,1,1,2,0,5,2,1,2,/'
reject_changed_observation replyFaults 'a lost stream delay' 's/\[1,2,2,1,10\]/[1,2,2,1,0]/'
reject_changed_observation hookLists 'a valid hook run before a malformed entry' 's/\[1,18,0\]/[1,18,0,0]/'
reject_changed_observation launchConflicts 'a trust change during a rejected launch' 's/\[0,2,1,1\]/[0,2,0,1]/'
reject_changed_observation choicePackets 'accepting two primary choices' 's/\[0,3,0,0,2,1/[2,3,0,0,2,1/'
reject_changed_observation primaryChoice 'a command executed from another alternative' 's/1,1,0,1,35/1,1,1,2,35/'
reject_changed_observation scrollNotices 'a notice displacing the live reply' 's/1,21,30/1,20,29/'
reject_changed_observation scrollRetention 'an eviction moving the anchored note' 's/10001,9978,9988/10001,9979,9989/'
reject_changed_observation scrollAnchor 'a viewport drifting three lines as the agent writes' 's/45,21,30/45,24,33/'
reject_changed_observation ptyGeometry 'the parent terminal overriding the fixture window' 's/22,98,22,98/22,98,24,80/'
reject_changed_observation promptReload 'a stale prompt after a same-stamp edit' 's/101,32,49,32,60/101,32,48,32,60/'
reject_changed_observation promptReload 'a duplicate progress section on the second reload' 's/\[1,1,1,1\]/[1,1,2,1]/'
reject_changed_observation promptReload 'a rewritten placeholder on disk' 's/123,116,114,97,110/60,116,114,97,110/'
reject_changed_observation progressNotes 'an invisible update resetting the reminder budget' 's/1,1,1,1,1,1,2/0,1,1,1,1,1,2/'
reject_changed_observation timedNotes 'an early reminder after 59 seconds' 's/0,1,0,0,2/0,1,0,2,0/'
reject_changed_observation vimCounts 'a counted deletion removing the entire draft' \
    's/\[3,9\]/[0,9]/'
reject_changed_observation traceEdits 'a duplicate edit lost during replay' \
    's/\[\[1\],\[2\],\[1,2,2\]\]/[[],[],[1,2,2]]/'
reject_changed_observation uniqueUsage 'a repeated snapshot billed as another call' \
    's/\[1,20,1,1,1\]/[2,20,1,2,1]/'
reject_changed_observation ignoredPaths 'an ignored file overwritten during merge' \
    's/\[0,0,0,1,0\]/[0,1,1,0,0]/'
reject_changed_observation heartbeatRecovery 'an interrupted stream resetting the retry count' 's/1,2,0/1,1,0/'
reject_changed_observation shellReadiness 'advertising idle shortcuts before the shell exits' \
    's/1,0,0,0\],\[1,0,0,0/1,0,0,0],[0,0,1,1/'
reject_changed_observation heartbeatDeadlines 'a heartbeat extending the stall deadline' 's/100,1,0,0,0/100,1,150,0,0/'
reject_changed_observation retryLayers 'a second request after a zero wait budget' \
    's/\[1,1,0\]/[1,2,0]/'
reject_changed_observation folderTrust 'a refusal also revoking trust in a neighboring folder' \
    's/\[6,0,1,0,1\]/[6,0,1,0,0]/'
reject_changed_observation tls 'the changed terminal outcome' \
    's/\[\[22,1,22,1\],\[1,0\]\]/[[22,1,22,1],[0,0]]/'
reject_changed_observation launch 'the changed session selection' \
    's/\[0,1,1,1\]/[0,1,1,2]/'
reject_changed_observation drafts 'the changed clipboard recall' \
    's/0,1,1,1,0,1,1,1,0,0/0,1,1,1,0,1,1,1,0,1/'
reject_changed_observation steering 'the stale reply after disconnect' \
    's/\[5,2,1,0,0,0,0,/[5,2,1,1,0,0,0,/'
reject_changed_observation shellSelection 'a filtered sh starting a login profile' \
    's/0,1,1,1,0,1,0,0,1/0,1,1,1,0,1,1,0,1/'
reject_changed_observation manual 'an image selected by recovered shell output' \
    's/\[1,0,0,3,1,1,1,0,0,0\]/[1,0,0,3,1,1,1,1,0,0]/'
reject_changed_observation followups 'a follow-up charged to the completed turn' \
    's/\[2,0,3,2,0,1,1,1\]/[2,0,2,1,0,0,2]/'
reject_changed_observation spending 'a blocked ACP prompt saved in the transcript' \
    's/\[0,1,2,0,0,1,0,0,0,0\]/[0,1,2,0,0,1,1,0,0,0]/'
reject_changed_observation switchPrices 'old provider rates bypassing the cap' \
    's/1001000000000,0/2000000000,1/'
reject_changed_observation summaryReplay 'a second summary after overflow' \
    's/0,0,1,1,1,1,1,0/0,0,2,1,1,1,1,0/'
reject_changed_observation summaryGoalRecovery 'parking a budgeted goal before summary reconciliation' \
    's/0,1,13,1,2,1,0,1,1,13,1,2,1,0,1/0,0,13,1,2,1,0,1,1,13,1,2,1,0,1/'
reject_changed_observation summaryGoalRecovery 'assigning an uncertain summary to a paused goal' \
    's/1,0,13,0,2,1,0,1,0,13,0,2,1,0,1/1,0,13,1,2,1,0,1,0,13,0,2,1,0,1/'
reject_changed_observation summaryGoalRecovery 'losing the incomplete usage flag without a token budget' \
    's/2,0,13,1,2,1,0,1,0,13,1,2,1,0,1/2,0,13,0,2,1,0,1,0,13,1,2,1,0,1/'
reject_changed_observation summaryGoalRecovery 'charging tokens on the second summary reopen' \
    's/0,1,13,1,2,1,0,1,1,13,1,2,1,0,1/0,1,13,1,2,1,0,1,1,26,1,2,1,0,1/'
reject_changed_observation summaryGoalRecovery 'duplicating the recovered summary journal entry' \
    's/2,0,13,1,2,1,0,1,0,13,1,2,1,0,1/2,0,13,1,2,1,0,1,0,13,1,2,1,0,2/'
reject_changed_observation summaryAttempts 'changing billing identity between physical attempts' \
    's/0,1,1,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7/0,0,1,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7/'
reject_changed_observation summaryAttempts 'losing reported cost on an error reply' \
    's/0,1,1,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7/0,1,1,0,1,1,2,1,1,0,0,7,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7/'
reject_changed_observation summaryAttempts 'discarding reported summary cache reads' \
    's/0,1,1,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7/0,1,1,0,1,1,2,1,1,2,0,0,0,1,1,2,1,1,2,0,7,0,1,1,2,1,1,2,0,7/'
reject_changed_observation summaryAttempts 'treating an ambiguous summary charge as known' \
    's/1,1,1,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0/1,1,1,0,1,1,2,1,1,0,1,0,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0/'
reject_changed_observation summaryAttempts 'dropping suppression after a possible gateway charge' \
    's/1,1,1,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0/1,1,1,0,1,1,2,1,0,0,0,0,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0/'
reject_changed_observation summaryAttempts 'deleting outstanding intent before the first restart' \
    's/2,1,1,1,0,0,1,0,1,0,0,0,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0/2,1,1,0,0,0,1,0,1,0,0,0,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0/'
reject_changed_observation summaryAttempts 'skipping journal repair on a killed retry' \
    's/2,1,1,1,0,0,1,0,1,0,0,0,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0/2,1,1,1,0,0,1,0,1,0,0,0,0,1,0,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0/'
reject_changed_observation summaryAttempts 'debiting the interrupted retry on both restarts' \
    's/2,1,1,1,0,0,1,0,1,0,0,0,0,1,1,2,1,0,0,1,0,0,1,1,2,1,0,0,1,0/2,1,1,1,0,0,1,0,1,0,0,0,0,1,1,2,1,0,0,1,0,0,1,1,3,1,0,0,1,0/'
reject_changed_observation summaryAttempts 'journalizing both physical attempts as successful calls' \
    's/3,1,1,0,1,1,2,1,1,2,0,0,0,1,1,2,1,1,2,0,0,0,1,1,2,1,1,2,0,0/3,1,1,0,1,2,2,1,1,2,0,0,0,1,1,2,1,1,2,0,0,0,1,1,2,1,1,2,0,0/'
reject_changed_observation summaryAdmission 'replaying a possible gateway charge' \
    's/3,1,0,0,0,0,0/3,1,0,0,0,0,1/'
reject_changed_observation restartIsolation 'restoring lifetime pricing from the peer' 's/2,54,2,0,2,2,54,2,1,3/2,54,2,1,2,2,54,2,1,3/'
reject_changed_observation restartIsolation 'charging the peer for an uncapped restart' 's/2,54,2,0,2,2,54,2,1,3/2,54,2,0,2,3,81,3,1,5/'
reject_changed_observation restartIsolation 'reposting the recovered cent' 's/1,27,1,1,1,1,27/1,27,1,1,2,1,27/'
reject_changed_observation restartIsolation 'dropping the last denied restart snapshot' 's/3,81,3,1,5,2,54,2,0,2,3,81,3,1,5/3,81,3,1,5/'
reject_changed_observation goalHandoff 'forgetting the recovered charge on first resume' 's/0,1,1,27,1,0,0,1,27/0,1,1,27,1,0,0,1,0/'
reject_changed_observation goalHandoff 'admitting capped work on a recovered unknown cost' 's/1,4,1,27,1,0,0,1,27,1/1,4,1,27,1,0,0,2,54,2/'
reject_changed_observation goalHandoff 'losing a priced subtotal after the unpriced reply' 's/2,54,2,0,2,2,54/2,54,2,0,0,2,54/'
reject_changed_observation goalHandoff 'treating the later quote as complete lifetime pricing' 's/2,54,2,0,2,2,54,2,0,2/2,54,2,1,2,2,54,2,1,2/'
reject_changed_observation goalHandoff 'sending another capped request after a priced reply' 's/2,54,2,0,2,2,54,2,0,2/2,54,2,0,2,3,81,3,0,4/'
reject_changed_observation goalRecovery 'promoting a recorded preview to durable completion' 's/0,4,0,0,0,0,0,0,0,1,0,1,27,1/0,4,0,0,0,0,0,0,0,1,0,1,27,2/'
reject_changed_observation goalRecovery 'dropping a committed goal when the journal lags' 's/1,8,1,27,2,1,1,0,0,1,0,1,27,2/1,8,1,27,2,1,1,0,0,1,0,1,27,1/'
reject_changed_observation goalRecovery 'clearing a receipt without repairing its journal' 's/1,27,2,1,0,1,0,1,0/1,27,2,1,0,0,0,1,0/'
reject_changed_observation goalRecovery 'posting a goal charge again on second reopen' 's/1,27,1,1,0,1,1,0,1,1,1,27,1/1,27,1,1,0,1,1,0,1,1,2,54,1/'
reject_changed_observation goalRecovery 'merging a stale goal tail after transcript commit' 's/1,27,2,1,0,1,1,0,0,0/1,27,2,1,0,1,1,0,1,0/'
reject_changed_observation goalRecovery 'resuming an active goal without user input' 's/1,27,1,1,0,1,1,0,1,0/1,27,0,1,0,1,1,0,1,0/'
reject_changed_observation pendingBilling 'debiting an interrupted tool result twice' \
    's/2,1,1,12,1/2,2,1,24,1/'
reject_changed_observation forkBilling 'billing an inherited receipt twice' \
    's/2,2,2,1,2/2,2,3,1,2/'
reject_changed_observation summaryRecovery 'reappending an already journaled summary' \
    's/2,1,2,1,1,2/2,2,2,1,1,2/'
reject_changed_observation legacyLedger 'losing measured cache reads on v2 reopen' \
    's/2,70000,11000,5000,0/2,70000,11000,0,0/'
reject_changed_observation compactionTotals 'adding summary charges again after the split' \
    's/66000,10000,730000/66000,10000,900000/'
reject_changed_observation economicRecovery 'losing the recorded reduction on resume' \
    's/2,1,1,11000,1,31000000000/2,1,1,0,1,31000000000/'
reject_changed_observation sessionEconomics 'counting a summary charge twice' \
    's/520000,130000000000/520000,260000000000/'
reject_changed_observation sessionEconomics 'omitting the Bash state when it is off' \
    's/\[21,19,1,1,1\]/[21,19,1,1,0]/'
reject_changed_observation priceRuler 'the divider at the start of the green reserve' \
    's/\[0,88,255616,23,23,21,23,88,46\]/[0,88,255616,21,23,21,23,88,42]/'
reject_changed_observation priceRuler 'a custom reserve stranded at the end of the physical window' \
    's/\[1,88,100000,8,23,8,10,88,16\]/[1,88,100000,8,23,87,88,88,16]/'
reject_changed_observation priceRuler 'a missing horizontal stroke at the price divider' \
    's/\[0,88,255616,23,23,21,23,88,46\]/[0,88,255616,23,23,21,23,87,46]/'
reject_changed_observation priceRuler 'a divider half a cell inside the higher rate' \
    's/\[0,88,255616,23,23,21,23,88,46\]/[0,88,255616,23,23,21,23,88,47]/'
reject_changed_observation rulerLabels 'a reserve label pinned to the end of the full window' \
    's/\[0,100,0,0,20,4\]/[0,100,0,0,85,4]/'
reject_changed_observation rulerLabels 'bold text in the usage count' \
    's/\[0,100,0,0,20,4\]/[0,100,0,11,20,4]/'
reject_changed_observation rulerLabels 'an early reserve label covering usage' \
    's/\[4,40,809,0,2,11\]/[4,40,809,0,2,2]/'
reject_changed_observation windowRuler 'a Codex default hiding the full price band' \
    's/\[19,80,255616,16384,69,22,22,20,22,0\]/[19,80,255616,16384,69,0,69,65,69,0]/'
reject_changed_observation windowRuler 'an 8192-token window with only one usable token' \
    's/\[7,80,6144,2048,71,0,71,53,71,18\]/[7,80,1,8191,71,0,71,0,71,18]/'
reject_changed_observation windowRuler 'accepting a reserve that consumes the entire window' \
    's/\[15\]/[15,80,1,8192,71,0,71,0,71,0]/'
reject_changed_observation goalRule 'hiding an active goal on a narrow terminal' \
    's/\[0,12,12,4,0\]/[0,12,12,0,0]/'
reject_changed_observation goalRule 'dropping the objective from a wide terminal' \
    's/\[0,80,80,13,33\]/[0,80,80,13,0]/'
reject_changed_observation goalRule 'showing an objective in place of a state that does not fit' \
    's/\[3,24,24,4,0\]/[3,24,24,4,15]/'
reject_changed_observation priceCompaction 'delayed Astra compaction at the lower input rate' \
    's/\[4,255617,1\]/[4,255617,0]/'
reject_changed_observation compaction 'an unbilled refusal followed by another request' \
    's/\[0,0,1,0,1,0,2,1,2,71,1,2\]/[0,0,1,1,0,0,1,2,2,42,1,1]/'
reject_changed_observation discarded 'a stale summary replacing a concurrent edit' \
    's/\[2,3,0,0\]/[2,3,1,3,2]/'
reject_changed_observation pairs 'a previous result masking an interrupted call' \
    's/\[0,1,1,2,2,2,1,1,2,2,2,1,1,3,0\]/[0,1,1,2,0,2,1,1,2,0,2,1,1,2,0]/'
reject_changed_observation recovery 'lost counters after a completed shell command' \
    's/\[0,2,0,1,1,2,1,3\]/[0,2,0,1,1,1,0,3]/'
reject_changed_observation playback 'a late output after an interrupt' \
    's/\[20,0,0,0,0,0,0,0\]/[20,1,1,0,1,0,1,0]/'
reject_changed_observation legacyPlayback 'an ambiguous command restored from the last candidate' \
    's/\[2,2,2,0,0,0,0,/[2,2,2,0,0,2,2,/'
reject_changed_observation ownership 'a child keeping the lock after its final owner' \
    's/\[1,1,0,1,0,1\]/[1,1,0,0,0,1]/'
reject_changed_observation pickerActions 'a busy session moved to trash' \
    's/\[1,1,1,0,1\]/[1,1,0,1,0]/'
reject_changed_observation firstMessage 'a color reply opening the editor on first input' \
    's/\[1,1,0,104,101,121\]/[1,1,1,104,101,121]/'
reject_changed_observation splitReports 'a split report leaking into the prompt' \
    's/\[2,3,0,1,104,105,30028,13\]/[2,3,0,1,104,105,49,30028,13]/'
reject_changed_observation finder 'a URL selecting a local image' \
    's/\[0,0,0,0\]/[0,1,1,1]/'
reject_changed_observation imageMentions 'a backup name selecting an image' \
    's/\[10,0\]/[10,1]/'
reject_changed_observation attachmentLabels 'a file reusing the clipboard number' \
    's/\[40,2,0,52,48,/[40,2,1,52,48,/'
reject_changed_observation summaryText 'a long summary losing its ending in full mode' \
    's/\[2,100,1,1\]/[2,100,0,1]/'
reject_changed_observation sessionFiles 'a fork following a linked prompt' \
    's/\[1,2,0,0,0,0,0,112,/[1,2,1,0,1,0,0,112,/'
reject_changed_observation taskStart 'a busy task changing failure metadata' \
    's/\[0,0,2,0,0,0\]/[0,0,2,1,1,0]/'
reject_changed_observation traceResume 'duplicating a retained item after a crash' \
    's/\[2,2,1,2,3\]/[2,2,0,3,3]/'
reject_changed_observation sessionSelection 'a damaged sibling allowing ambiguous deletion' \
    's/\[6,0,1,0,1\]/[6,1,0,1,0]/'
reject_changed_observation sessionExports 'a failed export creating a destination' \
    's/\[6,0\]/[6,1]/'
reject_changed_observation gcLocks 'a held snapshot lock ignored by cleanup' \
    's/\[0,6,0,0,0\]/[0,6,1,1,1]/'
reject_changed_observation gcTraces 'a recoverable trace reclaimed before its trash expires' \
    's/\[1,1,0,1\]/[1,1,1,0]/'
reject_changed_observation snapshotPath 'a live snapshot removed after preview' \
    's/\[\[0,0,1\]\]/[[0,1,0]]/'
reject_changed_observation toolOutcomes 'media written before rejecting an invalid block' \
    's/\[9,0,0,0,0,0\]/[9,0,0,0,0,1]/'
reject_changed_observation toolPages 'a partial tool list published after a broken page' \
    's/\[10,2,1\]/[10,2,0,1]/'
reject_changed_observation earlyReply 'a queued reply lost on peer close' \
    's/\[0,1,0\]/[0,0,0]/'
reject_changed_observation pasteDispatch 'an expanded paste turning into a command' \
    's/\[0,1,0,1,0,0,1,1\]/[0,1,0,1,0,1,0,0]/'
reject_changed_observation pasteEdits 'a partial deletion of a folded paste' \
    's/\[1,180,0,180,180,0,180,180\]/[1,180,0,180,180,179,180,180]/'
reject_changed_observation pasteDelivery 'a private paste in resumed model input' \
    's/\[1,1,0,1,0\]/[1,1,0,1,1]/'
reject_changed_observation cachePrices 'a negative cache rate authorizing another request' \
    's/\[1,1,0,0,0,1,0,0,0\]/[1,1,1,15000,0,0,1,1,1]/'
reject_changed_observation catalogRates 'a negative cache rate imported from a catalog' \
    's/\[0,0\]/[0,1]/'
reject_changed_observation usageReports 'a quote presented as evidence of token counts' \
    's/\[1,0,1,0,1,/[1,0,1,1,1,/'
reject_changed_observation savedUsage 'a negative price published by an export' \
    's/\[2,1,0,1,0,/[2,1,1,1,0,/'
reject_changed_observation partialUsage 'a known subtotal promoted to a total on resume' \
    's/\[4,100,0,8,1400000,0,0,0,/[4,100,0,8,1400000,0,1,1,/'
reject_changed_observation usageQuotes 'a provider quote dropped from the spending limit' \
    's/15000000,25000000/15000000,0/'
reject_changed_observation roundedUsage 'a positive sub-microdollar charge rounded away' \
    's/0,300,1,1/0,0,1,1/'
reject_changed_observation sourceTrust "a stale provider winning over fresh documentation" \
    's/\[2,1,0,0,2,0\]/[2,1,0,0,1,1]/'
reject_changed_observation resolvedCatalog 'a stale OpenAI context limit' \
    's/1050000,0,128000/272000,0,128000/'
reject_changed_observation pickerScope 'a stale login supplying suggestions' \
    's/\[0,1,2,0,0\]/[0,1,2,0,1]/'
reject_changed_observation toolsRepair 'a stale grant after retrying Disable' \
    's/0,1\],\[0,0/0,1],[0,1/'
reject_changed_observation toolsMenu 'a manual command running after Bash was disabled' \
    's/1,1,1,1\],\[0,0,0,0/1,1,1,1],[0,0,1,0/'
reject_changed_observation conversionPairs 'an encrypted provider record crossing endpoints' \
    's/0,0,6,0,1,1,1,0/0,0,6,0,1,1,1,1/'
reject_changed_observation conversionPairs 'a result attached to the wrong tool call' \
    's/11,12,21,22/11,12,22,21/'
reject_changed_observation historyGuard 'a switch losing the portable summary' \
    's/\[1,0,0,0,0,0,0,0\]/[1,1,0,0,0,0,0,0]/'
reject_changed_observation agentPicker 'a duplicate model missing its Google login label' 's/\[2,1,1\]/[2,1,0]/'
reject_changed_observation agentPicker 'a workspace opening without consent' 's/\[1,2,2,1\]/[2,2,2,1]/'
reject_changed_observation agentPicker 'a denied permission becoming a grant' 's/\[1,2,2,1\]/[1,2,2,0]/'
reject_changed_observation agentPicker 'agent messages entering the parked conversation' 's/\[0,1,1,0,1\]/[0,1,1,1,1]/'
reject_changed_observation modelSwitch 'a duplicate ID routed to the wrong connection' \
    's/\[2,1,1,1,1\]/[2,0,1,1,1]/'
reject_changed_observation modelSwitch 'a stale choice committing after rotation' \
    's/\[2,0,0,1,1\],\[2,1,1,1,1\]/[2,1,1,1,1],[2,1,1,1,1]/'
reject_changed_observation modelSwitch 'a declined choice moving history' \
    's/\[2,0,0,1,1\]/[2,1,1,1,1]/'
reject_changed_observation terminalSwitch 'a login sending the restored draft' \
    's/\[2,0,0,1,0,1,1,1,1\]/[2,0,0,1,0,0,1,1,2]/'
reject_changed_observation providerSwitch 'anonymous fallback after credential loss' \
    's/\[0,3,4,0\]/[0,3,5,1]/'
reject_changed_observation providerSwitch 'a switched provider using the original key' \
    's/\[1,0,2,1,0,0,1,1,1,1,1,2\]/[1,0,1,1,0,0,1,1,1,1,1,2]/'
reject_changed_observation codexLifecycle 'automatic adoption of a different Codex user' \
    's/\[2,0,1,1,1,1,1\]/[2,0,2,2,1,1,1]/'
reject_changed_observation codexLogin 'a cancelled Codex login replacing the active profile' \
    's/\[1,0,0,0,0\]/[1,0,0,0,1]/'
reject_changed_observation loginCallbacks 'forwarding a busy port instead of the listener' \
    's/\[1,5,1,404,400,200,1,1,1\]/[1,5,0,404,400,200,1,1,1]/'
reject_changed_observation goalLifecycle 'admitting an unconfirmed replacement' 's/0,2,0,1,1,2,27,135,1,1,0,0,1,0,0,0,0/0,2,1,1,1,2,27,135,1,1,0,0,1,0,0,0,0/'
reject_changed_observation goalLifecycle 'resetting goal units on paused edit' 's/0,3,0,0,2,2,27,135,1,1,0,0,1,0,0,0,0/0,3,0,0,2,2,0,135,1,1,0,0,1,0,0,0,0/'
reject_changed_observation goalLifecycle 'sending a stale balance on resume' 's/0,4,2,0,2,3,81,135,3,6,108,81,3,0,27,1,1/0,4,2,0,2,3,81,135,3,6,135,81,3,0,27,1,1/'
reject_changed_observation goalLifecycle 'skipping the completed edit launch' 's/0,5,1,0,3,3,108,135,4,10,54,0,4,0,81,3,6/0,5,0,0,3,3,108,135,4,10,54,0,4,0,81,3,6/'
reject_changed_observation goalLifecycle 'discarding old charges on replacement' 's/0,6,2,0,4,4,54,54,6,21,54,27,6,0,0,4,10/0,6,2,0,4,4,54,54,6,21,54,27,6,0,0,4,0/'
reject_changed_observation goalLifecycle 'preferring completion to exact exhaustion' 's/1,6,2,0,4,4,54,54,6,21,54,27,6,1,0,4,10/1,6,2,0,4,3,54,54,6,21,54,27,6,1,0,4,10/'
reject_changed_observation goalLifecycle 'resuming an exhausted objective' 's/1,7,0,2,4,4,54,54,6,21,0,0,6,0,0,0,0/1,7,1,2,4,4,54,54,6,21,0,0,6,0,0,0,0/'
reject_changed_observation goalLifecycle 'forgetting journal entries on clear' 's/1,8,0,0,0,0,0,0,6,21,0,0,6,0,0,0,0/1,8,0,0,0,0,0,0,6,21,0,0,0,0,0,0,0/'
reject_changed_observation goalLifecycle 'sending at the retained session cap' 's/1,9,0,3,0,0,0,0,6,21,0,0,6,0,0,0,0/1,9,1,3,0,0,0,0,6,21,0,0,6,0,0,0,0/'
reject_changed_observation goalLifecycle 'reporting a graph exit after local denial' 's/1,9,0,3,0,0,0,0,6,21,0,0,6,0,0,0,0/1,9,0,3,0,0,0,0,6,21,0,0,6,1,0,0,0/'
reject_changed_observation goalBlocker 'advancing after a tool error' 's/0,271,1,5,271,2,217,3,163,0,0,1,1,5,135,5,5,2,0/0,271,1,5,271,3,217,3,163,0,0,1,1,5,135,5,5,2,0/'
reject_changed_observation goalBlocker 'crediting turn one after resume' 's/0,271,2,5,136,2,82,3,28,0,0,1,1,10,270,10,10,2,0/0,271,2,5,136,2,82,3,28,1,0,1,1,10,270,10,10,2,0/'
reject_changed_observation goalBlocker 'counting three calls as three turns' 's/1,271,1,5,271,2,217,3,163,0,0,1,1,5,135,5,5,2,1/1,271,1,5,271,2,217,3,163,0,1,1,1,5,135,5,5,2,1/'
reject_changed_observation goalBlocker 'blocking despite exact exhaustion' 's/1,270,2,5,135,2,81,3,27,0,0,2,2,10,270,10,10,2,1/1,270,2,5,135,2,81,3,27,0,0,2,1,10,270,10,10,2,1/'
reject_changed_observation goalBlocker 'losing an early rejected debit' 's/0,270,1,5,270,2,216,3,162,0,0,1,1,5,135,5,5,2,0/0,270,1,5,270,2,216,3,162,0,0,1,1,5,108,5,5,2,0/'
reject_changed_observation goalBlocker 'billing once per logical turn' 's/1,270,1,5,270,2,216,3,162,0,0,1,1,5,135,5,5,2,1/1,270,1,5,270,2,216,3,162,0,0,1,1,5,135,5,3,2,1/'
reject_changed_observation goalBlocker 'adding an unauthorized reminder' 's/1,271,2,5,136,2,82,3,28,0,0,1,1,10,270,10,10,2,1/1,271,2,5,136,2,82,3,28,0,0,1,1,10,270,10,10,3,1/'
reject_changed_observation goalConfirmation 'choosing Replace instead of Keep' 's/0,0,1,0,0,1,0,0,0,0,0,1,2,27,100,1,1/0,0,1,1,0,1,0,0,0,0,0,1,2,27,100,1,1/'
reject_changed_observation goalConfirmation 'admitting an escaped replacement' 's/0,0,2,1,0,1,0,0,0,0,0,1,2,27,100,1,1/0,0,2,1,0,1,1,0,0,0,0,1,2,27,100,1,1/'
reject_changed_observation goalConfirmation 'discarding approved prior spending' 's/0,0,3,1,0,0,1,55,0,1,1,4,3,27,55,2,3/0,0,3,1,0,0,1,55,0,1,0,4,3,27,55,2,3/'
reject_changed_observation goalConfirmation 'suppressing approved launch' 's/1,0,3,1,0,0,1,55,0,1,1,4,3,27,55,2,3/1,0,3,1,0,0,0,55,0,1,1,4,3,27,55,2,3/'
reject_changed_observation goalConfirmation 'using consent as a cap bypass' 's/1,1,3,1,1,1,0,0,0,0,0,1,2,27,100,1,1/1,1,3,1,0,1,0,0,0,0,0,1,2,27,100,1,1/'
reject_changed_observation goalConfirmation 'erasing prior units on denial' 's/0,1,3,1,1,1,0,0,0,0,0,1,2,27,100,1,1/0,1,3,1,1,1,0,0,0,0,0,1,2,0,100,1,1/'
reject_changed_observation goalWindowUnknown 'dropping paid prefix on absent usage' 's/0,100,1,0,2,0,0,3,0,0,0,0,3,1,27,2,0,0,1,100,80,5,7,3,1,27,2,0,0,1,100,80,5,7/0,100,1,0,2,0,0,3,0,0,0,0,3,1,0,2,0,0,1,100,80,5,7,3,1,27,2,0,0,1,100,80,5,7/'
reject_changed_observation goalWindowUnknown 'fabricating completion despite missing usage' 's/1,100,1,0,2,0,1,3,0,0,0,0,3,1,27,2,0,0,1,100,80,5,7,3,1,27,2,0,0,1,100,80,5,7/1,100,1,0,2,0,1,2,0,0,0,0,3,1,27,2,0,0,1,100,80,5,7,3,1,27,2,0,0,1,100,80,5,7/'
reject_changed_observation goalWindowUnknown 'continuing past usage limit' 's/0,100,1,1,2,0,0,0,0,0,0,0,3,1,27,2,0,0,1,100,80,5,7,3,1,27,2,0,0,1,100,80,5,7/0,100,1,1,3,0,0,0,0,0,0,0,3,1,27,2,0,0,1,100,80,5,7,3,1,27,2,0,0,1,100,80,5,7/'
reject_changed_observation goalWindowUnknown 'filling missing usage with measured zero' 's/1,100,1,1,2,0,1,0,0,0,0,0,3,1,27,2,0,0,1,100,80,5,7,3,1,27,2,0,0,1,100,80,5,7/1,100,1,1,2,0,1,0,0,1,0,0,3,1,27,2,0,0,1,100,80,5,7,3,1,27,2,0,0,1,100,80,5,7/'
reject_changed_observation goalWindowUnknown 'omitting a valid continuation' 's/0,0,1,1,3,1,0,0,0,0,0,0,1,1,27,2,0,0,1,100,80,5,7,2,1,60,3,0,0,5,200,160,10,20/0,0,1,1,3,0,0,0,0,0,0,0,1,1,27,2,0,0,1,100,80,5,7,2,1,60,3,0,0,5,200,160,10,20/'
reject_changed_observation goalWindowUnknown 'restoring price knowledge on a later charge' 's/1,0,1,1,3,1,1,0,0,0,0,0,1,1,27,2,0,0,1,100,80,5,7,2,1,60,3,0,0,5,200,160,10,20/1,0,1,1,3,1,1,0,0,0,0,0,1,1,27,2,0,0,1,100,80,5,7,2,1,60,3,0,1,5,200,160,10,20/'
reject_changed_observation goalWindowUnknown 'clearing sticky estimate after later measurement' 's/0,0,1,1,3,1,0,0,0,0,0,0,1,1,27,2,0,0,1,100,80,5,7,2,1,60,3,0,0,5,200,160,10,20/0,0,1,1,3,1,0,0,0,0,0,0,1,1,27,2,0,0,1,100,80,5,7,2,0,60,3,0,0,5,200,160,10,20/'
reject_changed_observation goalWindowUnknown 'discarding later measured spending' 's/1,0,1,1,3,1,1,0,0,0,0,0,1,1,27,2,0,0,1,100,80,5,7,2,1,60,3,0,0,5,200,160,10,20/1,0,1,1,3,1,1,0,0,0,0,0,1,1,27,2,0,0,1,100,80,5,7,2,1,60,3,0,0,1,200,160,10,20/'
reject_changed_observation goalWindowUnknown 'charging the cached portion twice' 's/0,100,0,1,3,1,0,0,1,1,1,2,1,0,58,2,1,1,3,200,160,10,18,2,0,91,3,1,1,7,300,240,15,31/0,100,0,1,3,1,0,0,1,1,1,2,1,0,58,2,1,1,3,200,160,10,18,2,0,331,3,1,1,7,300,240,15,31/'
reject_changed_observation goalWindowUnknown 'dropping the first tool charge' 's/1,100,0,0,2,0,1,2,1,1,1,2,2,0,58,2,1,1,3,200,160,10,18,2,0,58,2,1,1,3,200,160,10,18/1,100,0,0,2,0,1,2,1,1,1,2,2,0,58,2,1,1,2,200,160,10,18,2,0,58,2,1,1,3,200,160,10,18/'
reject_changed_observation goalSummaryActive 'sending after summary exhausted the budget' 's/0,123,2,1,1,1,2,1,1,1,1078,1005,96,0,1,1,0,0,3,20000,14400,30000,15000,0,0,1,2,1000,1200,1100,15,23,123,29400,20600,1,2,1000,1200,1100,15,23,123,29400,20600/0,123,3,1,1,1,2,1,1,1,1078,1005,96,0,1,1,0,0,3,20000,14400,30000,15000,0,0,1,2,1000,1200,1100,15,23,123,29400,20600,1,2,1000,1200,1100,15,23,123,29400,20600/'
reject_changed_observation goalSummaryActive 'losing a Sigil preparation' 's/1,123,2,1,2,1,2,1,1,1,1078,1005,96,0,1,1,2,1,3,20000,14400,30000,15000,0,0,1,2,1000,1200,1100,15,23,123,29400,20600,1,2,1000,1200,1100,15,23,123,29400,20600/1,123,2,1,1,1,2,1,1,1,1078,1005,96,0,1,1,2,1,3,20000,14400,30000,15000,0,0,1,2,1000,1200,1100,15,23,123,29400,20600,1,2,1000,1200,1100,15,23,123,29400,20600/'
reject_changed_observation goalSummaryActive 'hiding a revoked Sigil grant' 's/1,123,2,1,2,1,2,1,1,1,1078,1005,96,0,1,1,2,1,3,20000,14400,30000,15000,0,0,1,2,1000,1200,1100,15,23,123,29400,20600,1,2,1000,1200,1100,15,23,123,29400,20600/1,123,2,1,2,1,2,1,1,1,1078,1005,96,0,1,1,1,1,3,20000,14400,30000,15000,0,0,1,2,1000,1200,1100,15,23,123,29400,20600,1,2,1000,1200,1100,15,23,123,29400,20600/'
reject_changed_observation goalSummaryActive 'reporting native failure on a normal stop' 's/0,123,2,1,1,1,2,1,1,1,1078,1005,96,0,1,1,0,0,3,20000,14400,30000,15000,0,0,1,2,1000,1200,1100,15,23,123,29400,20600,1,2,1000,1200,1100,15,23,123,29400,20600/0,123,2,1,1,1,2,1,1,1,1078,1005,96,0,1,1,0,1,3,20000,14400,30000,15000,0,0,1,2,1000,1200,1100,15,23,123,29400,20600,1,2,1000,1200,1100,15,23,123,29400,20600/'
reject_changed_observation goalSummaryActive 'posting the summary to a fresh main turn' 's/0,124,3,2,2,1,3,1,1,1,1078,1005,97,1,1,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/0,124,3,2,2,1,3,2,1,1,1078,1005,97,1,1,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/'
reject_changed_observation goalSummaryActive 'forgetting the pre-summary reminder' 's/1,124,3,2,2,1,3,1,1,1,1078,1005,97,1,1,0,1,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/1,124,3,2,2,1,3,1,1,1,1078,1005,1,1,1,0,1,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/'
reject_changed_observation goalSummaryActive 'misplacing the context cut' 's/0,300,3,2,2,1,3,1,1,1,1078,1006,273,1,0,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/0,300,3,2,2,1,3,1,1,1,1078,1005,273,1,0,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/'
reject_changed_observation goalSummaryActive 'substituting provider quote for local price' 's/1,124,3,2,2,1,3,1,1,1,1078,1005,97,1,1,0,1,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/1,124,3,2,2,1,3,1,1,1,1078,1005,97,1,1,0,1,0,5,20000,14400,30000,30000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/'
reject_changed_observation goalSummaryActive 'charging summary cache hits to the goal' 's/0,124,3,2,2,1,3,1,1,1,1078,1005,97,1,1,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/0,124,3,2,2,1,3,1,1,1,1078,1005,97,1,1,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,243,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/'
reject_changed_observation goalSummaryActive 'discarding protected summary spending' 's/1,300,3,2,2,1,3,1,1,1,1078,1006,273,1,0,0,1,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/1,300,3,2,2,1,3,1,1,1,1078,1006,273,1,0,0,1,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,5600,2,3,321,1521,1400,18,36,157,38700,51300/'
reject_changed_observation goalSummaryActive 'marking a one-unit margin already exhausted' 's/0,124,3,2,2,1,3,1,1,1,1078,1005,97,1,1,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/0,124,3,2,2,1,3,1,1,1,1078,1005,97,0,1,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/'
reject_changed_observation goalSummaryActive 'overriding the final budget with completion' 's/1,124,3,2,2,1,3,1,1,1,1078,1005,97,1,1,0,1,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/1,124,3,2,2,1,3,1,1,1,1078,1005,97,1,0,0,1,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/'
reject_changed_observation goalSummaryActive 'doubling the summary debit' 's/0,300,3,2,2,1,3,1,1,1,1078,1006,273,1,0,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,157,38700,51300/0,300,3,2,2,1,3,1,1,1,1078,1006,273,1,0,0,0,0,5,20000,14400,30000,15000,40000,9300,1,2,1000,1200,1100,15,23,123,29400,20600,2,3,321,1521,1400,18,36,253,38700,51300/'
reject_changed_observation goalSummaryInterrupted 'omitting the submitted summary POST' 's/0,0,2,1,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/0,0,1,1,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'debiting a budgeted missing charge after parking' 's/0,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/0,1,2,1,0,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'losing prior measured goal usage' 's/1,0,2,1,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/1,0,2,1,0,0,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'clearing the estimate bit on reopen' 's/1,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/1,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,0,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'counting interrupted summary as another turn' 's/0,0,2,1,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/0,0,2,1,0,27,1,2,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'double posting on the second reopen' 's/0,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/0,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,3,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'publishing complete usage after process loss' 's/1,0,2,1,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/1,0,2,1,0,27,1,1,2,1,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'inventing a known interrupted price' 's/1,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/1,1,2,1,1,27,1,1,2,0,1,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'dropping the prior reported cost' 's/0,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/0,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,0,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'forgetting the unresolved prompt' 's/0,0,2,1,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/0,0,2,1,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,0,0,0,27,1,1,2,0,0,20000,1,2,1,1/'
reject_changed_observation goalSummaryInterrupted 'adding a third journal debit' 's/1,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,1/1,1,2,1,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,2,1,0,1,27,1,1,2,0,0,20000,1,3,1,1/'
reject_changed_observation goalSummaryInterrupted 'authorizing capped restart on unpriced history' 's/1,0,2,1,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,1/1,0,2,1,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0,0,27,1,1,2,0,0,20000,1,2,1,0/'
reject_changed_observation foregroundDelivery 'attaching measurement to the root' 's/\[1,0,16,1,8,8,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,0,16,1,8,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation foregroundDelivery 'publishing the child after its parent' 's/\[1,0,17,2,8,8,7,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,0,17,2,8,7,7,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation foregroundDelivery 'losing the saved session binding' 's/\[1,0,42,9,20,18,0,1,1,1,1,2,1,1,1,1,27,0,1,2,1,1,1\]/[1,0,42,9,20,18,0,1,0,1,1,2,1,1,1,1,27,0,1,2,1,1,1]/'
reject_changed_observation foregroundDelivery 'delivering before view finalization' 's/\[1,0,45,10,21,19,0,0,1,1,1,2,1,1,1,1,27,0,1,1,1,1,1\]/[1,0,45,11,21,19,0,0,1,1,1,2,1,1,1,1,27,0,1,1,1,1,1]/'
reject_changed_observation foregroundDelivery 'duplicating view finalization' 's/\[1,0,47,1,22,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,0,47,1,21,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation foregroundDelivery 'losing the durable reminder generation' 's/\[1,0,50,16,22,20,0,0,1,1,2,3,1,1,1,1,27,1,1,1,1,1,1\]/[1,0,50,16,22,20,0,0,1,1,1,3,1,1,1,1,27,1,1,1,1,1,1]/'
reject_changed_observation foregroundDelivery 'converting delivery to a stop' 's/\[1,0,52,2,22,20,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,0,52,2,22,20,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation foregroundDelivery 'skipping BeginTurn after delivery' 's/\[1,0,53,1,2,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,0,53,1,13,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation foregroundDelivery 'reusing the first visit on a new POST' 's/\[1,0,79,18,13,32,0,200,1,1,2,3,2,1,1,1,27,1,1,1,2,1,1\]/[1,0,79,18,13,13,0,200,1,1,2,3,2,1,1,1,27,1,1,1,2,1,1]/'
reject_changed_observation foregroundDelivery 'posting the same billing id twice' 's/\[1,0,91,9,20,37,0,1,1,1,3,4,2,2,2,2,54,1,2,2,2,2,2\]/[1,0,91,9,20,37,0,1,1,1,3,4,2,2,2,2,54,1,2,1,2,2,2]/'
reject_changed_observation foregroundDelivery 'delivering despite turn exhaustion' 's/\[1,2,48,2,22,20,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,2,48,2,22,20,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation foregroundDelivery 'leaving an exhausted goal active on return' 's/\[1,2,50,20,0,0,0,1,1,1,1,2,1,1,1,1,27,0,4,1,1,1,1\]/[1,2,50,20,0,0,0,1,1,1,1,2,1,1,1,1,27,0,1,1,1,1,1]/'
reject_changed_observation foregroundDelivery 'issuing a new logical ask for a retry' 's/\[1,3,31,18,13,13,0,200,1,1,0,1,1,0,0,0,0,0,1,0,2,0,0\]/[1,3,31,18,13,32,0,200,1,1,0,1,1,0,0,0,0,0,1,0,2,0,0]/'
reject_changed_observation foregroundDelivery 'billing the failed physical attempt' 's/\[1,3,43,9,20,18,0,1,1,1,1,2,1,1,1,1,27,0,1,2,2,2,2\]/[1,3,43,9,20,18,0,1,1,1,1,2,1,1,1,1,27,0,1,2,2,2,1]/'
reject_changed_observation foregroundDelivery 'authorizing tools without durable reserve' 's/\[1,4,91,2,18,37,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,4,91,2,18,37,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation foregroundDelivery 'changing provider identity during retry' 's/\[0,3,5,18,0,0,0,200,1,1,0,1,1,0,0,0,0,0,1,0,2,0,0\]/[0,3,5,18,0,0,0,200,1,0,0,1,1,0,0,0,0,0,1,0,2,0,0]/'
reject_changed_observation foregroundDelivery 'omitting the native retry' 's/\[0,3,5,18,0,0,0,200,1,1,0,1,1,0,0,0,0,0,1,0,2,0,0\]/[0,3,5,18,0,0,0,200,1,1,0,1,1,0,0,0,0,0,1,0,1,0,0]/'
reject_changed_observation foregroundDelivery 'charging the native retry twice' 's/\[0,3,7,9,0,0,0,1,1,1,1,2,1,1,1,1,27,0,1,2,2,2,2\]/[0,3,7,9,0,0,0,1,1,1,1,2,1,1,1,2,27,0,1,2,2,2,2]/'
reject_changed_observation mixedRecovery 'creating a tool checkpoint for ordinary progress' 's/\[0,1,1,2,3,3,0,0,1,7,27,0,1,0,0,0,0,2,1,1,0,0,0,1\]/[0,1,1,2,3,3,0,0,1,7,27,0,1,0,0,0,1,2,1,1,0,0,0,1]/'
reject_changed_observation mixedRecovery 'forgetting the durable first reply' 's/\[0,1,2,2,3,3,1,0,1,7,27,0,1,0,1,1,1,2,1,1,0,0,0,1\]/[0,1,2,2,3,1,1,0,1,7,27,0,1,0,1,1,1,2,1,1,0,0,0,1]/'
reject_changed_observation mixedRecovery 'executing the unrecorded slot on reopen' 's/\[0,1,4,2,5,3,1,0,2,15,55,1,2,0,1,0,0,2,1,12,0,0,1,2\]/[0,1,4,2,5,3,1,1,2,15,55,1,2,0,1,0,0,2,1,12,0,0,1,2]/'
reject_changed_observation mixedRecovery 'dropping the first journal charge' 's/\[0,1,4,2,5,3,1,0,2,15,55,1,2,0,1,0,0,2,1,12,0,0,1,2\]/[0,1,4,2,5,3,1,0,2,15,55,1,2,0,1,0,0,2,1,2,0,0,1,2]/'
reject_changed_observation mixedRecovery 'persisting completion before the debit' 's/\[0,4,4,2,5,3,2,1,2,15,55,1,2,0,1,0,0,2,1,12,1,0,1,2\]/[0,4,4,2,5,3,2,1,2,15,55,2,2,0,1,0,0,2,1,12,1,0,1,2]/'
reject_changed_observation mixedRecovery 'claiming tool_end at the result checkpoint' 's/\[0,4,2,2,3,3,2,0,1,7,27,0,1,0,1,1,1,2,1,1,1,0,0,1\]/[0,4,2,2,3,3,2,0,1,7,27,0,1,0,1,1,1,2,1,1,1,1,0,1]/'
reject_changed_observation mixedRecovery 'reusing the earlier billing stamp' 's/\[0,8,2,2,3,3,2,1,2,15,55,2,2,2,1,1,1,2,1,1,1,1,0,1\]/[0,8,2,2,3,3,2,1,2,15,55,2,2,2,0,1,1,2,1,1,1,1,0,1]/'
reject_changed_observation mixedRecovery 'losing the original debit receipt' 's/\[0,8,2,2,3,3,2,1,2,15,55,2,2,2,1,1,1,2,1,1,1,1,0,1\]/[0,8,2,2,3,3,2,1,2,15,55,2,2,0,1,1,1,2,1,1,1,1,0,1]/'
reject_changed_observation mixedRecovery 'omitting the interrupted repair' 's/\[0,8,3,2,3,3,2,1,2,15,55,2,2,0,1,1,1,2,1,12,1,1,0,2\]/[0,8,3,2,3,3,2,1,2,15,55,2,2,0,1,1,1,2,1,1,1,1,0,2]/'
reject_changed_observation mixedRecovery 'merging before receipt repair completes' 's/\[0,8,3,2,3,3,2,1,2,15,55,2,2,0,1,1,1,2,1,12,1,1,0,2\]/[0,8,3,2,3,3,2,1,2,15,55,2,2,0,1,0,1,2,1,12,1,1,0,2]/'
reject_changed_observation mixedRecovery 'relaunching on a second reopen' 's/\[0,8,5,2,5,3,2,1,2,15,55,2,2,0,1,0,0,2,1,12,1,1,1,4\]/[0,8,5,3,5,3,2,1,2,15,55,2,2,0,1,0,0,2,1,12,1,1,1,4]/'
reject_changed_observation mixedRecovery 'losing the Sigil reminder' 's/\[1,1,1,2,3,3,0,0,1,7,27,0,1,0,0,0,0,2,1,1,0,0,0,1\]/[1,1,1,2,3,3,0,0,1,7,27,0,1,0,0,0,0,2,0,1,0,0,0,1]/'
reject_changed_observation mixedRecovery 'discarding the pending reply at recovery' 's/\[1,4,4,2,5,3,2,1,2,15,55,1,2,0,1,0,0,2,1,12,1,0,1,2\]/[1,4,4,2,5,3,2,1,2,15,27,1,2,0,1,0,0,2,1,12,1,0,1,2]/'
reject_changed_observation mixedRecovery 'reversing the usage journal order' 's/\[1,8,3,2,3,3,2,1,2,15,55,2,2,0,1,1,1,2,1,12,1,1,0,2\]/[1,8,3,2,3,3,2,1,2,15,55,2,2,0,1,1,1,2,1,21,1,1,0,2]/'
reject_changed_observation mixedRecovery 'debiting twice on the final reopen' 's/\[1,8,5,2,5,3,2,1,2,15,55,2,2,0,1,0,0,2,1,12,1,1,1,4\]/[1,8,5,2,5,3,2,1,3,15,55,2,2,0,1,0,0,2,1,12,1,1,1,4]/'
reject_changed_observation mixedRecovery 'forgetting the second session reopen' 's/\[1,8,5,2,5,3,2,1,2,15,55,2,2,0,1,0,0,2,1,12,1,1,1,4\]/[1,8,5,2,5,3,2,1,2,15,55,2,2,0,1,0,0,2,1,12,1,1,1,3]/'
reject_changed_observation foregroundDelivery 'misclassifying a progress finish as tool completion' 's/\[1,4,42,9,20,18,0,1,1,1,1,2,1,1,1,1,27,0,1,2,1,1,1\]/[1,4,42,9,20,18,0,2,1,1,1,2,1,1,1,1,27,0,1,2,1,1,1]/'
reject_changed_observation foregroundDelivery 'forgetting the reserved result before finishing' 's/\[1,4,93,2,19,38,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,4,93,2,19,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation foregroundDelivery 'billing the second response on the first visit' 's/\[1,4,95,9,20,39,0,2,1,1,3,5,2,2,2,2,54,1,3,2,2,2,2\]/[1,4,95,9,20,18,0,2,1,1,3,5,2,2,2,2,54,1,3,2,2,2,2]/'
reject_changed_observation foregroundDelivery 'erasing the earlier goal debit before the second POST' 's/\[1,4,79,18,13,32,0,200,1,1,2,3,2,1,1,1,27,1,1,1,2,1,1\]/[1,4,79,18,13,32,0,200,1,1,2,3,2,1,1,1,0,1,1,1,2,1,1]/'
reject_changed_observation foregroundDelivery 'counting a third physical request after completion' 's/\[1,4,107,20,0,0,0,1,1,1,3,5,2,2,2,2,54,1,3,1,2,2,2\]/[1,4,107,20,0,0,0,1,1,1,3,5,2,2,2,2,54,1,3,1,3,2,2]/'
reject_changed_observation fullActivationLimit 'admitting a visit at zero fuel' 's/\[0,2,0,4,0,0,0,0,0,0\]/[0,2,0,4,0,0,0,0,0,1]/'
reject_changed_observation fullActivationLimit 'hiding failure of an open auto frame' 's/\[0,2,7,4,0,0,0,0,0,7,1,1,1,0,1,2,2,1,2,0,1,4,3,1,3,0,1,6,4,1,4,0,2,8,5,1,5,0,1,10,6,1,6,0,3,12,7,1,7,0,13,/[0,2,7,4,0,0,0,0,0,7,1,1,1,0,1,2,2,1,2,0,1,4,3,1,3,0,1,6,4,1,4,0,2,8,5,1,5,0,1,10,6,1,6,0,3,12,7,1,7,0,4,/'
reject_changed_observation fullActivationLimit 'detaching the measurement from its parent' 's/\[0,2,8,4,0,0,0,0,0,8,1,1,1,0,1,2,2,1,2,0,1,4,3,1,3,0,1,6,4,1,4,0,2,8,5,1,5,0,1,10,6,1,6,0,3,12,7,1,7,0,4,16,8,2,8,7,/[0,2,8,4,0,0,0,0,0,8,1,1,1,0,1,2,2,1,2,0,1,4,3,1,3,0,1,6,4,1,4,0,2,8,5,1,5,0,1,10,6,1,6,0,3,12,7,1,7,0,4,16,8,2,8,0,/'
reject_changed_observation fullActivationLimit 'returning auto before measurement' 's/\[0,2,8,4,0,0,0,0,0,8,1,1,1,0,1,2,2,1,2,0,1,4,3,1,3,0,1,6,4,1,4,0,2,8,5,1,5,0,1,10,6,1,6,0,3,12,7,1,7,0,4,16,/[0,2,8,4,0,0,0,0,0,8,1,1,1,0,1,2,2,1,2,0,1,4,3,1,3,0,1,6,4,1,4,0,2,8,5,1,5,0,1,10,6,1,6,0,3,12,7,1,7,0,4,14,/'
reject_changed_observation fullActivationLimit 'charging a blocked main ask' 's/\[0,2,12,4,0,/[0,2,12,4,1,/'
reject_changed_observation fullActivationLimit 'forgetting the admitted first call' 's/\[0,2,13,4,1,/[0,2,13,4,0,/'
reject_changed_observation fullActivationLimit 'granting output before queue completion' 's/\[0,2,37,4,2,0,/[0,2,37,4,2,1,/'
reject_changed_observation fullActivationLimit 'resetting the activation limit at BeginTurn' 's/\[1,1,19,4,/[1,1,19,2,/'
reject_changed_observation fullActivationLimit 'mistaking exhausted turns for exhausted visits' 's/\[1,1,20,2,/[1,1,20,4,/'
reject_changed_observation fullActivationLimit 'charging an exhausted reply script' 's/\[2,2,31,5,1,/[2,2,31,5,2,/'
reject_changed_observation fullActivationLimit 'refunding a returned summary send' 's/\[3,1,13,4,0,0,1,/[3,1,13,4,0,0,0,/'
reject_changed_observation fullActivationLimit 'reporting a blocked settlement' 's/\[3,1,13,4,0,0,1,0,/[3,1,13,4,0,0,1,1,/'
reject_changed_observation fullActivationLimit 'losing a posted summary on unwind' 's/\[3,1,14,4,0,0,1,1,/[3,1,14,4,0,0,1,0,/'
reject_changed_observation fullActivationLimit 'archiving before replacement' 's/\[3,1,17,4,0,0,1,1,0,/[3,1,17,4,0,0,1,1,1,/'
reject_changed_observation fullActivationLimit 'dropping a committed replacement at the cut' 's/\[3,1,18,4,0,0,1,1,1,/[3,1,18,4,0,0,1,1,0,/'
reject_changed_observation deliveryFailureSites 'dispatching a second ask without BeginTurn' 's/\[5,103,0,1,18,18,10,16,1,1,1,0,1,1,1,1,2,2,1,2,3,3,1,3,4,4,2,4,5,5,1,5,6,6,3,6,7,7,1,7,8,8,1,8,9,9,1,9,10,10,4,10,11,11,5,11,12,12,6,12,13,13,1,13,14,14,7,0,15,15,7,14,16,16,1,15,17,17,8,16,18,10,10,0\]/[5,103,0,1,18,18,10,16,1,1,1,0,1,1,1,1,2,2,1,2,3,3,1,3,4,4,2,4,5,5,1,5,6,6,3,6,7,7,1,7,8,8,1,8,9,9,1,9,10,10,4,10,11,11,5,11,12,12,6,12,13,13,1,13,14,14,7,0,15,15,7,14,16,16,1,15,17,17,8,16,18,10,10,10]/'
reject_changed_observation deliveryFailureSites 'attributing the bypass to a different site' 's/\[5,103,0,1,18,18,10,/[5,103,0,1,18,18,17,/'
reject_changed_observation deliveryFailureSites 'reusing a consumed finalization' 's/\[6,103,0,1,17,17,16,15,1,0,1,0,1,1,1,1,2,2,1,2,3,3,1,3,4,4,2,4,5,5,1,5,6,6,3,6,7,7,1,7,8,8,1,8,9,9,1,9,10,10,4,10,11,11,5,11,12,12,6,12,13,13,1,13,14,14,7,0,15,15,7,14,16,16,1,15,17,16,10,0\]/[6,103,0,1,17,17,16,15,1,0,1,0,1,1,1,1,2,2,1,2,3,3,1,3,4,4,2,4,5,5,1,5,6,6,3,6,7,7,1,7,8,8,1,8,9,9,1,9,10,10,4,10,11,11,5,11,12,12,6,12,13,13,1,13,14,14,7,0,15,15,7,14,16,16,1,15,17,16,10,15]/'
reject_changed_observation deliveryFailureSites 'authorizing a foreign delivery callback' 's/\[8,103,0,1,18,18,17,16,1,0,1,0,1,1,1,1,2,2,1,2,3,3,1,3,4,4,2,4,5,5,1,5,6,6,3,6,7,7,1,7,8,8,1,8,9,9,1,9,10,10,4,10,11,11,5,11,12,12,6,12,13,13,1,13,14,14,7,0,15,15,7,14,16,16,1,15,17,18,1,1,18,17,10,0\]/[8,103,0,1,18,18,17,16,1,0,1,0,1,1,1,1,2,2,1,2,3,3,1,3,4,4,2,4,5,5,1,5,6,6,3,6,7,7,1,7,8,8,1,8,9,9,1,9,10,10,4,10,11,11,5,11,12,12,6,12,13,13,1,13,14,14,7,0,15,15,7,14,16,16,1,15,17,18,1,1,18,17,10,16]/'
reject_changed_observation deliveryFailureSites 'revoking the original session on a second open' 's/\[9,0,1,2,35,0,0,32,2,1,/[9,0,1,2,35,0,0,32,2,0,/'
reject_changed_observation deliveryFailureSites 'dispatching the stale view guard' 's/\[10,103,0,0,10,10,9,9,0,0,0,0,1,1,1,1,2,2,1,2,3,3,1,3,4,4,2,4,5,5,1,5,6,6,3,6,7,7,1,7,8,8,1,8,9,19,1,8,10,9,10,0\]/[10,103,0,0,10,10,9,9,0,0,0,0,1,1,1,1,2,2,1,2,3,3,1,3,4,4,2,4,5,5,1,5,6,6,3,6,7,7,1,7,8,8,1,8,9,19,1,8,10,9,10,9]/'
reject_changed_observation deliveryFailureSites 'performing work after a failed view' 's/\[10,103,0,0,10,10,9,9,0,0,0,0,/[10,103,0,0,10,10,9,9,0,0,0,1,/'
reject_changed_observation deliveryFailureSites 'dropping a send after fresh preparation' 's/\[11,0,1,2,35,0,0,32,2,/[11,0,1,2,35,0,0,32,1,/'
reject_changed_observation pendingBillingBasis 'dropping the original basis before reopen' 's/\[0,1,0,0,0,/[0,0,0,0,0,/'
reject_changed_observation pendingBillingBasis 'dispatching an unsolicited model call on quiet recovery' 's/\[6,1,0,1,1,1,/[6,1,0,1,1,2,/'
reject_changed_observation pendingBillingBasis 'losing the recovered stamp' 's/\[0,1,0,0,3,2,0,2,1,2,1,1,1,/[0,1,0,0,3,2,0,2,1,2,1,1,0,/'
reject_changed_observation pendingBillingBasis 'repricing a measured hit at the new rate' 's/\[0,1,0,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,5000,1000,1000,0,1,1,92000,1,1,1,10000,5000,1000,1000,92000\]/[0,1,0,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,5000,1000,1000,0,1,1,92000,1,1,1,10000,5000,1000,1000,172000]/'
reject_changed_observation pendingBillingBasis 'reporting the recovery route instead of the request model' 's/\[0,1,0,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,5000,1000,1000,0,1,1,92000,1,/[0,1,0,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,5000,1000,1000,0,1,1,92000,2,/'
reject_changed_observation pendingBillingBasis 'leaking the temporary tariff into the follow-up' 's/\[0,1,0,0,4,2,0,2,1,2,2,12,2,0,2,2,2,2,12000,5800,1200,1100,0,1,1,125400,2,2,1,2000,800,200,100,33400\]/[0,1,0,0,4,2,0,2,1,2,2,12,2,0,2,2,2,2,12000,5800,1200,1100,0,1,1,125400,2,2,1,2000,800,200,100,17000]/'
reject_changed_observation pendingBillingBasis 'forgetting the prior expense on the next call' 's/\[0,1,0,0,4,2,0,2,1,2,2,12,2,0,2,2,2,2,12000,5800,1200,1100,0,1,1,125400,/[0,1,0,0,4,2,0,2,1,2,2,12,2,0,2,2,2,2,12000,5800,1200,1100,0,1,1,33400,/'
reject_changed_observation pendingBillingBasis 'reusing the prior billing identity' 's/\[0,1,0,0,4,2,0,2,1,2,2,12,/[0,1,0,0,4,2,0,2,1,2,2,11,/'
reject_changed_observation pendingBillingBasis 'posting twice on a quiet reopen' 's/\[0,1,0,0,2,2,0,4,1,2,2,/[0,1,0,0,2,2,0,4,1,2,3,/'
reject_changed_observation pendingBillingBasis 'conflating a measured zero with absent reads' 's/\[1,1,1,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,0,1000,1000,0,1,1,132000,1,1,1,/[1,1,1,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,0,1000,1000,0,1,1,132000,1,1,0,/'
reject_changed_observation pendingBillingBasis 'inventing a measured zero' 's/\[2,1,2,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,0,1000,1000,10000,1,1,132000,1,1,0,/[2,1,2,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,0,1000,1000,10000,1,1,132000,1,1,1,/'
reject_changed_observation pendingBillingBasis 'forgetting missing input after the next call' 's/\[2,1,2,0,4,2,0,2,1,2,2,12,2,0,2,2,2,2,12000,800,1200,1100,10000,/[2,1,2,0,4,2,0,2,1,2,2,12,2,0,2,2,2,2,12000,800,1200,1100,0,/'
reject_changed_observation pendingBillingBasis 'recovering a removed legacy rate from nowhere' 's/\[3,0,0,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,5000,1000,1000,0,1,1,172000,/[3,0,0,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,5000,1000,1000,0,1,1,92000,/'
reject_changed_observation pendingBillingBasis 'charging ordinary writes as plain input' 's/\[4,0,1,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,0,1000,1000,0,1,1,247000,2,2,1,10000,0,1000,1000,247000\]/[4,0,1,0,3,2,0,2,1,2,1,1,1,0,2,2,1,1,10000,0,1000,1000,0,1,1,247000,2,2,1,10000,0,1000,1000,240000]/'
reject_changed_observation pendingBillingBasis 'retaining a pending debit after the first quiet open' 's/\[6,1,0,1,1,1,0,/[6,1,0,1,1,1,1,/'
reject_changed_observation pendingBillingBasis 'inheriting the old scope on a later open' 's/\[7,1,2,1,3,2,0,4,1,2,1,1,1,0,2,2,/[7,1,2,1,3,2,0,4,1,2,1,1,1,0,2,1,/'
reject_changed_observation pendingBillingBasis 'losing the final estimated subtotal' 's/\[7,1,2,1,4,2,0,4,1,2,2,12,2,0,2,2,2,2,12000,800,1200,1100,10000,1,1,165400,/[7,1,2,1,4,2,0,4,1,2,2,12,2,0,2,2,2,2,12000,800,1200,1100,10000,1,1,33400,/'
reject_changed_observation recorderFidelity 'serializing before checking registration' 's/\[0,0,1,0,1,/[0,0,1,1,1,/'
reject_changed_observation recorderFidelity 'accepting a missing suffix' 's/\[2,0,1,0,1,/[2,0,0,0,1,/'
reject_changed_observation recorderFidelity 'permitting an empty stem' 's/\[4,0,1,0,1,/[4,0,0,0,1,/'
reject_changed_observation recorderFidelity 'permitting a numeric suffix in the stem' 's/\[5,0,1,0,1,/[5,0,0,0,1,/'
reject_changed_observation recorderFidelity 'normalizing whitespace in the owner line' 's/\[6,0,1,0,1,/[6,0,0,0,1,/'
reject_changed_observation recorderFidelity 'letting an unnamed thread claim a file' 's/\[7,2,1,0,1,/[7,2,0,0,1,/'
reject_changed_observation recorderFidelity 'losing the initial sample' 's/\[8,0,0,1,1,2,0,1,0,1,/[8,0,0,1,1,2,0,1,0,0,/'
reject_changed_observation recorderFidelity 'rejecting an authorized duplicate before serialization' 's/\[9,0,2,1,2,/[9,0,2,0,2,/'
reject_changed_observation recorderFidelity 'overwriting a previously claimed payload' 's/\[9,0,2,1,2,2,1,1,/[9,0,2,1,2,2,1,2,/'
reject_changed_observation recorderFidelity 'checking existence before owner validation' 's/\[10,1,1,0,2,/[10,1,2,0,2,/'
reject_changed_observation recorderFidelity 'suppressing a separately registered writer' 's/\[11,1,0,1,2,/[11,1,1,1,2,/'
reject_changed_observation recorderFidelity 'confusing textual ownership with thread identity' 's/\[12,3,0,1,3,/[12,3,1,1,3,/'
reject_changed_observation recorderFidelity 'changing a pre-existing byte sequence' 's/\[13,0,2,1,4,4,3,3,/[13,0,2,1,4,4,3,2,/'
reject_changed_observation recorderFidelity 'reporting a missing directory as occupied' 's/\[14,0,3,1,4,/[14,0,2,1,4,/'
reject_changed_observation recorderFidelity 'serializing when observation is disabled' 's/\[15,4,4,0,0,/[15,4,4,1,0,/'
reject_changed_observation snapshotRewindJoint 'publishing the checkpoint before the held answer' 's/\[0,1,3,12345,0,0,2,1,0,5,12345,0,2,12,0,0,/[0,1,3,12345,0,0,2,1,0,5,12345,0,2,12,0,1,/'
reject_changed_observation snapshotRewindJoint 'charging the held POST prematurely' 's/\[0,1,3,12345,0,0,2,1,0,5,12345,0,2,12,0,0,0,0,0,0,0,0,0,0,2,3,1,1,2,/[0,1,3,12345,0,0,2,1,0,5,12345,0,2,12,0,0,0,0,0,0,0,0,0,0,2,3,1,1,3,/'
reject_changed_observation snapshotRewindJoint 'dropping the saved checkpoint link' 's/\[0,2,3,12345,0,0,2,1,0,6,123456,6,2,12,1,/[0,2,3,12345,0,0,2,1,0,6,123456,6,2,12,0,/'
reject_changed_observation snapshotRewindJoint 'reverting files during a chat-only cut' 's/\[0,4,3,12345,1,0,2,/[0,4,3,12345,1,0,1,/'
reject_changed_observation snapshotRewindJoint 'keeping the discarded chat on reopen' 's/\[0,5,3,12345,4,1,/[0,5,3,12345,4,12,/'
reject_changed_observation snapshotRewindJoint 'sending the deleted turn again' 's/\[0,6,4,127,0,/[0,6,4,1234567,0,/'
reject_changed_observation snapshotRewindJoint 'losing the backup' 's/\[0,7,4,127,4,13,2,1,1,4,1278,2,2,13,0,1,1,0,0,1,1,1,/[0,7,4,127,4,13,2,1,1,4,1278,2,2,13,0,1,1,0,0,1,1,0,/'
reject_changed_observation snapshotRewindJoint 'leaving the edited binary on confirmed restore' 's/\[1,4,3,12345,1,0,1,/[1,4,3,12345,1,0,2,/'
reject_changed_observation snapshotRewindJoint 'removing a file outside the patch' 's/\[1,4,3,12345,1,0,1,0,1,/[1,4,3,12345,1,0,1,0,0,/'
reject_changed_observation snapshotRewindJoint 'dropping the inverse snapshot' 's/\[1,4,3,12345,1,0,1,0,1,2,12,2,1,1,0,1,2,/[1,4,3,12345,1,0,1,0,1,2,12,2,1,1,0,1,0,/'
reject_changed_observation snapshotRewindJoint 'truncating the raw usage journal' 's/\[1,5,3,12345,4,1,1,0,1,2,12,2,1,1,0,1,2,0,0,0,1,1,1,1,4,3,1,1,3,/[1,5,3,12345,4,1,1,0,1,2,12,2,1,1,0,1,2,0,0,0,1,1,1,1,4,3,1,1,1,/'
reject_changed_observation snapshotRewindJoint 'refunding a settled charge' 's/\[1,5,3,12345,4,1,1,0,1,2,12,2,1,1,0,1,2,0,0,0,1,1,1,1,4,3,1,1,3,3,3,3,3,1,1,6000,600,60,66,57300\]/[1,5,3,12345,4,1,1,0,1,2,12,2,1,1,0,1,2,0,0,0,1,1,1,1,4,3,1,1,3,3,3,3,3,1,1,6000,600,60,66,9550]/'
reject_changed_observation snapshotRewindJoint 'losing cached reads after rewind' 's/\[1,6,4,127,0,0,1,0,1,4,1278,2,2,13,0,1,2,0,0,0,1,1,1,1,5,4,1,1,4,4,4,4,4,1,1,10000,1000,/[1,6,4,127,0,0,1,0,1,4,1278,2,2,13,0,1,2,0,0,0,1,1,1,1,5,4,1,1,4,4,4,4,4,1,1,10000,400,/'
reject_changed_observation snapshotRewindJoint 'reusing a billing stamp for the next call' 's/\[1,6,4,127,0,0,1,0,1,4,1278,2,2,13,0,1,2,0,0,0,1,1,1,1,5,4,1,1,4,4,/[1,6,4,127,0,0,1,0,1,4,1278,2,2,13,0,1,2,0,0,0,1,1,1,1,5,4,1,1,4,3,/'
reject_changed_observation snapshotRewindJoint 'overwriting a conflicting binary' 's/\[2,4,3,12345,2,0,3,/[2,4,3,12345,2,0,1,/'
reject_changed_observation snapshotRewindJoint 'mutating the transcript on refusal' 's/\[2,4,3,12345,2,0,3,1,1,6,123456,6,2,12,1,1,1,1,/[2,4,3,12345,2,0,3,1,1,6,123456,6,2,12,1,1,1,0,/'
reject_changed_observation snapshotRewindJoint 'omitting the retained turn after conflict' 's/\[2,6,4,1234567,0,/[2,6,4,127,0,/'
reject_changed_observation snapshotRewindJoint 'accepting an out-of-range choice' 's/\[3,4,3,12345,3,/[3,4,3,12345,1,/'
reject_changed_observation snapshotRewindJoint 'adding a model request on quiet reopen' 's/\[3,7,4,1234567,4,/[3,7,5,1234567,4,/'
reject_changed_observation windowFocus 'inventing a refresh without any caller' 's/\[0,0,0,0,0,/[0,0,0,0,1,/'
reject_changed_observation windowFocus 'returning success without a timestamp edge' 's/\[1,1,0,1,1,/[1,1,0,0,1,/'
reject_changed_observation windowFocus 'losing an accepted refresh' 's/\[1,1,0,1,1,/[1,1,0,1,0,/'
reject_changed_observation windowFocus 'rejecting the second valid caller' 's/\[2,2,0,1,1,/[2,1,0,1,1,/'
reject_changed_observation windowFocus 'repeating an already consumed burst' 's/\[2,2,0,1,1,0,/[2,2,0,1,1,1,/'
reject_changed_observation windowFocus 'notifying the other owner' 's/\[2,2,0,1,1,0,0,/[2,2,0,1,1,0,1,/'
reject_changed_observation windowFocus 'undoing an earlier signal on refusal' 's/\[3,1,1,1,1,/[3,1,1,1,0,/'
reject_changed_observation windowFocus 'writing session data to the lease' 's/\[3,1,1,1,1,0,0,1,/[3,1,1,1,1,0,0,0,/'
reject_changed_observation windowFocus 'accepting a public home' 's/\[4,0,1,0,0,/[4,0,0,0,0,/'
reject_changed_observation windowFocus 'signaling on an unsafe lock' 's/\[5,0,1,0,0,/[5,0,1,1,0,/'
reject_changed_observation windowFocus 'accepting a hardlinked lease' 's/\[6,0,1,0,0,/[6,0,0,0,0,/'
reject_changed_observation windowFocus 'replacing the owned inode' 's/\[6,0,1,0,0,0,0,1,1,/[6,0,1,0,0,0,0,1,0,/'
reject_changed_observation windowFocus 'mistaking the free probe for a viewer' 's/\[1,1,0,1,1,0,0,1,1,0,/[1,1,0,1,1,0,0,1,1,1,/'
reject_changed_observation windowFocus 'replaying a stale signal on acquisition' 's/\[1,1,0,1,1,0,0,1,1,0,0,/[1,1,0,1,1,0,0,1,1,0,1,/'
reject_changed_observation windowFocus 'ignoring the first post-restart signal' 's/\[1,1,0,1,1,0,0,1,1,0,0,1,1,/[1,1,0,1,1,0,0,1,1,0,0,1,0,/'
reject_changed_observation windowFocus 'leaking reacquisition to the other home' 's/\[1,1,0,1,1,0,0,1,1,0,0,1,1,0\]/[1,1,0,1,1,0,0,1,1,0,0,1,1,1]/'
reject_changed_observation staleGoalSession 'losing the peer goal edit' 's/\[0,0,1,0,0,0,0,0,0,0,1,2,1,1,73,46,1,2,1,2,0,1,1,0,4,2,2,27,100,1,1,2,/[0,0,1,0,0,0,0,0,0,0,1,2,1,1,73,46,1,2,1,2,0,1,1,0,4,2,2,27,100,1,1,1,/'
reject_changed_observation staleGoalSession 'starting with the stale goal allowance' 's/\[0,0,1,0,0,0,0,0,0,0,1,2,1,1,73,/[0,0,1,0,0,0,0,0,0,0,1,2,1,1,100,/'
reject_changed_observation staleGoalSession 'resetting usage after a peer edit' 's/\[0,0,1,0,0,0,0,0,0,0,1,2,1,1,73,46,1,2,1,2,0,1,1,0,4,2,2,27,100,1,1,2,3,81,/[0,0,1,0,0,0,0,0,0,0,1,2,1,1,73,46,1,2,1,2,0,1,1,0,4,2,2,27,100,1,1,2,3,54,/'
reject_changed_observation staleGoalSession 'letting a reloaded foreign ID reach the provider' 's/\[0,1,1,1,0,0,1,1,0,1,1,0,/[0,1,1,1,0,0,1,1,0,1,1,1,/'
reject_changed_observation staleGoalSession 'changing files on a rejected directory' 's/\[0,2,1,0,1,0,1,1,0,1,/[0,2,1,0,1,0,1,1,0,0,/'
reject_changed_observation staleGoalSession 'blanket refusal of a valid fast resume' 's/\[0,3,0,0,0,0,0,/[0,3,0,0,0,0,1,/'
reject_changed_observation staleGoalSession 'dispatching on an unchanged revision with a new ID' 's/\[0,4,0,1,0,0,1,1,0,1,1,0,/[0,4,0,1,0,0,1,1,0,1,1,1,/'
reject_changed_observation staleGoalSession 'silently accepting an unchanged revision with a new directory' 's/\[0,5,0,0,1,0,1,/[0,5,0,0,1,0,0,/'
reject_changed_observation staleGoalSession 'charging an incompatible saved owner' 's/\[1,1,1,1,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,0,2,2,27,100,1,1,2,2,27,100,1,/[1,1,1,1,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,0,2,2,27,100,1,1,2,2,27,100,2,/'
reject_changed_observation staleGoalSession 'dropping the directory diagnostic on reload' 's/\[1,2,1,0,1,0,1,1,/[1,2,1,0,1,0,1,0,/'
reject_changed_observation staleGoalSession 'mistaking explicit resume for an automatic reminder' 's/\[1,3,0,0,0,0,0,0,0,0,1,2,1,/[1,3,0,0,0,0,0,0,0,0,1,2,0,/'
reject_changed_observation staleGoalSession 'running the graph after an ID substitution' 's/\[1,4,0,1,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,/[1,4,0,1,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,1,/'
reject_changed_observation staleGoalSession 'rewriting the substituted working directory' 's/\[1,5,0,0,1,0,1,1,0,1,1,/[1,5,0,0,1,0,1,1,0,1,0,/'
reject_changed_observation staleGoalSession 'reusing the previous charge stamp' 's/\[1,0,1,0,0,0,0,0,0,0,1,2,1,1,73,46,1,2,1,2,1,1,1,0,/[1,0,1,0,0,0,0,0,0,0,1,2,1,1,73,46,1,2,1,2,1,1,1,1,/'
reject_changed_observation staleGoalSession 'duplicating a saved reminder' 's/\[1,0,1,0,0,0,0,0,0,0,1,2,1,1,73,46,1,2,1,/[1,0,1,0,0,0,0,0,0,0,1,2,1,1,73,46,1,2,2,/'
reject_changed_observation staleGoalSession 'ignoring the prior debit at continuation' 's/\[1,3,0,0,0,0,0,0,0,0,1,2,1,1,73,46,/[1,3,0,0,0,0,0,0,0,0,1,2,1,1,73,73,/'
reject_changed_observation channelSample 'reporting pending text on empty channel' 's/\[0,0,0,0,0,/[0,1,0,0,0,/'
reject_changed_observation channelSample 'failing to retain the first arrival' 's/\[1,1,1,1,1,/[1,1,0,1,1,/'
reject_changed_observation channelSample 'taking another channel item on a repeated sample' 's/\[1,1,1,1,1,/[1,1,1,1,2,/'
reject_changed_observation channelSample 'overtaking the pending prefix' 's/\[2,1,2,1,2,4,/[2,1,2,1,2,7,/'
reject_changed_observation channelSample 'losing a repeated text occurrence' 's/\[3,1,1,1,1,7,7,/[3,1,1,1,1,7,9,/'
reject_changed_observation channelSample 'leaving a pending entry after end of input' 's/\[4,1,1,1,1,4,0,0\]/[4,1,1,1,1,4,0,1]/'
reject_changed_observation foregroundInput 'crediting an unanswered request as a settled call' 's/\[0,0,0,0,1,1,0,1,2,0,1,0,0,0,1,1,0,0,1,0,/[0,0,0,0,1,1,0,1,2,0,1,0,0,0,1,1,0,0,1,1,/'
reject_changed_observation foregroundInput 'billing a reply before release' 's/\[0,1,1,0,1,1,0,/[0,1,1,0,1,1,1,/'
reject_changed_observation foregroundInput 'granting Bash on the opening request' 's/\[0,1,1,0,1,1,0,2,2,/[0,1,1,0,1,1,0,2,3,/'
reject_changed_observation foregroundInput 'leaking goal tools to the ordinary follow-up' 's/\[0,1,1,0,1,1,0,2,2,0,/[0,1,1,0,1,1,0,2,2,2,/'
reject_changed_observation foregroundInput 'charging ordinary tokens to the goal' 's/\[0,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,0,27,/[0,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,0,38,/'
reject_changed_observation foregroundInput 'losing the editable cancelled draft' 's/\[0,2,1,1,1,/[0,2,1,0,1,/'
reject_changed_observation foregroundInput 'issuing a second request after Esc' 's/\[1,0,0,0,1,1,0,1,/[1,0,0,0,1,1,0,2,/'
reject_changed_observation foregroundInput 'inserting an automatic reminder before queued input' 's/\[1,1,1,0,1,1,0,2,2,0,2,0,/[1,1,1,0,1,1,0,2,2,0,2,1,/'
reject_changed_observation foregroundInput 'overwriting the first call on follow-up' 's/\[1,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,2,27,1,2,/[1,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,2,27,1,1,/'
reject_changed_observation foregroundInput 'dropping a cached read from the combined session' 's/\[1,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,2,27,1,2,112,84,/[1,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,2,27,1,2,112,80,/'
reject_changed_observation foregroundInput 'losing the second cache write' 's/\[1,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,2,27,1,2,112,84,7,/[1,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,2,27,1,2,112,84,5,/'
reject_changed_observation foregroundInput 'refunding the opening debit after the follow-up' 's/\[1,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,2,27,1,2,112,84,7,10,3\]/[1,1,1,0,1,1,0,2,2,0,2,0,2,2,2,0,2,27,1,2,112,84,7,10,2]/'
reject_changed_observation foregroundInput 'submitting cancelled text' 's/\[1,2,1,1,1,1,0,1,2,0,1,/[1,2,1,1,1,1,0,1,2,0,2,/'
reject_changed_observation foregroundInput 'leaving the interrupted goal active' 's/\[1,2,1,1,1,1,0,1,2,0,1,0,0,0,1,1,1,0,1,/[1,2,1,1,1,1,0,1,2,0,1,0,0,0,1,1,1,0,0,/'
reject_changed_observation mixedRuntime 'allocating a visit at zero fuel' 's/\[0,1,0,0,0,0,0,0,0,0,/[0,1,0,0,1,0,0,0,0,0,/'
reject_changed_observation mixedRuntime 'losing the first unwinding parent' 's/\[7,1,0,0,7,7,7,6,6,0,/[7,1,0,0,7,0,7,6,6,0,/'
reject_changed_observation mixedRuntime 'sending from a denied first ask' 's/\[12,1,0,0,12,0,0,11,11,0,/[12,1,0,0,12,0,0,11,11,1,/'
reject_changed_observation mixedRuntime 'settling at first dispatch' 's/\[13,1,0,1,13,0,0,12,12,1,0,/[13,1,0,1,13,0,0,12,12,1,1,/'
reject_changed_observation mixedRuntime 'posting before progress returns' 's/\[17,1,0,1,17,0,0,15,15,1,0,/[17,1,0,1,17,0,0,15,15,1,1,/'
reject_changed_observation mixedRuntime 'dropping the admitted progress post' 's/\[18,1,0,1,18,0,0,16,16,1,1,/[18,1,0,1,18,0,0,16,16,1,0,/'
reject_changed_observation mixedRuntime 'scheduling on a denied queue' 's/\[19,1,0,1,19,0,0,17,17,1,1,1,0,0,/[19,1,0,1,19,0,0,17,17,1,1,1,0,1,/'
reject_changed_observation mixedRuntime 'losing the first delivered reminder' 's/\[20,1,0,1,20,0,0,18,18,1,1,1,1,1,/[20,1,0,1,20,0,0,18,18,1,1,1,1,0,/'
reject_changed_observation mixedRuntime 'reporting second measurement failure on no site' 's/\[26,1,0,1,26,26,7,23,23,1,/[26,1,0,1,26,26,0,23,23,1,/'
reject_changed_observation mixedRuntime 'calling the second adapter at the guard' 's/\[31,1,0,1,31,0,0,28,28,1,/[31,1,0,1,31,0,0,28,28,2,/'
reject_changed_observation mixedRuntime 'losing the admitted second ask' 's/\[32,1,0,2,32,0,0,29,29,2,/[32,1,0,2,32,0,0,29,29,1,/'
reject_changed_observation mixedRuntime 'reserving before the reserve site' 's/\[36,1,0,2,36,0,0,32,32,2,1,1,1,1,0,/[36,1,0,2,36,0,0,32,32,2,1,1,1,1,1,/'
reject_changed_observation mixedRuntime 'performing at the reserve site' 's/\[37,1,0,2,37,0,0,33,33,2,1,1,1,1,1,0,/[37,1,0,2,37,0,0,33,33,2,1,1,1,1,1,1,/'
reject_changed_observation mixedRuntime 'settling merely performed work' 's/\[38,1,0,2,38,0,0,34,34,2,1,/[38,1,0,2,38,0,0,34,34,2,2,/'
reject_changed_observation mixedRuntime 'losing the second settled charge' 's/\[39,1,0,2,39,0,0,35,35,2,2,/[39,1,0,2,39,0,0,35,35,2,1,/'
reject_changed_observation mixedRuntime 'delivering past the final guard' 's/\[40,1,0,2,40,0,0,36,36,2,2,2,1,/[40,1,0,2,40,0,0,36,36,2,2,2,2,/'
reject_changed_observation mixedRuntime 'failing at exactly sufficient fuel' 's/\[41,0,1,2,41,0,0,37,37,2,/[41,1,1,2,41,0,0,37,37,2,/'
reject_changed_observation mixedRuntime 'losing publication with excess capacity' 's/\[384,0,1,2,41,0,0,37,37,2,/[384,0,0,2,41,0,0,37,37,2,/'
reject_changed_observation privateHandles 'binding no object on open' 's/\[0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1\]/[0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation privateHandles 'keeping the finished turn active' 's/\[0,18,5,3,5,0,1,0,0,0,1,0,0,0,0,/[0,18,5,3,5,0,1,0,0,0,1,0,0,0,1,/'
reject_changed_observation privateHandles 'leaving the finalized view reusable' 's/\[0,19,6,1,6,0,1,1,1,0,0,1,1,0,0,0,/[0,19,6,1,6,0,1,1,1,0,0,1,1,0,0,1,/'
reject_changed_observation privateHandles 'failing to consume delivery authority' 's/\[0,20,7,4,7,1,0,0,0,1,0,0,1,0,0,0,0,/[0,20,7,4,7,1,0,0,0,1,0,0,1,0,0,0,1,/'
reject_changed_observation privateHandles 'reusing an old turn' 's/\[0,21,2,1,2,1,0,0,0,0,0,0,0,1,1,0,0,2,1\]/[0,21,2,1,2,1,0,0,0,0,0,0,0,1,1,0,0,2,0]/'
reject_changed_observation privateHandles 'invoking the adapter at the turn ceiling' 's/\[1,20,7,5,0,1,0,0,0,0,/[1,20,7,5,7,1,0,0,0,0,/'
reject_changed_observation privateHandles 'calling delivery without finalization' 's/\[2,19,7,103,0,1,0,0,0,1,/[2,19,7,103,7,1,0,0,0,1,/'
reject_changed_observation privateHandles 'accepting a second finish' 's/\[3,20,6,103,0,0,1,1,1,0,/[3,20,6,1,0,0,1,1,1,0,/'
reject_changed_observation privateHandles 'repeating a consumed delivery' 's/\[4,21,7,103,0,1,0,0,0,1,/[4,21,7,103,7,1,0,0,0,1,/'
reject_changed_observation privateHandles 'asking before begin' 's/\[5,21,4,103,0,0,1,1,1,0,/[5,21,4,103,4,0,1,1,1,0,/'
reject_changed_observation privateHandles 'aliasing a decoy session' 's/\[6,21,7,103,0,2,0,0,0,1,/[6,21,7,103,0,1,0,0,0,1,/'
reject_changed_observation privateHandles 'retaining the token after a foreign comparison' 's/\[6,21,7,103,0,2,0,0,0,1,0,0,1,0,0,0,0,/[6,21,7,103,0,2,0,0,0,1,0,0,1,0,0,0,1,/'
reject_changed_observation privateHandles 'rejecting the original session with a spare object' 's/\[7,21,7,4,7,1,0,0,0,1,/[7,21,7,103,7,1,0,0,0,1,/'
reject_changed_observation privateHandles 'accepting a stale same-turn view serial' 's/\[8,14,4,103,0,0,1,1,2,0,/[8,14,4,103,0,0,1,1,1,0,/'
reject_changed_observation privateHandles 'rejecting the newest same-turn view' 's/\[9,14,4,2,4,0,1,1,1,0,/[9,14,4,103,4,0,1,1,1,0,/'
reject_changed_observation foregroundAdmission 'shifting budget to recheck without changing either stripped track' 's/\[1,4,4,1,1,0,1,1,1,100,0,1,1,0,0,1,1,1,1,0,0,0,0,9\]/[1,4,4,1,1,0,1,1,1,100,0,1,1,0,0,1,1,1,1,0,0,0,0,19]/'
reject_changed_observation foregroundAdmission 'inventing a delivery callback at the one-turn bound' 's/\[1,2,49,19,0,0,0,1,1,1,1,2,1,1,1,1,27,0,1,1,1,1,1\]/[1,2,49,11,0,0,0,1,1,1,1,2,1,1,1,1,27,0,1,1,1,1,1]/'
reject_changed_observation foregroundAdmission 'losing the first debit at completion' 's/\[1,4,14,5,2,0,0,3,0,100,54,4,5,2,2,1,1,1,1,2,0,0,0,95\]/[1,4,14,5,2,0,0,3,0,100,27,4,5,2,2,1,1,1,1,2,0,0,0,95]/'
reject_changed_observation foregroundAdmission 'rebinding the second logical request to the first' 's/\[1,4,12,3,0,0,0,1,1,100,27,3,3,2,1,1,1,1,1,1,0,0,1,78\]/[1,4,12,3,0,0,0,1,1,100,27,3,3,1,1,1,1,1,1,1,0,0,1,78]/'
reject_changed_observation foregroundAdmission 'attributing the second peer response to the prior attempt' 's/\[1,4,13,4,200,0,0,1,0,100,27,3,3,2,1,1,1,1,0,1,2,2,1,79\]/[1,4,13,4,200,0,0,1,0,100,27,3,3,2,1,1,1,1,0,1,1,2,1,79]/'
reject_changed_observation foregroundAdmission 'reusing the first queue visit at completion' 's/\[1,4,101,11,22,41,0,0,1,1,3,5,2,2,2,2,54,1,3,1,2,2,2\]/[1,4,101,11,22,20,0,0,1,1,3,5,2,2,2,2,54,1,3,1,2,2,2]/'
reject_changed_observation foregroundAdmission 'claiming the command already installed a goal' 's/\[0,3,1,1,1,0,1,0,0,0,/[0,3,1,1,1,0,1,1,0,0,/'
reject_changed_observation foregroundAdmission 'saving user text before turn admission' 's/\[0,3,2,1,1,0,1,1,1,54,0,0,/[0,3,2,1,1,0,1,1,1,54,0,1,/'
reject_changed_observation foregroundAdmission 'losing the saved objective' 's/\[0,3,3,2,0,0,0,1,1,54,0,1,1,0,0,1,1,1,/[0,3,3,2,0,0,0,1,1,54,0,1,1,0,0,1,1,0,/'
reject_changed_observation foregroundAdmission 'charging native retry twice' 's/\[0,3,9,5,1,0,0,1,1,54,27,2,2,1,1,/[0,3,9,5,1,0,0,1,1,54,27,2,2,1,2,/'
reject_changed_observation foregroundAdmission 'moving budget to recheck' 's/\[1,3,4,1,1,0,1,1,1,54,0,1,1,0,0,1,1,1,1,0,0,0,0,9\]/[1,3,4,1,1,0,1,1,1,54,0,1,1,0,0,1,1,1,1,0,0,0,0,19]/'
reject_changed_observation foregroundAdmission 'moving recheck to budget' 's/\[1,3,5,1,1,0,1,1,1,54,0,1,1,0,0,1,1,1,1,0,0,0,0,19\]/[1,3,5,1,1,0,1,1,1,54,0,1,1,0,0,1,1,1,1,0,0,0,0,9]/'
reject_changed_observation foregroundAdmission 'omitting the pre-send model entry' 's/\[1,3,6,3,0,0,0,1,1,54,0,1,1,1,/[1,3,6,3,0,0,0,1,1,54,0,1,1,0,/'
reject_changed_observation foregroundAdmission 'posting a rejected attempt' 's/\[1,3,7,4,503,0,0,1,0,54,0,1,1,1,0,/[1,3,7,4,503,0,0,1,0,54,0,1,1,1,1,/'
reject_changed_observation foregroundAdmission 'hiding the rejected response' 's/\[1,3,7,4,503,0,0,1,0,54,/[1,3,7,4,200,0,0,1,0,54,/'
reject_changed_observation foregroundAdmission 'advancing logical identity on retry' 's/\[1,3,8,4,200,0,0,1,0,54,0,1,1,1,0,1,1,1,0,0,2,1,/[1,3,8,4,200,0,0,1,0,54,0,1,1,1,0,1,1,1,0,0,2,2,/'
reject_changed_observation foregroundAdmission 'using the previous billing stamp' 's/\[1,3,9,5,1,0,0,1,1,54,27,2,2,1,1,1,1,1,1,2,/[1,3,9,5,1,0,0,1,1,54,27,2,2,1,1,1,1,1,1,1,/'
reject_changed_observation foregroundAdmission 'inventing a known lifetime cost' 's/\[1,3,10,1,1,0,0,1,1,54,/[1,3,10,1,1,0,1,1,1,54,/'
reject_changed_observation foregroundAdmission 'refunding before the reminder check' 's/\[1,3,10,1,1,0,0,1,1,54,27,/[1,3,10,1,1,0,0,1,1,54,0,/'
reject_changed_observation foregroundAdmission 'losing the reminder generation' 's/\[1,3,11,1,1,0,0,1,1,54,27,3,/[1,3,11,1,1,0,0,1,1,54,27,2,/'
reject_changed_observation foregroundAdmission 'issuing an unbound second request' 's/\[1,3,13,3,0,0,0,1,1,54,27,3,3,2,1,1,1,1,1,1,0,0,1,/[1,3,13,3,0,0,0,1,1,54,27,3,3,2,1,1,1,1,1,1,0,0,0,/'
reject_changed_observation foregroundAdmission 'reusing a physical attempt number' 's/\[1,3,14,4,200,0,0,1,0,54,27,3,3,2,1,1,1,1,0,1,3,/[1,3,14,4,200,0,0,1,0,54,27,3,3,2,1,1,1,1,0,1,2,/'
reject_changed_observation foregroundAdmission 'replacing exact exhaustion with completion' 's/\[1,3,15,5,1,0,0,2,0,54,/[1,3,15,5,1,0,0,3,0,54,/'
reject_changed_observation foregroundAdmission 'dropping the second posting' 's/\[1,3,15,5,1,0,0,2,0,54,54,4,4,2,2,/[1,3,15,5,1,0,0,2,0,54,54,4,4,2,1,/'
reject_changed_observation foregroundDecision 'skipping an eligible queue sample' 's/\[0,0,1,1,1,27,1,2,0,0,/[0,0,1,1,1,27,0,2,0,0,/'
reject_changed_observation foregroundDecision 'reading a TUI queue in plain chat' 's/\[0,0,1,1,1,27,1,2,0,0,/[0,0,1,1,1,27,1,1,0,0,/'
reject_changed_observation foregroundDecision 'losing a pending message' 's/\[0,0,1,1,1,27,1,2,0,0,/[0,0,1,1,1,27,1,2,1,0,/'
reject_changed_observation foregroundDecision 'inventing a channel receive' 's/\[0,0,1,1,1,27,1,2,0,0,0,/[0,0,1,1,1,27,1,2,0,0,1,/'
reject_changed_observation foregroundDecision 'dispatching despite queued input' 's/\[0,0,1,1,1,27,1,2,0,0,0,1,/[0,0,1,1,1,27,1,2,0,0,0,2,/'
reject_changed_observation foregroundDecision 'dispatching from a stopped goal' 's/\[0,0,1,1,1,27,1,2,0,0,0,1,2,/[0,0,1,1,1,27,1,2,0,0,0,1,1,/'
reject_changed_observation foregroundDecision 'saving despite cancellation' 's/\[0,0,1,1,1,27,1,2,0,0,0,1,2,1,/[0,0,1,1,1,27,1,2,0,0,0,1,2,2,/'
reject_changed_observation foregroundDecision 'treating unknown cost as known' 's/\[0,0,1,1,1,27,1,2,0,0,0,1,2,1,1,0,0,0,/[0,0,1,1,1,27,1,2,0,0,0,1,2,1,1,0,0,1,/'
reject_changed_observation foregroundDecision 'polling after native exhaustion' 's/\[0,1,1,1,2,27,0,0,0,0,/[0,1,1,1,2,27,1,0,0,0,/'
reject_changed_observation foregroundDecision 'dropping a physical retry' 's/\[0,3,1,2,1,27,1,2,0,0,/[0,3,1,1,1,27,1,2,0,0,/'
reject_changed_observation foregroundDecision 'substituting a reached cap for remaining credit' 's/\[0,6,1,1,1,27,1,2,0,0,0,1,2,1,1,1,4,/[0,6,1,1,1,27,1,2,0,0,0,1,2,1,1,1,3,/'
reject_changed_observation foregroundDecision 'using the prior ledger at continuation' 's/\[0,6,1,1,1,27,1,2,0,0,0,1,2,1,1,1,4,1,3,/[0,6,1,1,1,27,1,2,0,0,0,1,2,1,1,1,4,1,0,/'
reject_changed_observation foregroundDecision 'losing the successful reminder write' 's/\[0,6,1,1,1,27,1,2,0,0,0,1,2,1,1,1,4,1,3,1,/[0,6,1,1,1,27,1,2,0,0,0,1,2,1,1,1,4,1,3,0,/'
reject_changed_observation foregroundDecision 'permitting equality with the cap' 's/\[0,7,1,1,1,27,1,2,0,0,0,1,2,1,3,/[0,7,1,1,1,27,1,2,0,0,0,1,2,1,1,/'
reject_changed_observation foregroundDecision 'queuing a reminder on denial' 's/\[0,7,1,1,1,27,1,2,0,0,0,1,2,1,3,1,3,1,3,0,0,0,/[0,7,1,1,1,27,1,2,0,0,0,1,2,1,3,1,3,1,3,0,0,1,/'
reject_changed_observation foregroundDecision 'skipping the Sigil post-stop queue sample' 's/\[1,0,2,2,2,54,1,2,0,0,/[1,0,2,2,2,54,0,2,0,0,/'
reject_changed_observation foregroundDecision 'checking cancellation past inactive status' 's/\[1,0,2,2,2,54,1,2,0,0,0,1,1,0,/[1,0,2,2,2,54,1,2,0,0,0,1,1,1,/'
reject_changed_observation foregroundDecision 'sampling beyond the turn ceiling' 's/\[1,2,1,1,1,27,0,0,0,0,/[1,2,1,1,1,27,1,0,0,0,/'
reject_changed_observation foregroundDecision 'discarding a successful continuation' 's/\[1,6,1,1,1,27,1,2,0,0,0,1,2,1,1,1,4,1,3,1,0,1,1,/[1,6,1,1,1,27,1,2,0,0,0,1,2,1,1,1,4,1,3,1,0,1,0,/'
reject_changed_observation foregroundDecision 'parking an exhausted spending limit as paused' 's/\[1,7,1,1,1,27,1,2,0,0,0,1,2,1,3,1,3,1,3,0,0,0,0,5,5,/[1,7,1,1,1,27,1,2,0,0,0,1,2,1,3,1,3,1,3,0,0,0,0,5,4,/'
reject_changed_observation foregroundDecision 'masking a reached cap as success' 's/\[1,7,1,1,1,27,1,2,0,0,0,1,2,1,3,1,3,1,3,0,0,0,0,5,5,2\]/[1,7,1,1,1,27,1,2,0,0,0,1,2,1,3,1,3,1,3,0,0,0,0,5,5,1]/'
reject_changed_observation forkCustody 'saving the temporary parent limit' 's/\[0,0,20000,1,1,1,1,0,1,0,/[0,0,1000000,1,1,1,1,0,1,0,/'
reject_changed_observation forkCustody 'reusing the parent record' 's/\[0,0,20000,1,1,1,1,0,1,0,/[0,0,20000,0,1,1,1,0,1,0,/'
reject_changed_observation forkCustody 'sharing the provider identity' 's/\[0,0,20000,1,1,1,1,0,1,0,/[0,0,20000,1,0,1,1,0,1,0,/'
reject_changed_observation forkCustody 'truncating the copied journal' 's/\[0,0,20000,1,1,1,1,0,1,0,/[0,0,20000,1,1,0,1,0,1,0,/'
reject_changed_observation forkCustody 'losing the copied stamp' 's/\[0,0,20000,1,1,1,1,0,1,0,/[0,0,20000,1,1,1,0,0,1,0,/'
reject_changed_observation forkCustody 'dispatching at the inherited cap' 's/\[0,0,20000,1,1,1,1,0,1,0,/[0,0,20000,1,1,1,1,1,1,0,/'
reject_changed_observation forkCustody 'issuing a stamp without a reply' 's/\[0,0,20000,1,1,1,1,0,1,0,/[0,0,20000,1,1,1,1,0,1,1,/'
reject_changed_observation forkCustody 'leaking the parent Bash grant' 's/\[0,0,20000,1,1,1,1,0,1,0,1,1,/[0,0,20000,1,1,1,1,0,1,0,1,0,/'
reject_changed_observation forkCustody 'changing parent state on a child refusal' 's/\[0,0,20000,1,1,1,1,0,1,0,1,1,1,/[0,0,20000,1,1,1,1,0,1,0,1,1,0,/'
reject_changed_observation forkCustody 'refusing an eligible child request' 's/\[0,1,40000,1,1,1,1,1,0,1,/[0,1,40000,1,1,1,1,0,0,1,/'
reject_changed_observation forkCustody 'reusing the copied billing key' 's/\[0,1,40000,1,1,1,1,1,0,1,/[0,1,40000,1,1,1,1,1,0,0,/'
reject_changed_observation forkCustody 'copying the paused goal into the child' 's/\[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,/[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,1,/'
reject_changed_observation forkCustody 'charging inherited usage to a new goal' 's/\[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,/[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,27,/'
reject_changed_observation forkCustody 'resetting inherited spending' 's/\[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,/[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,0,/'
reject_changed_observation forkCustody 'losing the new child journal entry' 's/\[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,2,2,/[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,2,1,/'
reject_changed_observation forkCustody 'double charging child goal usage' 's/\[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,2,2,2,27,/[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,2,2,2,54,/'
reject_changed_observation forkCustody 'discarding the parent charge at settlement' 's/\[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,2,2,2,27,1,30000,/[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,2,2,2,27,1,10000,/'
reject_changed_observation forkCustody 'mistaking unavailable cost for a reached limit' 's/\[0,2,0,1,1,1,1,0,2,0,/[0,2,0,1,1,1,1,0,1,0,/'
reject_changed_observation forkCustody 'allowing capped reopen after incomplete pricing' 's/\[0,3,0,1,1,1,1,1,0,1,1,/[0,3,0,1,1,1,1,1,0,1,0,/'
reject_changed_observation forkCustody 'restoring price completeness with one priced reply' 's/\[0,3,0,1,1,1,1,1,0,1,1,1,1,1,1,1,27,0,0,0,0,0,1,1,0,0,0,0,0,0,0,2,2,2,27,0,/[0,3,0,1,1,1,1,1,0,1,1,1,1,1,1,1,27,0,0,0,0,0,1,1,0,0,0,0,0,0,0,2,2,2,27,1,/'
reject_changed_observation forkCustody 'losing the child graph receipt' 's/\[1,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,2,2,2,27,1,30000,1,1,2,/[1,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,2,2,2,27,1,30000,1,1,1,/'
reject_changed_observation forkCustody 'losing the known subtotal on reopen' 's/\[1,3,0,1,1,1,1,1,0,1,1,1,1,1,1,1,27,0,0,0,0,1,1,1,0,0,0,0,0,0,1,2,2,2,27,0,10000,1,1,2,2,2,2,27,0,10000,/[1,3,0,1,1,1,1,1,0,1,1,1,1,1,1,1,27,0,0,0,0,1,1,1,0,0,0,0,0,0,1,2,2,2,27,0,10000,1,1,2,2,2,2,27,0,0,/'
reject_changed_observation forkCustody 'billing the copied prefix twice' 's/\[0,0,20000,1,1,1,1,0,1,0,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,1,/[0,0,20000,1,1,1,1,0,1,0,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,2,/'
reject_changed_observation forkCustody 'losing the original price globally' 's/\[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,2,2,2,27,1,30000,1,1,0,2,2,2,27,1,30000,1,1,0,2,30000,/[0,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,0,1,1,0,0,1,20000,0,0,0,2,2,2,27,1,30000,1,1,0,2,2,2,27,1,30000,1,1,0,2,10000,/'
reject_changed_observation forkCustody 'hiding an unpriced call in statistics' 's/\[0,2,0,1,1,1,1,0,2,0,1,1,1,1,1,1,27,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,1,/[0,2,0,1,1,1,1,0,2,0,1,1,1,1,1,1,27,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,/'
reject_changed_observation forkCustody 'dropping a contributing archive' 's/\[0,3,0,1,1,1,1,1,0,1,1,1,1,1,1,1,27,0,0,0,0,0,1,1,0,0,0,0,0,0,0,2,2,2,27,0,10000,1,1,0,2,2,2,27,0,10000,1,1,0,2,10000,1,2,/[0,3,0,1,1,1,1,1,0,1,1,1,1,1,1,1,27,0,0,0,0,0,1,1,0,0,0,0,0,0,0,2,2,2,27,0,10000,1,1,0,2,2,2,27,0,10000,1,1,0,2,10000,1,1,/'
reject_changed_observation forkCustody 'billing a copied row without the parent archive' 's/\[1,0,20000,1,1,1,1,0,1,0,1,1,1,1,1,1,27,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,1,20000,0,1,0,/[1,0,20000,1,1,1,1,0,1,0,1,1,1,1,1,1,27,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,1,20000,0,1,1,/'
reject_changed_observation forkCustody 'using the child lifetime subtotal as new spending' 's/\[1,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,2,2,2,27,1,30000,1,1,2,2,2,2,27,1,30000,1,1,2,2,30000,0,2,1,10000,/[1,1,40000,1,1,1,1,1,0,1,1,1,1,1,1,1,27,1,20000,0,0,1,1,1,0,0,1,20000,0,0,1,2,2,2,27,1,30000,1,1,2,2,2,2,27,1,30000,1,1,2,2,30000,0,2,1,30000,/'
reject_changed_observation forkCustody 'reporting copied uncertainty as a new call' 's/\[1,3,0,1,1,1,1,1,0,1,1,1,1,1,1,1,27,0,0,0,0,1,1,1,0,0,0,0,0,0,1,2,2,2,27,0,10000,1,1,2,2,2,2,27,0,10000,1,1,2,2,10000,1,2,1,10000,0,/[1,3,0,1,1,1,1,1,0,1,1,1,1,1,1,1,27,0,0,0,0,1,1,1,0,0,0,0,0,0,1,2,2,2,27,0,10000,1,1,2,2,2,2,27,0,10000,1,1,2,2,10000,1,2,1,10000,1,/'
reject_changed_observation writerDispatch 'starting from a prior debit' 's/\[0,0,1,0,0,/[0,0,1,0,1,/'
reject_changed_observation writerDispatch 'ignoring the changed metadata' 's/\[0,1,1,0,0,0,1,/[0,1,1,0,0,0,0,/'
reject_changed_observation writerDispatch 'holding the session while editing' 's/\[1,0,1,0,0,0,1,1,/[1,0,1,0,0,0,1,0,/'
reject_changed_observation writerDispatch 'mistaking explicit resume for a reminder' 's/\[1,1,1,0,0,0,1,1,1,/[1,1,1,0,0,0,1,1,0,/'
reject_changed_observation writerDispatch 'dispatch without a lock' 's/\[0,1,1,0,0,0,1,1,1,1,/[0,1,1,0,0,0,1,1,1,0,/'
reject_changed_observation writerDispatch 'letting the busy terminal send' 's/\[0,0,1,0,0,0,1,1,1,1,1,/[0,0,1,0,0,0,1,1,1,1,2,/'
reject_changed_observation writerDispatch 'losing a refused draft' 's/\[1,0,1,0,0,0,1,1,1,1,1,1,/[1,0,1,0,0,0,1,1,1,1,1,0,/'
reject_changed_observation writerDispatch 'altering files on busy refusal' 's/\[1,1,1,0,0,0,1,1,1,1,1,1,1,/[1,1,1,0,0,0,1,1,1,1,1,1,0,/'
reject_changed_observation writerDispatch 'losing the pending reservation' 's/\[0,1,1,0,0,0,1,1,1,1,1,1,1,1,/[0,1,1,0,0,0,1,1,1,1,1,1,1,0,/'
reject_changed_observation writerDispatch 'unlocking before interruption' 's/\[1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,/[1,1,1,0,0,0,1,1,1,1,1,1,1,1,0,/'
reject_changed_observation writerDispatch 'premature debit' 's/\[0,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,/[0,1,1,0,0,0,1,1,1,1,1,1,1,1,1,1,/'
reject_changed_observation writerDispatch 'reporting tool completion without a reply' 's/\[0,0,1,0,0,0,1,1,1,1,1,1,1,0,1,0,0,/[0,0,1,0,0,0,1,1,1,1,1,1,1,0,1,0,1,/'
reject_changed_observation writerDispatch 'billing a lost request' 's/\[1,0,1,0,0,0,1,1,1,1,1,1,1,0,1,0,0,0,/[1,0,1,0,0,0,1,1,1,1,1,1,1,0,1,0,0,1,/'
reject_changed_observation writerDispatch 'replacing the billing stamp' 's/\[1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,/[1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,0,/'
reject_changed_observation writerDispatch 'losing cached reads' 's/\[0,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,80,/[0,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,0,/'
reject_changed_observation writerDispatch 'adding cache writes to the goal' 's/\[1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,80,5,7,27,/[1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,80,5,7,32,/'
reject_changed_observation writerDispatch 'retaining the writer after cancellation' 's/\[1,0,1,0,0,0,1,1,1,1,1,1,1,0,1,0,0,0,0,0,0,0,0,0,1,1,/[1,0,1,0,0,0,1,1,1,1,1,1,1,0,1,0,0,0,0,0,0,0,0,0,1,0,/'
reject_changed_observation writerDispatch 'automatic continuation after Esc' 's/\[0,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,80,5,7,27,1,1,0,/[0,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,80,5,7,27,1,1,1,/'
reject_changed_observation writerDispatch 'billing again on reopen' 's/\[1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,80,5,7,27,1,1,0,1,/[1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,80,5,7,27,1,1,0,2,/'
reject_changed_observation writerDispatch 'refunding on reopen' 's/\[0,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,80,5,7,27,1,1,0,1,27\]/[0,1,1,0,0,0,1,1,1,1,1,1,1,1,1,0,1,1,1,100,80,5,7,27,1,1,0,1,0]/'
reject_changed_observation foregroundFuel 'losing one reported summary part' 's/\[46,256,1,0,255,/[45,256,1,0,255,/'
reject_changed_observation foregroundFuel 'charging a nonexistent edit visit' 's/\[46,256,1,0,255,/[46,257,1,0,255,/'
reject_changed_observation foregroundFuel 'mistaking activation exhaustion for success' 's/\[46,256,1,0,255,/[46,256,0,0,255,/'
reject_changed_observation foregroundFuel 'publishing an answer after exhaustion' 's/\[46,256,1,0,255,/[46,256,1,1,255,/'
reject_changed_observation foregroundFuel 'advancing the queue before finalization' 's/\[42,254,0,1,235,/[42,254,0,1,234,/'
reject_changed_observation foregroundFuel 'suppressing the admitted second Begin' 's/\[46,256,1,0,255,256,/[46,256,1,0,255,0,/'
reject_changed_observation foregroundFuel 'misplacing the first foreground send' 's/\[42,254,0,1,235,236,228,/[42,254,0,1,235,236,227,/'
reject_changed_observation foregroundFuel 'sending after exhausted activation fuel' 's/\[46,256,1,0,255,256,248,0,/[46,256,1,0,255,256,248,267,/'
reject_changed_observation foregroundFuel 'dropping the final admitted send' 's/\[42,254,0,1,235,236,228,247,/[42,254,0,1,235,236,228,0,/'
reject_changed_observation foregroundFuel 'losing the saved reminder' 's/\[46,256,1,0,255,256,248,0,4,/[46,256,1,0,255,256,248,0,3,/'
reject_changed_observation foregroundFuel 'offering a shell to the resumed goal' 's/\[46,256,1,0,255,256,248,0,4,2,/[46,256,1,0,255,256,248,0,4,3,/'
reject_changed_observation foregroundFuel 'confusing turn count with send count' 's/\[46,256,1,0,255,256,248,0,4,2,1,/[46,256,1,0,255,256,248,0,4,2,2,/'
reject_changed_observation foregroundFuel 'doubling the reminder' 's/\[42,254,0,1,235,236,228,247,4,2,2,1,/[42,254,0,1,235,236,228,247,4,2,2,2,/'
reject_changed_observation foregroundFuel 'treating summary calls as foreground calls' 's/\[42,254,0,1,235,236,228,247,4,2,2,1,3,/[42,254,0,1,235,236,228,247,4,2,2,1,45,/'
reject_changed_observation foregroundFuel 'dropping the seed from lifetime usage' 's/\[46,256,1,0,255,256,248,0,4,2,1,1,2,48,/[46,256,1,0,255,256,248,0,4,2,1,1,2,47,/'
reject_changed_observation foregroundFuel 'posting for a Begin alone' 's/\[46,256,1,0,255,256,248,0,4,2,1,1,2,48,/[46,256,1,0,255,256,248,0,4,2,1,1,2,49,/'
reject_changed_observation foregroundFuel 'billing the pre-goal seed to the goal' 's/\[42,254,0,1,235,236,228,247,4,2,2,1,3,45,1188,/[42,254,0,1,235,236,228,247,4,2,2,1,3,45,1215,/'
reject_changed_observation foregroundFuel 'refunding a summary after activation exhaustion' 's/\[46,256,1,0,255,256,248,0,4,2,1,1,2,48,1269,/[46,256,1,0,255,256,248,0,4,2,1,1,2,48,1242,/'
reject_changed_observation foregroundFuel 'suppressing the activation error result' 's/\[46,256,1,0,255,256,248,0,4,2,1,1,2,48,1269,1\]/[46,256,1,0,255,256,248,0,4,2,1,1,2,48,1269,0]/'
reject_changed_observation foregroundFuel 'failing the last successful turn' 's/\[42,254,0,1,235,236,228,247,4,2,2,1,3,45,1188,0\]/[42,254,0,1,235,236,228,247,4,2,2,1,3,45,1188,1]/'
reject_changed_observation writerPair 'losing writer custody at the second POST' 's/\[1,1,1,0,1,/[1,1,1,0,0,/'
reject_changed_observation writerPair 'omitting the first charge before continuation' 's/\[0,1,1,0,1,1,/[0,1,1,0,1,0,/'
reject_changed_observation writerPair 'billing the entire input to the goal' 's/\[1,1,1,0,1,1,27,/[1,1,1,0,1,1,107,/'
reject_changed_observation writerPair 'misbinding the first usage request' 's/\[0,1,1,0,1,1,27,1,/[0,1,1,0,1,1,27,2,/'
reject_changed_observation writerPair 'losing the saved reminder prefix' 's/\[1,1,1,0,1,1,27,1,3,/[1,1,1,0,1,1,27,1,2,/'
reject_changed_observation writerPair 'using an uncharged reminder' 's/\[0,1,1,0,1,1,27,1,3,2,73,/[0,1,1,0,1,1,27,1,3,2,100,/'
reject_changed_observation writerPair 'admitting a contending terminal' 's/\[1,1,1,0,1,1,27,1,3,2,73,1,/[1,1,1,0,1,1,27,1,3,2,73,0,/'
reject_changed_observation writerPair 'discarding the retry draft' 's/\[0,1,1,0,1,1,27,1,3,2,73,1,1,/[0,1,1,0,1,1,27,1,3,2,73,1,0,/'
reject_changed_observation writerPair 'editing the live owner record on busy' 's/\[1,1,1,0,1,1,27,1,3,2,73,1,1,1,/[1,1,1,0,1,1,27,1,3,2,73,1,1,0,/'
reject_changed_observation writerPair 'losing custody before completion' 's/\[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,/[0,1,1,0,1,1,27,1,3,2,73,1,1,1,0,/'
reject_changed_observation writerPair 'keeping a stale lock on completion' 's/\[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,/[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,0,/'
reject_changed_observation writerPair 'sending a third request' 's/\[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,/[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,3,/'
reject_changed_observation writerPair 'aliasing the second reply to the first request' 's/\[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,/[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,1,/'
reject_changed_observation writerPair 'reusing a billing stamp' 's/\[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,/[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,0,/'
reject_changed_observation writerPair 'losing the second debit' 's/\[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,/[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,1,/'
reject_changed_observation writerPair 'duplicating the continuation' 's/\[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,/[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,2,/'
reject_changed_observation writerPair 'executing an ungranted shell' 's/\[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,/[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,1,/'
reject_changed_observation writerPair 'losing completion' 's/\[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,/[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,0,/'
reject_changed_observation writerPair 'reusing the first reading for both debits' 's/\[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,38,/[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,54,/'
reject_changed_observation writerPair 'ignoring completed status on retry' 's/\[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,38,0,1,/[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,38,0,0,/'
reject_changed_observation writerPair 'mutating the published record on retry' 's/\[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,38,1,1,1,/[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,38,1,1,0,/'
reject_changed_observation writerPair 'losing the first debit on reopen' 's/\[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,38,0,1,1,3,2,38,/[0,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,38,0,1,1,3,2,11,/'
reject_changed_observation writerPair 'changing billing identity on reopen' 's/\[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,38,1,1,1,3,2,38,1\]/[1,1,1,0,1,1,27,1,3,2,73,1,1,1,1,1,2,2,1,2,1,1,0,1,38,1,1,1,3,2,38,0]/'
reject_changed_observation mixedRestart 'erasing one of the first two replies on reopen' 's/\[0,1,4,2,2,0,2,5,/[0,1,4,2,2,0,2,3,/'
reject_changed_observation mixedRestart 'restarting before user action' 's/\[0,1,5,2,2,/[0,1,5,3,2,/'
reject_changed_observation mixedRestart 'committing the third charge at dispatch' 's/\[0,1,6,3,2,1,4,6,1,1,2,/[0,1,6,3,2,1,4,6,1,1,3,/'
reject_changed_observation mixedRestart 'dropping the merged tool on resume' 's/\[0,1,6,3,2,1,4,6,/[0,1,6,3,2,1,4,4,/'
reject_changed_observation mixedRestart 'inventing a recovered request association' 's/\[0,1,7,3,3,1,4,8,2,1,3,84,2,1,3,1,0,/[0,1,7,3,3,1,4,8,2,1,3,84,2,1,3,1,2,/'
reject_changed_observation mixedRestart 'losing the third request association' 's/\[0,1,7,3,3,1,4,8,2,1,3,84,2,1,3,1,0,3,/[0,1,7,3,3,1,4,8,2,1,3,84,2,1,3,1,0,0,/'
reject_changed_observation mixedRestart 'reversing the two recovered charges' 's/\[0,1,8,3,3,1,5,8,2,1,3,84,2,1,3,1,0,3,123,/[0,1,8,3,3,1,5,8,2,1,3,84,2,1,3,1,0,3,213,/'
reject_changed_observation mixedRestart 'duplicating a reminder during explicit restart' 's/\[0,1,8,3,3,1,5,8,2,1,3,84,2,1,3,1,0,3,123,1,/[0,1,8,3,3,1,5,8,2,1,3,84,2,1,3,1,0,3,123,2,/'
reject_changed_observation mixedRestart 'losing a recorded result' 's/\[0,4,4,2,2,0,2,5,0,2,/[0,4,4,2,2,0,2,5,0,1,/'
reject_changed_observation mixedRestart 'charging pending usage twice on the next open' 's/\[0,4,5,2,2,0,3,5,0,2,2,55,/[0,4,5,2,2,0,3,5,0,2,2,83,/'
reject_changed_observation mixedRestart 'claiming a result-end marker at a recorded-only cut' 's/\[0,4,6,3,2,1,4,6,1,2,2,55,0,1,2,1,0,0,12,1,1,0,/[0,4,6,3,2,1,4,6,1,2,2,55,0,1,2,1,0,0,12,1,1,1,/'
reject_changed_observation mixedRestart 'erasing the prior balance on restart' 's/\[0,4,7,3,3,1,4,8,2,2,3,84,/[0,4,7,3,3,1,4,8,2,2,3,29,/'
reject_changed_observation mixedRestart 'reissuing a completed third call' 's/\[0,4,8,3,3,/[0,4,8,4,3,/'
reject_changed_observation mixedRestart 'downgrading a committed completion' 's/\[0,8,4,2,2,0,3,5,0,2,2,55,2,/[0,8,4,2,2,0,3,5,0,2,2,55,1,/'
reject_changed_observation mixedRestart 'forgetting the original second request number' 's/\[0,8,5,2,2,0,4,5,0,2,2,55,2,1,2,1,2,/[0,8,5,2,2,0,4,5,0,2,2,55,2,1,2,1,0,/'
reject_changed_observation mixedRestart 'using running status as restart permission' 's/\[0,8,7,2,2,0,5,5,0,2,2,55,2,1,2,1,2,0,12,1,1,1,1,0,0,1,/[0,8,7,2,2,0,5,5,0,2,2,55,2,1,2,1,2,0,12,1,1,1,1,0,0,0,/'
reject_changed_observation mixedRestart 'charging a request on completed retry' 's/\[0,8,8,2,2,0,6,5,0,2,2,55,2,1,2,/[0,8,8,2,2,0,6,5,0,2,2,55,2,1,3,/'
reject_changed_observation mixedRestart 'executing an unrecorded tool after crash' 's/\[1,1,4,2,2,0,2,5,0,1,2,55,1,0,/[1,1,4,2,2,0,2,5,0,1,2,55,1,1,/'
reject_changed_observation mixedRestart 'synthesizing a user command on clean reopen' 's/\[1,1,5,2,2,0,/[1,1,5,2,2,1,/'
reject_changed_observation mixedRestart 'inventing the third response at send' 's/\[1,1,6,3,2,/[1,1,6,3,3,/'
reject_changed_observation mixedRestart 'losing graph completion on restart' 's/\[1,1,7,3,3,1,4,8,2,1,3,84,2,1,3,1,0,3,123,1,1,1,1,1,/[1,1,7,3,3,1,4,8,2,1,3,84,2,1,3,1,0,3,123,1,1,1,1,0,/'
reject_changed_observation mixedRestart 'allowing a repeated resume' 's/\[1,1,8,3,3,1,5,8,2,1,3,84,2,1,3,1,0,3,123,1,1,1,1,1,1,1,/[1,1,8,3,3,1,5,8,2,1,3,84,2,1,3,1,0,3,123,1,1,1,1,1,1,0,/'
reject_changed_observation mixedRestart 'deleting the repair entry' 's/\[1,4,4,2,2,0,2,5,0,2,2,55,1,1,2,1,0,0,12,1,1,0,1,/[1,4,4,2,2,0,2,5,0,2,2,55,1,1,2,1,0,0,12,1,1,0,0,/'
reject_changed_observation mixedRestart 'losing the second debit at graph restart' 's/\[1,4,7,3,3,1,4,8,2,2,3,84,2,2,3,/[1,4,7,3,3,1,4,8,2,2,3,84,2,2,2,/'
reject_changed_observation mixedRestart 'emitting an unauthorized graph result' 's/\[1,8,8,2,2,0,6,5,0,2,2,55,2,1,2,1,2,0,12,1,1,1,1,0,0,/[1,8,8,2,2,0,6,5,0,2,2,55,2,1,2,1,2,0,12,1,1,1,1,0,1,/'
reject_changed_observation foregroundProducer 'billing the first failed POST' 's/\[1,1,503,1,0,2,1,13,29,30,0,0,0,0,0,0,0,/[1,1,503,1,0,2,1,13,29,30,0,0,0,0,0,0,1,/'
reject_changed_observation foregroundProducer 'accepting a 503 as an HTTP success' 's/\[1,1,503,1,0,/[1,1,200,1,0,/'
reject_changed_observation foregroundProducer 'classifying the retried POST as a new turn' 's/\[2,1,200,1,0,/[2,2,200,1,0,/'
reject_changed_observation foregroundProducer 'allocating another ask on retry' 's/\[2,1,200,1,0,2,1,13,/[2,1,200,1,0,2,1,14,/'
reject_changed_observation foregroundProducer 'splitting one logical send into two' 's/\[2,1,200,1,0,2,1,13,29,/[2,1,200,1,0,2,1,13,30,/'
reject_changed_observation foregroundProducer 'receiving before the retried response' 's/\[2,1,200,1,0,2,1,13,29,31,32,/[2,1,200,1,0,2,1,13,29,31,30,/'
reject_changed_observation foregroundProducer 'booking ordinary text as a tool' 's/\[2,1,200,1,0,2,1,13,29,31,32,0,/[2,1,200,1,0,2,1,13,29,31,32,17,/'
reject_changed_observation foregroundProducer 'attributing the progress debit to the failed attempt' 's/\[2,1,200,1,0,2,1,13,29,31,32,0,0,18,43,0,1,2,/[2,1,200,1,0,2,1,13,29,31,32,0,0,18,43,0,1,1,/'
reject_changed_observation foregroundProducer 'journaling a failed attempt in place of progress' 's/\[2,1,200,1,0,2,1,13,29,31,32,0,0,18,43,0,1,2,1,2,/[2,1,200,1,0,2,1,13,29,31,32,0,0,18,43,0,1,2,1,1,/'
reject_changed_observation foregroundProducer 'inventing a second user prompt' 's/\[3,2,200,1,20,/[3,2,200,2,20,/'
reject_changed_observation foregroundProducer 'sending from the original prompt instead of the saved reminder' 's/\[3,2,200,1,20,/[3,2,200,1,0,/'
reject_changed_observation foregroundProducer 'reusing the first begin visit' 's/\[3,2,200,1,20,21,/[3,2,200,1,20,2,/'
reject_changed_observation foregroundProducer 'dropping one saved input item' 's/\[3,2,200,1,20,21,3,/[3,2,200,1,20,21,2,/'
reject_changed_observation foregroundProducer 'bypassing the second ask' 's/\[3,2,200,1,20,21,3,32,/[3,2,200,1,20,21,3,13,/'
reject_changed_observation foregroundProducer 'replaying an earlier peer attempt' 's/\[3,2,200,1,20,21,3,32,79,80,/[3,2,200,1,20,21,3,32,79,31,/'
reject_changed_observation foregroundProducer 'reserving at classification' 's/\[3,2,200,1,20,21,3,32,79,80,81,37,/[3,2,200,1,20,21,3,32,79,80,81,36,/'
reject_changed_observation foregroundProducer 'recording before reserve' 's/\[3,2,200,1,20,21,3,32,79,80,81,37,38,/[3,2,200,1,20,21,3,32,79,80,81,37,36,/'
reject_changed_observation foregroundProducer 'debiting during tool execution' 's/\[3,2,200,1,20,21,3,32,79,80,81,37,38,39,/[3,2,200,1,20,21,3,32,79,80,81,37,38,38,/'
reject_changed_observation foregroundProducer 'reusing the first stamp at reserve' 's/\[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,/[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,1,/'
reject_changed_observation foregroundProducer 'replacing the reserved stamp before debit' 's/\[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,2,/[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,3,/'
reject_changed_observation foregroundProducer 'attributing the completion debit to progress' 's/\[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,2,3,/[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,2,2,/'
reject_changed_observation foregroundProducer 'substituting the old stamp during publication' 's/\[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,2,3,2,/[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,2,3,1,/'
reject_changed_observation foregroundProducer 'posting the earlier request twice' 's/\[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,2,3,2,3,/[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,2,3,2,2,/'
reject_changed_observation foregroundProducer 'losing the first settled usage' 's/\[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,2,3,2,3,54\]/[3,2,200,1,20,21,3,32,79,80,81,37,38,39,96,2,2,3,2,3,27]/'
reject_changed_observation foregroundVeto 'wrong first view owner' 's/\[1,18,19,20,45,/[1,18,18,20,45,/'
reject_changed_observation foregroundVeto 'saving before the price sample' 's/\[1,18,19,20,45,46,48,49,52,/[1,18,19,20,45,46,48,49,48,/'
reject_changed_observation foregroundVeto 'losing the initial payment' 's/\[1,18,19,20,45,46,48,49,52,1,27,4,3,/[1,18,19,20,45,46,48,49,52,1,27,4,0,/'
reject_changed_observation foregroundVeto 'veto despite headroom' 's/\[1,18,19,20,45,46,48,49,52,1,27,4,3,1,/[1,18,19,20,45,46,48,49,52,1,27,4,3,3,/'
reject_changed_observation foregroundVeto 'dropping the first reminder' 's/\[1,18,19,20,45,46,48,49,52,1,27,4,3,1,1,0,1,/[1,18,19,20,45,46,48,49,52,1,27,4,3,1,1,0,0,/'
reject_changed_observation foregroundVeto 'reusing the old begin site' 's/\[1,18,19,20,45,46,48,49,52,1,27,4,3,1,1,0,1,21,/[1,18,19,20,45,46,48,49,52,1,27,4,3,1,1,0,1,2,/'
reject_changed_observation foregroundVeto 'premature first failure' 's/\[1,18,19,20,45,46,48,49,52,1,27,4,3,1,1,0,1,21,0,/[1,18,19,20,45,46,48,49,52,1,27,4,3,1,1,0,1,21,1,/'
reject_changed_observation foregroundVeto 'reusing a prior answer' 's/\[2,37,38,39,94,/[2,18,38,39,94,/'
reject_changed_observation foregroundVeto 'checking the wrong final view' 's/\[2,37,38,39,94,/[2,37,19,39,94,/'
reject_changed_observation foregroundVeto 'skipping the queue visit' 's/\[2,37,38,39,94,/[2,37,38,0,94,/'
reject_changed_observation foregroundVeto 'claiming successful finalization inside the callback' 's/\[2,37,38,39,94,95,/[2,37,38,39,94,94,/'
reject_changed_observation foregroundVeto 'sampling before delivery' 's/\[2,37,38,39,94,95,97,98,/[2,37,38,39,94,95,97,96,/'
reject_changed_observation foregroundVeto 'returning before the cost decision' 's/\[2,37,38,39,94,95,97,98,99,/[2,37,38,39,94,95,97,98,97,/'
reject_changed_observation foregroundVeto 'losing the second billed request' 's/\[2,37,38,39,94,95,97,98,99,2,/[2,37,38,39,94,95,97,98,99,1,/'
reject_changed_observation foregroundVeto 'inventing goal exhaustion' 's/\[2,37,38,39,94,95,97,98,99,2,54,/[2,37,38,39,94,95,97,98,99,2,100,/'
reject_changed_observation foregroundVeto 'raising the spending limit' 's/\[2,37,38,39,94,95,97,98,99,2,54,4,/[2,37,38,39,94,95,97,98,99,2,54,5,/'
reject_changed_observation foregroundVeto 'omitting the second debit' 's/\[2,37,38,39,94,95,97,98,99,2,54,4,4,/[2,37,38,39,94,95,97,98,99,2,54,4,3,/'
reject_changed_observation foregroundVeto 'allowing cap equality' 's/\[2,37,38,39,94,95,97,98,99,2,54,4,4,3,/[2,37,38,39,94,95,97,98,99,2,54,4,4,1,/'
reject_changed_observation foregroundVeto 'saving on veto' 's/\[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,/[2,37,38,39,94,95,97,98,99,2,54,4,4,3,1,/'
reject_changed_observation foregroundVeto 'losing the first saved reminder' 's/\[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,1,/[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,0,/'
reject_changed_observation foregroundVeto 'appending an extra reminder' 's/\[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,1,1,/[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,1,2,/'
reject_changed_observation foregroundVeto 'beginning a third turn' 's/\[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,1,1,0,/[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,1,1,40,/'
reject_changed_observation foregroundVeto 'calling a failed queue a successful skip' 's/\[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,1,1,0,1,/[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,1,1,0,0,/'
reject_changed_observation foregroundVeto 'leaving the stopped goal active' 's/\[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,1,1,0,1,5\]/[2,37,38,39,94,95,97,98,99,2,54,4,4,3,0,1,1,0,1,1]/'
reject_changed_observation saveReturn 'losing a confirmed save' 's/\[0,1,0,1,1,/[0,0,0,1,1,/'
reject_changed_observation saveReturn 'admitting a contender during success' 's/\[0,1,0,1,1,/[0,1,0,0,1,/'
reject_changed_observation saveReturn 'leaving pending after success' 's/\[0,1,0,1,1,1,27,0,0,0,/[0,1,0,1,1,1,27,0,0,1,/'
reject_changed_observation saveReturn 'repairing an already published turn' 's/\[0,1,0,1,1,1,27,0,0,0,0,3,1,1,0,1,1,1,1,0,/[0,1,0,1,1,1,27,0,0,0,0,3,1,1,0,1,1,1,1,1,/'
reject_changed_observation saveReturn 'treating failed metadata as success' 's/\[1,0,1,1,1,/[1,1,1,1,1,/'
reject_changed_observation saveReturn 'substituting a backup error for metadata failure' 's/\[1,0,1,1,1,/[1,0,3,1,1,/'
reject_changed_observation saveReturn 'changing protected files on contention' 's/\[1,0,1,1,1,/[1,0,1,1,0,/'
reject_changed_observation saveReturn 'advancing generation on early failure' 's/\[1,0,1,1,1,0,/[1,0,1,1,1,1,/'
reject_changed_observation saveReturn 'discarding volatile usage' 's/\[1,0,1,1,1,0,27,/[1,0,1,1,1,0,0,/'
reject_changed_observation saveReturn 'clearing an uninstalled receipt' 's/\[1,0,1,1,1,0,27,1,/[1,0,1,1,1,0,27,0,/'
reject_changed_observation saveReturn 'accepting a directory as metadata' 's/\[1,0,1,1,1,0,27,1,1,/[1,0,1,1,1,0,27,1,0,/'
reject_changed_observation saveReturn 'posting before a durable debit' 's/\[1,0,1,1,1,0,27,1,1,1,0,1,0,0,0,0,/[1,0,1,1,1,0,27,1,1,1,0,1,0,0,0,1,/'
reject_changed_observation saveReturn 'completing from a volatile update' 's/\[1,0,1,1,1,0,27,1,1,1,0,1,0,0,0,0,1,1,1,1,0,/[1,0,1,1,1,0,27,1,1,1,0,1,0,0,0,0,1,1,1,1,1,/'
reject_changed_observation saveReturn 'losing pending at a checkpoint failure' 's/\[2,0,2,1,1,1,27,0,1,1,/[2,0,2,1,1,1,27,0,1,0,/'
reject_changed_observation saveReturn 'inventing an installed checkpoint' 's/\[2,0,2,1,1,1,27,0,1,1,0,/[2,0,2,1,1,1,27,0,1,1,1,/'
reject_changed_observation saveReturn 'clearing an unmerged disk receipt' 's/\[2,0,2,1,1,1,27,0,1,1,0,1,0,1,1,/[2,0,2,1,1,1,27,0,1,1,0,1,0,1,0,/'
reject_changed_observation saveReturn 'omitting tool repair' 's/\[2,0,2,1,1,1,27,0,1,1,0,1,0,1,1,1,1,1,1,1,/[2,0,2,1,1,1,27,0,1,1,0,1,0,1,1,1,1,1,1,0,/'
reject_changed_observation saveReturn 'parking a durably completed goal' 's/\[2,0,2,1,1,1,27,0,1,1,0,1,0,1,1,1,1,1,1,1,1,/[2,0,2,1,1,1,27,0,1,1,0,1,0,1,1,1,1,1,1,1,0,/'
reject_changed_observation saveReturn 'dropping a pending checkpoint' 's/\[3,0,3,1,1,1,27,0,1,1,1,/[3,0,3,1,1,1,27,0,1,1,0,/'
reject_changed_observation saveReturn 'hiding merged transcript items' 's/\[3,0,3,1,1,1,27,0,1,1,1,3,/[3,0,3,1,1,1,27,0,1,1,1,1,/'
reject_changed_observation saveReturn 'advancing old metadata early' 's/\[3,0,3,1,1,1,27,0,1,1,1,3,0,/[3,0,3,1,1,1,27,0,1,1,1,3,1,/'
reject_changed_observation saveReturn 'charging twice at readback' 's/\[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,1,/[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,2,/'
reject_changed_observation saveReturn 'merging after checkpoint replay' 's/\[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,1,1,0,/[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,1,1,1,/'
reject_changed_observation saveReturn 'losing recovered goal units' 's/\[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,1,1,0,1,27,/[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,1,1,0,1,0,/'
reject_changed_observation saveReturn 'charging again on a second open' 's/\[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,1,1,0,1,27,1,/[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,1,1,0,1,27,2,/'
reject_changed_observation saveReturn 'changing saved metadata on a second open' 's/\[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,1,1,0,1,27,1,1\]/[3,0,3,1,1,1,27,0,1,1,1,3,0,1,1,1,1,1,1,0,1,27,1,0]/'
reject_changed_observation permissionReceipt 'replacing default denial with approval' 's/\[1,1,1,1,1,1,1,2,3,1,/[1,1,1,1,1,1,1,2,3,2,/'
reject_changed_observation permissionReceipt 'choosing the persistent row' 's/\[1,1,1,1,1,1,1,2,3,1,3,/[1,1,1,1,1,1,1,2,3,1,1,/'
reject_changed_observation permissionReceipt 'answering a foreign dialog' 's/\[1,0,2,1,2,/[1,2,2,1,2,/'
reject_changed_observation permissionReceipt 'rebinding the listing session' 's/\[1,0,2,1,2,2,0,/[1,0,2,1,2,2,1,/'
reject_changed_observation permissionReceipt 'granting a foreign request' 's/\[1,0,2,1,2,2,0,2,3,0,/[1,0,2,1,2,2,0,2,3,2,/'
reject_changed_observation permissionReceipt 'inventing a rejection row' 's/\[1,1,2,2,3,3,1,2,0,/[1,1,2,2,3,3,1,2,3,/'
reject_changed_observation permissionReceipt 'promoting cancellation to denial' 's/\[1,1,2,2,3,3,1,2,0,0,/[1,1,2,2,3,3,1,2,0,1,/'
reject_changed_observation permissionReceipt 'losing explicit approval' 's/\[1,2,3,1,4,/[1,1,3,1,4,/'
reject_changed_observation permissionReceipt 'using an option position from another callback' 's/\[1,2,3,1,4,4,1,3,1,2,3,/[1,2,3,1,4,4,1,3,1,2,2,/'
reject_changed_observation permissionReceipt 'collapsing repeated permission occurrences' 's/\[1,1,3,2,4,/[1,1,3,1,4,/'
reject_changed_observation permissionReceipt 'assigning a fresh id to a repeated callback' 's/\[1,1,3,2,4,/[1,1,3,2,5,/'
reject_changed_observation permissionReceipt 'echoing a stale id' 's/\[1,1,3,2,4,4,/[1,1,3,2,4,3,/'
reject_changed_observation permissionReceipt 'carrying approval across occurrences' 's/\[1,1,3,2,4,4,1,2,3,1,/[1,1,3,2,4,4,1,2,3,2,/'
reject_changed_observation permissionReceipt 'moving an answer before its issue' 's/\[1,1,3,2,4,4,1,2,3,1,3,19,22,23,/[1,1,3,2,4,4,1,2,3,1,3,19,22,21,/'
reject_changed_observation permissionReceipt 'merging prompt and permission frames' 's/\[1,2,4,1,6,6,1,2,3,2,2,26,/[1,2,4,1,6,6,1,2,3,2,2,27,/'
reject_changed_observation permissionReceipt 'moving the final question after the stop' 's/\[1,2,4,1,6,6,1,2,3,2,2,26,27,/[1,2,4,1,6,6,1,2,3,2,2,26,29,/'
reject_changed_observation permissionReceipt 'dropping a late affirmative decision' 's/\[1,2,4,1,6,6,1,2,3,2,/[1,2,4,1,6,6,1,2,3,0,/'
reject_changed_observation permissionReceipt 'reading the reply before the peer stop' 's/\[1,2,4,1,6,6,1,2,3,2,2,26,27,29,/[1,2,4,1,6,6,1,2,3,2,2,26,27,27,/'
reject_changed_observation permissionReceipt 'delaying peer stop until after receipt' 's/\[1,2,4,1,6,6,1,2,3,2,2,26,27,29,28,/[1,2,4,1,6,6,1,2,3,2,2,26,27,29,30,/'
reject_changed_observation permissionReceipt 'turning a remote stop into local interruption' 's/\[1,2,4,1,6,6,1,2,3,2,2,26,27,29,28,2\]/[1,2,4,1,6,6,1,2,3,2,2,26,27,29,28,3]/'
reject_changed_observation permissionReceipt 'sharing occurrence ids across connections' 's/\[2,2,1,1,1,/[2,2,1,1,7,/'
reject_changed_observation permissionReceipt 'hiding the local cancellation frame' 's/\[2,2,1,1,1,1,1,2,3,2,2,7,8,9,11,/[2,2,1,1,1,1,1,2,3,2,2,7,8,9,10,/'
reject_changed_observation permissionReceipt 'turning a local interrupt into a remote stop' 's/\[2,2,1,1,1,1,1,2,3,2,2,7,8,9,11,3\]/[2,2,1,1,1,1,1,2,3,2,2,7,8,9,11,2]/'
reject_changed_observation permissionPhase 'moving the idle callback past the prompt' 's/\[7,/[10,/'
reject_changed_observation permissionPhase 'omitting the idle receipt' 's/\[7,8,/[7,0,/'
reject_changed_observation permissionPhase 'approving before the prompt' 's/\[7,8,0,/[7,8,2,/'
reject_changed_observation permissionPhase 'issuing the prompt before the drain reply' 's/\[7,8,0,9\]/[7,8,0,7]/'
reject_changed_observation permissionPhase 'merging the second callback into the first' 's/\[10,/[7,/'
reject_changed_observation permissionPhase 'reusing the old reply frame' 's/\[10,11,/[10,8,/'
reject_changed_observation permissionPhase 'reusing the idle cancellation' 's/\[10,11,2,/[10,11,0,/'
reject_changed_observation permissionPhase 'selecting a persistent approval' 's/\[10,11,2,/[10,11,1,/'
reject_changed_observation permissionPhase 'inventing a second prompt' 's/\[10,11,2,9\]/[10,11,2,12]/'
reject_changed_observation retryIdentity 'dropping the advised server status' 's/\[1,1,1,1,1,1,503,1,1,503,/[1,1,1,1,1,1,503,1,1,0,/'
reject_changed_observation retryIdentity 'using the replacement key on an ordinary retry' 's/\[2,2,1,0,0,/[2,2,1,0,2,/'
reject_changed_observation retryIdentity 'turning a local guard into a wire attempt' 's/\[2,2,1,0,0,/[2,2,1,2,0,/'
reject_changed_observation retryIdentity 'removing options before rejection' 's/\[3,1,1,1,1,1,400,1,/[3,1,1,1,1,1,400,0,/'
reject_changed_observation retryIdentity 'retaining rejected options on the wire' 's/\[3,2,1,2,1,1,200,0,/[3,2,1,2,1,1,200,1,/'
reject_changed_observation retryIdentity 'erasing the replacement before fallback' 's/\[4,1,1,1,1,2,/[4,1,1,1,1,1,/'
reject_changed_observation retryIdentity 'sending the fallback under the new key' 's/\[4,2,1,0,0,/[4,2,1,0,2,/'
reject_changed_observation retryIdentity 'losing the reduced body at local refusal' 's/\[4,2,1,0,0,0,0,0,/[4,2,1,0,0,0,0,1,/'
reject_changed_observation retryIdentity 'mistaking credential refusal for a server error' 's/\[4,2,1,0,0,0,0,0,3,/[4,2,1,0,0,0,0,0,1,/'
reject_changed_observation retryIdentity 'inventing usage after fallback refusal' 's/\[4,2,1,0,0,0,0,0,3,0,1,0,0,1,0,/[4,2,1,0,0,0,0,0,3,0,1,0,0,1,2,/'
reject_changed_observation retryIdentity 'counting compatibility fallback as a retry' 's/\[5,2,1,2,1,1,400,1,2,0,4,0,2,/[5,2,1,2,1,1,400,1,2,0,4,0,3,/'
reject_changed_observation retryIdentity 'using a stale allowance after fallback' 's/\[5,4,1,4,1,1,200,0,4,0,4,0,2,/[5,4,1,4,1,1,200,0,4,0,4,0,1,/'
reject_changed_observation retryIdentity 'claiming separate logical calls per body' 's/\[5,4,1,4,1,1,200,0,4,0,4,0,2,1,/[5,4,1,4,1,1,200,0,4,0,4,0,2,2,/'
reject_changed_observation retryIdentity 'posting a result despite late key change' 's/\[6,4,1,0,0,0,0,0,3,0,3,0,2,1,0,0\]/[6,4,1,0,0,0,0,0,3,0,3,0,2,1,0,1]/'
reject_changed_observation retryIdentity 'giving a typed options error retry status' 's/\[7,2,1,2,1,2,400,1,2,0,/[7,2,1,2,1,2,400,1,2,400,/'
reject_changed_observation retryIdentity 'reusing the first retry ordinal for a later POST' 's/\[8,6,1,6,2,/[8,6,1,2,2,/'
reject_changed_observation retryIdentity 'changing the original key after recovery' 's/\[8,4,1,4,2,/[8,4,1,4,1,/'
reject_changed_observation retryIdentity 'posting usage on the wrong request' 's/\[8,6,1,6,2,2,200,0,4,0,0,6,4,1,6,/[8,6,1,6,2,2,200,0,4,0,0,6,4,1,5,/'
reject_changed_observation retryIdentity 'forgetting a denied fallback after two retries' 's/\[9,4,1,0,0,0,0,0,3,/[9,4,1,0,0,0,0,0,4,/'
reject_changed_observation retryIdentity 'counting a late local refusal as a second-key POST' 's/\[10,6,1,0,0,0,0,0,3,0,0,5,/[10,6,1,0,0,0,0,0,3,0,0,6,/'
reject_changed_observation retryIdentity 'changing turns during retry' 's/\[11,3,1,0,0,/[11,3,2,0,0,/'
reject_changed_observation retryIdentity 'charging a zero-limit fallback to recovery' 's/\[12,2,1,2,2,2,200,0,4,0,0,2,0,/[12,2,1,2,2,2,200,0,4,0,0,2,1,/'
reject_changed_observation retryIdentity 'accepting key replacement with retries disabled' 's/\[13,2,1,0,0,0,0,0,3,0,0,/[13,2,1,0,0,0,0,0,3,0,1,/'
reject_changed_observation foregroundScreen 'dropping the pending screen line' 's/\[0,0,1,1,0,/[0,0,1,0,0,/'
reject_changed_observation foregroundScreen 'losing the recovered draft' 's/\[0,1,1,0,1,/[0,1,1,0,0,/'
reject_changed_observation foregroundScreen 'settling before the held reply' 's/\[1,1,1,0,1,1,0,/[1,1,1,0,1,1,1,/'
reject_changed_observation foregroundScreen 'continuing past queued user input' 's/\[1,0,1,1,0,1,0,2,0,/[1,0,1,1,0,1,0,2,1,/'
reject_changed_observation foregroundScreen 'submitting a withdrawn draft' 's/\[0,1,1,0,1,1,0,2,1,0,/[0,1,1,0,1,1,0,2,1,1,/'
reject_changed_observation foregroundScreen 'offering goal tools on ordinary follow-up' 's/\[1,0,1,1,0,1,0,2,0,1,0,/[1,0,1,1,0,1,0,2,0,1,2,/'
reject_changed_observation foregroundScreen 'discarding the first goal debit' 's/\[1,1,1,0,1,1,0,2,1,0,2,1,27,/[1,1,1,0,1,1,0,2,1,0,2,1,0,/'
reject_changed_observation foregroundScreen 'publishing a reminder for ordinary input' 's/\[0,0,1,1,0,1,0,2,0,1,0,2,27,1,1,0,/[0,0,1,1,0,1,0,2,0,1,0,2,27,1,1,1,/'
reject_changed_observation foregroundScreen 'booking a third reply' 's/\[0,1,1,0,1,1,0,2,1,0,2,1,27,1,1,1,1,0,2,/[0,1,1,0,1,1,0,2,1,0,2,1,27,1,1,1,1,0,3,/'
reject_changed_observation foregroundScreen 'completing instead of enforcing the exact limit' 's/\[1,1,1,0,1,1,0,2,1,0,2,1,27,1,1,1,1,0,2,1,0,1,4,/[1,1,1,0,1,1,0,2,1,0,2,1,27,1,1,1,1,0,2,1,0,1,3,/'
reject_changed_observation foregroundScreen 'charging ordinary input against a parked goal' 's/\[0,0,1,1,0,1,0,2,0,1,0,2,27,1,1,0,2,1,2,2,0,0,2,27,/[0,0,1,1,0,1,0,2,0,1,0,2,27,1,1,0,2,1,2,2,0,0,2,54,/'
reject_changed_observation foregroundScreen 'losing the second session charge' 's/\[1,0,1,1,0,1,0,2,0,1,0,2,27,1,1,0,2,1,2,2,0,2,2,27,2,3\]/[1,0,1,1,0,1,0,2,0,1,0,2,27,1,1,0,2,1,2,2,0,2,2,27,2,1]/'
reject_changed_observation goalRequestRetry 'advancing the trace turn on retry' 's/\[0,0,2,2,1,/[0,0,2,2,2,/'
reject_changed_observation goalRequestRetry 'changing the body before retry' 's/\[1,0,2,2,1,1,/[1,0,2,2,1,0,/'
reject_changed_observation goalRequestRetry 'adding a journal start for every POST' 's/\[1,1,2,2,1,1,1,/[1,1,2,2,1,1,2,/'
reject_changed_observation goalRequestRetry 'posting before a measured reply' 's/\[0,0,2,2,1,1,1,0,/[0,0,2,2,1,1,1,1,/'
reject_changed_observation goalRequestRetry 'losing the first debit on continuation' 's/\[1,0,3,3,2,0,2,1,27,/[1,0,3,3,2,0,2,1,0,/'
reject_changed_observation goalRequestRetry 'treating a failed attempt as paid' 's/\[0,1,1,1,1,1,1,0,0,0,/[0,1,1,1,1,1,1,0,0,1,/'
reject_changed_observation goalRequestRetry 'dropping the second server error' 's/\[1,1,2,2,1,1,1,0,0,0,503,/[1,1,2,2,1,1,1,0,0,0,0,/'
reject_changed_observation goalRequestRetry 'binding a debit to the failed request' 's/\[0,0,2,2,1,1,1,0,0,1,0,2,/[0,0,2,2,1,1,1,0,0,1,0,1,/'
reject_changed_observation goalRequestRetry 'using a physical request number as the turn' 's/\[1,0,3,3,2,0,2,1,27,1,0,3,2,/[1,0,3,3,2,0,2,1,27,1,0,3,3,/'
reject_changed_observation goalRequestRetry 'reusing the first billing stamp' 's/\[0,0,3,3,2,0,2,1,27,1,0,3,2,2,/[0,0,3,3,2,0,2,1,27,1,0,3,2,1,/'
reject_changed_observation goalRequestRetry 'reporting a measured zero on exhaustion' 's/\[1,1,2,2,1,1,1,0,0,0,503,0,0,0,0,/[1,1,2,2,1,1,1,0,0,0,503,0,0,0,1,/'
reject_changed_observation goalRequestRetry 'dropping the second local price' 's/\[1,0,3,3,2,0,2,1,27,1,0,3,2,2,10001,/[1,0,3,3,2,0,2,1,27,1,0,3,2,2,0,/'
reject_changed_observation goalRequestRetry 'retrying after request exhaustion' 's/\[0,1,2,2,1,1,1,0,0,0,503,0,0,0,0,1,/[0,1,2,2,1,1,1,0,0,0,503,0,0,0,0,2,/'
reject_changed_observation goalRequestRetry 'scheduling a reminder on failure' 's/\[1,1,1,1,1,1,1,0,0,0,503,0,0,0,0,1,1,1,0,/[1,1,1,1,1,1,1,0,0,0,503,0,0,0,0,1,1,1,1,/'
reject_changed_observation goalRequestRetry 'duplicating settlement after a retry' 's/\[0,0,3,3,2,0,2,1,27,1,0,3,2,2,10001,1,1,2,1,2,/[0,0,3,3,2,0,2,1,27,1,0,3,2,2,10001,1,1,2,1,3,/'
reject_changed_observation goalRequestRetry 'booking usage after exhaustion' 's/\[0,1,2,2,1,1,1,0,0,0,503,0,0,0,0,1,1,1,0,0,0,0,/[0,1,2,2,1,1,1,0,0,0,503,0,0,0,0,1,1,1,0,0,0,1,/'
reject_changed_observation goalRequestRetry 'charging goal units for the failed attempt' 's/\[1,0,3,3,2,0,2,1,27,1,0,3,2,2,10001,1,1,2,1,2,1,2,54,/[1,0,3,3,2,0,2,1,27,1,0,3,2,2,10001,1,1,2,1,2,1,2,81,/'
reject_changed_observation goalRequestRetry 'missing the equality veto' 's/\[0,0,3,3,2,0,2,1,27,1,0,3,2,2,10001,1,1,2,1,2,0,2,54,1\]/[0,0,3,3,2,0,2,1,27,1,0,3,2,2,10001,1,1,2,1,2,0,2,54,0]/'
reject_changed_observation scopeAttachOrder 'replacing an occupied alias before polling' 's/\[1,52,0\]/[1,52,1]/'
reject_changed_observation scopeAttachOrder 'reading End on the refused socket' 's/\[52,1,64\]/[52,1,0]/'
reject_changed_observation scopeAttachOrder 'misreporting lost as closed' 's/\[41,2,0\]/[41,3,0]/'
reject_changed_observation scopeAttachOrder 'missing a sampled interruption' 's/\[2,52,1\]/[2,52,0]/'
reject_changed_observation scopeAttachOrder 'not draining a resumed stream' 's/\[52,0,0\]/[52,0,64]/'
reject_changed_observation scopeAttachOrder 'focusing the resumed background session' 's/\[52,0,0\],\[41,52,2\]/[52,0,0],[41,52,1]/'
reject_changed_observation scopeAttachOrder 'replaying phantom visits on resume' 's/\[52,0,0\],\[41,52,2\],\[0,0,0\]/[52,0,0],[41,52,2],[1,0,0]/'
reject_changed_observation scopeAttachOrder 'showing a disconnected row for normal End' 's/\[52,0,0\],\[41,52,2\],\[0,0,0\],\[52,1,1\]/[52,0,0],[41,52,2],[0,0,0],[52,1,0]/'
reject_changed_observation scopeAttachOrder 'retaining the first tab after fresh arrival' 's/\[41,0,0\],\[41,52,2\],\[0,0,0\],\[52,1,1\]/[41,0,0],[41,52,2],[0,0,0],[41,1,1]/'
reject_changed_observation scopeAttachOrder 'duplicating the second fresh alias' 's/\[52,41,2\]/[41,41,2]/'
reject_changed_observation scopeAttachOrder 'moving the peer cursor on attach' 's/\[52,41,2\],\[0,0,0\]/[52,41,2],[0,0,1]/'
reject_changed_observation scopeAttachOrder 'showing the wrong active footer' 's/\[0,0,0\],\[41,3,1\]/[0,0,0],[41,1,1]/'
reject_changed_observation discovery 'sending a bearer header despite disabled gateway credentials' \
    's/\[1,0,2,1,0,0,0\]/[1,0,2,1,1,0,0]/'
reject_changed_observation bashGrants 'offering the parent shell grant on a fork' \
    's/\[0,0\],\[0,0\],\[0,0\],\[0,0\]/[0,0],[0,0],[1,0],[0,0]/'
reject_changed_observation voiceEdits 'losing the typed capital in the final voice draft' \
    's/116,101,115,116\],\[70,105,120,32/116,101,115,116],[102,105,120,32/'
reject_changed_observation goalRetryScreen 'resending after interrupted countdown' 's/\[0,0,1,0,0,0,1,/[0,0,1,0,0,0,2,/'
reject_changed_observation goalRetryScreen 'dropping the restored editor draft' 's/\[1,1,1,1,0,1,/[1,1,1,1,0,0,/'
reject_changed_observation goalRetryScreen 'persisting restored input as a user turn' 's/\[0,1,1,1,0,1,1,503,0,0,0,0,1,/[0,1,1,1,0,1,1,503,0,0,0,0,2,/'
reject_changed_observation goalRetryScreen 'counting an interrupted wait as complete' 's/\[1,0,1,0,0,0,1,503,0,0,0,0,/[1,0,1,0,0,0,1,503,0,0,0,1,/'
reject_changed_observation goalRetryScreen 'billing a held unanswered retry' 's/\[0,2,0,0,0,0,2,503,1,1,0,1,1,1,0,0,/[0,2,0,0,0,0,2,503,1,1,0,1,1,1,0,1,/'
reject_changed_observation goalRetryScreen 'losing the interrupt result' 's/\[1,2,0,0,0,0,2,503,1,1,0,1,1,1,0,0,0,1,1,1,0,0,2,0,0,0,1\]/[1,2,0,0,0,0,2,503,1,1,0,1,1,1,0,0,0,1,1,1,0,0,2,0,0,0,0]/'
reject_changed_observation goalRetryScreen 'omitting the completed throttle wait' 's/\[1,3,0,0,0,0,3,503,1,2,3,1,/[1,3,0,0,0,0,3,503,1,2,3,0,/'
reject_changed_observation goalRetryScreen 'advancing the logical turn on a retry' 's/\[0,3,0,0,0,0,3,503,1,/[0,3,0,0,0,0,3,503,2,/'
reject_changed_observation goalRetryScreen 'billing the failed POST' 's/\[1,4,0,0,1,0,3,503,1,2,3,1,1,2,2,2,1,0,1,1,2,/[1,4,0,0,1,0,3,503,1,2,3,1,1,2,2,2,1,0,1,1,1,/'
reject_changed_observation goalRetryScreen 'treating editor content as a queue veto' 's/\[0,4,0,0,1,0,3,503,1,2,3,1,1,2,2,2,1,/[0,4,0,0,1,0,3,503,1,2,3,1,1,2,2,2,0,/'
reject_changed_observation goalRetryScreen 'offering goal tools on the ordinary follow-up' 's/\[1,5,0,1,0,0,3,503,1,2,1,/[1,5,0,1,0,0,3,503,1,2,3,/'
reject_changed_observation goalRetryScreen 'continuing over the submitted line' 's/\[0,5,0,1,0,0,3,503,1,2,1,1,2,2,2,2,0,/[0,5,0,1,0,0,3,503,1,2,1,1,2,2,2,2,1,/'
reject_changed_observation goalRetryScreen 'charging ordinary usage to the parked goal' 's/\[1,5,0,1,0,0,3,503,1,2,1,1,2,2,2,2,0,0,2,2,2,3,2,27,/[1,5,0,1,0,0,3,503,1,2,1,1,2,2,2,2,0,0,2,2,2,3,2,54,/'
reject_changed_observation goalRetryScreen 'losing the ordinary ledger call' 's/\[0,5,0,1,0,0,3,503,1,2,1,1,2,2,2,2,0,0,2,0,2,3,2,27,2,/[0,5,0,1,0,0,3,503,1,2,1,1,2,2,2,2,0,0,2,0,2,3,2,27,1,/'
reject_changed_observation writerRetry 'forgetting the initial writer lock' 's/\[0,0,1,1,1,1,/[0,0,1,1,1,0,/'
reject_changed_observation writerRetry 'changing the raw body on resend' 's/\[1,0,2,1,1,1,2,/[1,0,2,1,1,1,1,/'
reject_changed_observation writerRetry 'dropping the 503 from the attempt chain' 's/\[0,0,2,1,1,1,2,503,/[0,0,2,1,1,1,2,0,/'
reject_changed_observation writerRetry 'opening another logical call for retry' 's/\[1,0,2,1,1,1,2,503,1,/[1,0,2,1,1,1,2,503,2,/'
reject_changed_observation writerRetry 'posting before a successful return' 's/\[0,0,2,1,1,1,2,503,1,0,/[0,0,2,1,1,1,2,503,1,1,/'
reject_changed_observation writerRetry 'losing the original directory at continuation' 's/\[1,0,3,2,1,/[1,0,3,2,0,/'
reject_changed_observation writerRetry 'billing the first failed attempt' 's/\[0,0,3,2,1,1,1,503,2,1,2,/[0,0,3,2,1,1,1,503,2,1,1,/'
reject_changed_observation writerRetry 'mistaking the retry for the second turn' 's/\[1,0,3,2,1,1,1,503,2,1,2,1,/[1,0,3,2,1,1,1,503,2,1,2,2,/'
reject_changed_observation writerRetry 'settling the tool before its reply' 's/\[0,0,3,2,1,1,1,503,2,1,2,1,0,27,10000,0,1,0,/[0,0,3,2,1,1,1,503,2,1,2,1,0,27,10000,0,1,1,/'
reject_changed_observation writerRetry 'retaining a writer after exit' 's/\[1,1,3,0,1,0,/[1,1,3,0,1,1,/'
reject_changed_observation writerRetry 'settling the same billing identity twice' 's/\[0,1,3,0,1,0,0,503,2,2,3,2,1,/[0,1,3,0,1,0,0,503,2,2,3,2,0,/'
reject_changed_observation writerRetry 'using a request number as the paid turn' 's/\[1,1,3,0,1,0,0,503,2,2,3,2,/[1,1,3,0,1,0,0,503,2,2,3,3,/'
reject_changed_observation writerRetry 'dropping the second goal debit' 's/\[0,1,3,0,1,0,0,503,2,2,3,2,1,38,/[0,1,3,0,1,0,0,503,2,2,3,2,1,27,/'
reject_changed_observation writerRetry 'adding the text posting twice' 's/\[1,1,3,0,1,0,0,503,2,2,3,2,1,38,30000,/[1,1,3,0,1,0,0,503,2,2,3,2,1,38,40000,/'
reject_changed_observation writerRetry 'forgetting the retry wait on publication' 's/\[0,1,3,0,1,0,0,503,2,2,3,2,1,38,30000,1,1,1,1,1\]/[0,1,3,0,1,0,0,503,2,2,3,2,1,38,30000,1,1,1,1,0]/'
reject_changed_observation foregroundLastSlot 'forgetting a charged visit' 's/\[1,384,1,358,365,/[1,383,1,358,365,/'
reject_changed_observation foregroundLastSlot 'reporting an ordinary turn stop' 's/\[1,384,1,358,365,/[1,384,0,358,365,/'
reject_changed_observation foregroundLastSlot 'swapping delivery and the second BeginTurn' 's/\[1,384,1,358,365,366,/[1,384,1,358,365,365,/'
reject_changed_observation foregroundLastSlot 'reusing the first ask' 's/\[1,384,1,358,365,366,377,/[1,384,1,358,365,366,358,/'
reject_changed_observation foregroundLastSlot 'delivering before finalization' 's/\[1,384,1,358,365,366,377,383,384,/[1,384,1,358,365,366,377,383,382,/'
reject_changed_observation foregroundLastSlot 'entering the unfunded turn' 's/\[1,384,1,358,365,366,377,383,384,0,/[1,384,1,358,365,366,377,383,384,385,/'
reject_changed_observation foregroundLastSlot 'losing a summary debit' 's/\[1,384,1,358,365,366,377,383,384,0,68,/[1,384,1,358,365,366,377,383,384,0,67,/'
reject_changed_observation foregroundLastSlot 'skipping the native third request' 's/\[0,0,0,0,0,0,0,0,0,0,68,3,/[0,0,0,0,0,0,0,0,0,0,68,2,/'
reject_changed_observation foregroundLastSlot 'issuing a third request without BeginTurn' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,3,/'
reject_changed_observation foregroundLastSlot 'losing the last approved continuation' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,1,/'
reject_changed_observation foregroundLastSlot 'dropping usage at the second save' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,70,/'
reject_changed_observation foregroundLastSlot 'including the seed in goal use' 's/\[0,0,0,0,0,0,0,0,0,0,68,3,72,3,3,78,2,2,71,1890,/[0,0,0,0,0,0,0,0,0,0,68,3,72,3,3,78,2,2,71,1917,/'
reject_changed_observation foregroundLastSlot 'restoring an outdated reminder balance' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1137,/'
reject_changed_observation foregroundLastSlot 'starting after the last slot' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,1,/'
reject_changed_observation foregroundLastSlot 'billing another turn after exhaustion' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,72,/'
reject_changed_observation foregroundLastSlot 'discarding the saved reminder' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,2,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,1,/'
reject_changed_observation foregroundLastSlot 'retaining a phantom third answer' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,2,6,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,2,7,/'
reject_changed_observation foregroundLastSlot 'charging an unissued ask' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,2,6,1890,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,2,6,1917,/'
reject_changed_observation foregroundLastSlot 'parking native before the third debit' 's/\[0,0,0,0,0,0,0,0,0,0,68,3,72,3,3,78,2,2,71,1890,6,1110,1,1,4,72,72,4,72,2,7,1917,/[0,0,0,0,0,0,0,0,0,0,68,3,72,3,3,78,2,2,71,1890,6,1110,1,1,4,72,72,4,72,2,7,1890,/'
reject_changed_observation foregroundLastSlot 'leaving the interrupted goal active' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,2,6,1890,1,/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,2,6,1890,0,/'
reject_changed_observation foregroundLastSlot 'changing the enrolled owner' 's/\[0,0,0,0,0,0,0,0,0,0,68,3,72,3,3,78,2,2,71,1890,6,1110,1,1,4,72,72,4,72,2,7,1917,1,0,1,/[0,0,0,0,0,0,0,0,0,0,68,3,72,3,3,78,2,2,71,1890,6,1110,1,1,4,72,72,4,72,2,7,1917,1,0,0,/'
reject_changed_observation foregroundLastSlot 'reusing a billing stamp' 's/\[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,2,6,1890,1,1,1,71\]/[1,384,1,358,365,366,377,383,384,0,68,2,71,2,2,76,2,2,71,1890,6,1110,0,0,3,71,71,3,71,2,6,1890,1,1,1,70]/'
reject_changed_observation pendingFork 'reusing the original directory' 's/\[0,1,1,1,1,/[0,1,1,0,1,/'
reject_changed_observation pendingFork 'reusing the parent record' 's/\[1,1,1,1,1,/[1,1,1,1,0,/'
reject_changed_observation pendingFork 'copying the provider identity' 's/\[0,4,1,1,1,1,/[0,4,1,1,1,0,/'
reject_changed_observation pendingFork 'modifying the interrupted parent' 's/\[1,8,1,1,1,1,1,/[1,8,1,1,1,1,0,/'
reject_changed_observation pendingFork 'leaving a reserved child pending' 's/\[0,1,1,1,1,1,1,0,/[0,1,1,1,1,1,1,1,/'
reject_changed_observation pendingFork 'dropping the original unlogged receipt' 's/\[0,8,0,0,0,0,0,1,1,/[0,8,0,0,0,0,0,1,0,/'
reject_changed_observation pendingFork 'retaining the repaired receipt' 's/\[0,8,1,1,1,1,1,0,0,/[0,8,1,1,1,1,1,0,1,/'
reject_changed_observation pendingFork 'minting a replacement stamp' 's/\[1,8,1,1,1,1,1,0,0,1,/[1,8,1,1,1,1,1,0,0,0,/'
reject_changed_observation pendingFork 'charging again on second open' 's/\[1,8,3,1,1,1,1,0,0,1,1,/[1,8,3,1,1,1,1,0,0,1,2,/'
reject_changed_observation pendingFork 'losing inherited cache reads' 's/\[0,1,2,1,1,1,1,0,0,1,1,100,80,/[0,1,2,1,1,1,1,0,0,1,1,100,0,/'
reject_changed_observation pendingFork 'forgetting cache writes' 's/\[1,1,2,1,1,1,1,0,0,1,1,100,80,5,/[1,1,2,1,1,1,1,0,0,1,1,100,80,0,/'
reject_changed_observation pendingFork 'changing the saved debit' 's/\[1,4,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,/[1,4,1,1,1,1,1,0,0,1,1,100,80,5,7,1,20000,/'
reject_changed_observation pendingFork 'running the interrupted tool' 's/\[0,1,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,0,/[0,1,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,/'
reject_changed_observation pendingFork 'copying the parent objective' 's/\[0,4,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,/[0,4,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,2,/'
reject_changed_observation pendingFork 'charging a new child goal' 's/\[1,1,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,0,0,0,0,/[1,1,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,0,0,0,27,/'
reject_changed_observation pendingFork 'losing parent goal usage' 's/\[0,1,4,0,0,0,1,0,0,1,1,100,80,5,7,1,10000,0,0,2,27,/[0,1,4,0,0,0,1,0,0,1,1,100,80,5,7,1,10000,0,0,2,0,/'
reject_changed_observation pendingFork 'making a second model request' 's/\[1,7,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,1,1,1,/[1,7,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,1,1,2,/'
reject_changed_observation pendingFork 'inventing a tool completion' 's/\[1,4,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,1,1,1,1,0,/[1,4,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,1,1,1,1,1,/'
reject_changed_observation pendingFork 'duplicating the journal entry' 's/\[0,8,2,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,2,1,1,1,1,1,/[0,8,2,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,2,1,1,1,1,2,/'
reject_changed_observation pendingFork 'dropping the inherited stamp match' 's/\[1,7,2,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,2,1,1,1,1,1,1,/[1,7,2,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,2,1,1,1,1,1,0,/'
reject_changed_observation pendingFork 'repairing a stale merged reply' 's/\[0,7,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,1,1,1,1,1,1,1,0,/[0,7,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,1,1,1,1,1,1,1,1,/'
reject_changed_observation pendingFork 'duplicating transcript results with unchanged billing' 's/\[1,7,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,1,1,1,1,1,1,1,0,3,1,/[1,7,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,1,1,1,1,1,1,1,0,3,2,/'
reject_changed_observation pendingFork 'replacing a missing result by success' 's/\[0,1,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,0,0,0,0,1,1,1,0,0,1,1,1,3,1,1,/[0,1,1,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,0,0,0,0,1,1,1,0,0,1,1,1,3,1,0,/'
reject_changed_observation pendingFork 'changing the saved tail' 's/\[1,8,2,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,2,1,1,1,1,1,1,1,3,1,0,1,/[1,8,2,1,1,1,1,0,0,1,1,100,80,5,7,1,10000,1,0,0,0,2,1,1,1,1,1,1,1,3,1,0,0,/'
reject_changed_observation pendingFork 'replaying provider traffic during local recovery' 's/\[1,7,5,0,0,0,1,0,0,1,1,100,80,5,7,1,10000,1,0,2,27,3,0,1,1,1,1,1,0,3,1,0,1,1\]/[1,7,5,0,0,0,1,0,0,1,1,100,80,5,7,1,10000,1,0,2,27,3,0,1,1,1,1,1,0,3,1,0,1,2]/'
(cd .. && python3 -B verification/coverage/identity.py --probe)
reject_changed_observation forkOrdinal 'replaying the parent request' 's/\[0,8,1,1,1,/[0,8,2,1,1,/'
reject_changed_observation forkOrdinal 'losing the physical child request' 's/\[0,7,1,1,0,/[0,7,1,0,0,/'
reject_changed_observation forkOrdinal 'treating the repaired usage as prefix' 's/\[1,8,1,1,1,/[1,8,1,1,0,/'
reject_changed_observation forkOrdinal 'moving the merged charge past the marker' 's/\[1,7,1,1,0,/[1,7,1,1,1,/'
reject_changed_observation forkOrdinal 'rewriting the source request' 's/\[0,8,1,1,1,1,/[0,8,1,1,1,2,/'
reject_changed_observation forkOrdinal 'attributing inherited usage to the child turn' 's/\[0,7,1,1,0,1,1,/[0,7,1,1,0,1,2,/'
reject_changed_observation forkOrdinal 'using the lifetime call count as the child wire offset' 's/\[1,8,1,1,1,1,1,1,/[1,8,1,1,1,1,1,2,/'
reject_changed_observation forkOrdinal 'calling the child request a parent turn' 's/\[1,7,1,1,0,1,1,1,2,/[1,7,1,1,0,1,1,1,1,/'
reject_changed_observation forkOrdinal 'promoting a refusal to success' 's/\[0,8,1,1,1,1,1,1,2,0,/[0,8,1,1,1,1,1,1,2,1,/'
reject_changed_observation forkOrdinal 'changing the refusal into a retriable failure' 's/\[0,7,1,1,0,1,1,1,2,0,400,/[0,7,1,1,0,1,1,1,2,0,503,/'
reject_changed_observation forkOrdinal 'duplicating the local call event' 's/\[1,8,1,1,1,1,1,1,2,0,400,1,/[1,8,1,1,1,1,1,1,2,0,400,2,/'
reject_changed_observation forkOrdinal 'logging usage for the refusal' 's/\[1,7,1,1,0,1,1,1,2,0,400,1,0,/[1,7,1,1,0,1,1,1,2,0,400,1,1,/'
reject_changed_observation forkOrdinal 'launching a tool after refusal' 's/\[0,8,1,1,1,1,1,1,2,0,400,1,0,0,/[0,8,1,1,1,1,1,1,2,0,400,1,0,1,/'
reject_changed_observation forkOrdinal 'counting inherited and child calls together' 's/\[0,7,1,1,0,1,1,1,2,0,400,1,0,0,1,/[0,7,1,1,0,1,1,1,2,0,400,1,0,0,2,/'
reject_changed_observation forkOrdinal 'erasing the inherited bill' 's/\[1,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,/[1,8,1,1,1,1,1,1,2,0,400,1,0,0,1,0,/'
reject_changed_observation forkOrdinal 'replacing the stable stamp at unchanged cost' 's/\[1,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,/[1,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,0,/'
reject_changed_observation forkOrdinal 'writing to the source archive' 's/\[0,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,1,/[0,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,0,/'
reject_changed_observation forkOrdinal 'reusing the provider identity' 's/\[0,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,/[0,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,0,/'
reject_changed_observation forkOrdinal 'losing the error result' 's/\[1,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,/[1,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,0,/'
reject_changed_observation forkOrdinal 'double counting one stamp across two archives' 's/\[1,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,/[1,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,2,/'
reject_changed_observation forkOrdinal 'discarding the parent contribution' 's/\[0,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,/[0,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,0,/'
reject_changed_observation forkOrdinal 'doubling known cost without doubling calls' 's/\[0,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,/[0,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,20000,/'
reject_changed_observation forkOrdinal 'including a noncontributing session' 's/\[1,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,1,/[1,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,2,/'
reject_changed_observation forkOrdinal 'ignoring a post-marker repair' 's/\[0,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,1,1,/[0,8,1,1,1,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,1,0,/'
reject_changed_observation forkOrdinal 'counting the copied prefix in isolation' 's/\[1,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,1,0,/[1,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,1,1,/'
reject_changed_observation forkOrdinal 'using lifetime cost for an empty archive' 's/\[0,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,1,0,0,0,0,/[0,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,1,0,0,0,10000,/'
reject_changed_observation forkOrdinal 'counting a copied session as active' 's/\[1,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,1,0,0,0,0,0,0\]/[1,7,1,1,0,1,1,1,2,0,400,1,0,0,1,10000,1,1,1,1,1,100,7,10000,0,1,0,0,0,0,0,1]/'
reject_changed_observation acpPriority 'echoing the duplicated ID' 's/\[0,0,0,4,0,/[0,0,0,4,4,/'
reject_changed_observation acpPriority 'confusing a duplicate with a busy prompt' 's/\[1,0,0,4,0,32600,/[1,0,0,4,0,32000,/'
reject_changed_observation acpPriority 'returning null for a fresh busy request' 's/\[1,1,0,5,5,/[1,1,0,5,0,/'
reject_changed_observation acpPriority 'reporting a cap before the held answer' 's/\[0,1,0,5,5,32000,/[0,1,0,5,5,32603,/'
reject_changed_observation acpPriority 'dropping the live response ID' 's/\[0,2,0,4,4,/[0,2,0,4,0,/'
reject_changed_observation acpPriority 'omitting the end-turn result' 's/\[1,2,0,4,4,0,1,/[1,2,0,4,4,0,0,/'
reject_changed_observation acpPriority 'publishing an update for a busy prompt' 's/\[0,1,0,5,5,32000,0,0,/[0,1,0,5,5,32000,0,1,/'
reject_changed_observation acpPriority 'posting an extra request despite the cap' 's/\[1,3,0,6,6,32603,0,1,1,/[1,3,0,6,6,32603,0,1,2,/'
reject_changed_observation acpPriority 'dispatching a duplicate on the first chat' 's/\[0,0,0,4,0,32600,0,0,1,1,/[0,0,0,4,0,32600,0,0,1,2,/'
reject_changed_observation acpPriority 'logging a denied prompt' 's/\[0,3,0,6,6,32603,0,1,1,1,1,/[0,3,0,6,6,32603,0,1,1,1,2,/'
reject_changed_observation acpPriority 'starting a call on spending denial' 's/\[1,3,0,6,6,32603,0,1,1,1,1,1,/[1,3,0,6,6,32603,0,1,1,1,1,2,/'
reject_changed_observation acpPriority 'charging an unanswered job' 's/\[0,1,0,5,5,32000,0,0,1,1,1,1,0,/[0,1,0,5,5,32000,0,0,1,1,1,1,1,/'
reject_changed_observation acpPriority 'inventing a denied assistant message' 's/\[0,3,0,6,6,32603,0,1,1,1,1,1,1,1,/[0,3,0,6,6,32603,0,1,1,1,1,1,1,2,/'
reject_changed_observation acpPriority 'publishing a worker result after denial' 's/\[1,3,0,6,6,32603,0,1,1,1,1,1,1,1,1,/[1,3,0,6,6,32603,0,1,1,1,1,1,1,1,2,/'
reject_changed_observation acpPriority 'executing a graph for a native reply' 's/\[0,2,0,4,4,0,1,1,1,1,1,1,1,1,1,0,/[0,2,0,4,4,0,1,1,1,1,1,1,1,1,1,1,/'
reject_changed_observation acpPriority 'omitting the reviewed graph' 's/\[1,2,0,4,4,0,1,1,1,1,1,1,1,1,1,1,/[1,2,0,4,4,0,1,1,1,1,1,1,1,1,1,0,/'
reject_changed_observation acpPriority 'adding a transcript item while busy' 's/\[1,1,0,5,5,32000,0,0,1,1,1,1,0,0,0,0,1,/[1,1,0,5,5,32000,0,0,1,1,1,1,0,0,0,0,2,/'
reject_changed_observation acpPriority 'duplicating a posted call' 's/\[0,3,0,6,6,32603,0,1,1,1,1,1,1,1,1,0,2,1,/[0,3,0,6,6,32603,0,1,1,1,1,1,1,1,1,0,2,2,/'
reject_changed_observation acpPriority 'subtracting cached input from raw usage' 's/\[1,2,0,4,4,0,1,1,1,1,1,1,1,1,1,1,2,1,100,/[1,2,0,4,4,0,1,1,1,1,1,1,1,1,1,1,2,1,20,/'
reject_changed_observation acpPriority 'dropping measured cache reads' 's/\[0,2,0,4,4,0,1,1,1,1,1,1,1,1,1,0,2,1,100,80,/[0,2,0,4,4,0,1,1,1,1,1,1,1,1,1,0,2,1,100,0,/'
reject_changed_observation acpPriority 'dropping only extended writes' 's/\[1,2,0,4,4,0,1,1,1,1,1,1,1,1,1,1,2,1,100,80,5,/[1,2,0,4,4,0,1,1,1,1,1,1,1,1,1,1,2,1,100,80,3,/'
reject_changed_observation acpPriority 'attributing generated tokens to the wrong chat' 's/\[1,4,1,7,7,0,1,2,2,1,1,1,1,1,1,1,2,1,40,0,0,2,/[1,4,1,7,7,0,1,2,2,1,1,1,1,1,1,1,2,1,40,0,0,7,/'
reject_changed_observation acpPriority 'charging chat B at chat A cost' 's/\[0,4,1,7,7,0,1,2,2,1,1,1,1,1,1,0,2,1,40,0,0,2,10000,/[0,4,1,7,7,0,1,2,2,1,1,1,1,1,1,0,2,1,40,0,0,2,20000,/'
reject_changed_observation acpPriority 'losing a quote despite equal recorded cost' 's/\[0,3,0,6,6,32603,0,1,1,1,1,1,1,1,1,0,2,1,100,80,5,7,20000,20000,/[0,3,0,6,6,32603,0,1,1,1,1,1,1,1,1,0,2,1,100,80,5,7,20000,0,/'
reject_changed_observation acpPriority 'equating measured zero to absent reads' 's/\[1,4,1,7,7,0,1,2,2,1,1,1,1,1,1,1,2,1,40,0,0,2,10000,10000,1,/[1,4,1,7,7,0,1,2,2,1,1,1,1,1,1,1,2,1,40,0,0,2,10000,10000,0,/'
reject_changed_observation acpPriority 'leaking a rejected prompt across chats' 's/\[0,4,1,7,7,0,1,2,2,1,1,1,1,1,1,0,2,1,40,0,0,2,10000,10000,1,0\]/[0,4,1,7,7,0,1,2,2,1,1,1,1,1,1,0,2,1,40,0,0,2,10000,10000,1,1]/'
reject_changed_observation acpPriority 'sharing one billing ledger between chats' 's/\[1,4,1,7,7,0,1,2,2,1,1,1,1,1,1,1,2,1,/[1,4,1,7,7,0,1,2,2,1,1,1,1,1,1,1,2,2,/'
reject_changed_observation acpPriority 'returning busy after reaching the spending limit' 's/\[1,3,0,6,6,32603,/[1,3,0,6,6,32000,/'
reject_changed_observation acpPriority 'mistaking cap refusal for completion' 's/\[0,3,0,6,6,32603,0,/[0,3,0,6,6,32603,1,/'
reject_changed_observation acpPriority 'discarding the earlier chat update' 's/\[1,4,1,7,7,0,1,2,/[1,4,1,7,7,0,1,1,/'
reject_changed_observation editorRenewal 'carrying a prior counter into a new session' 's/\[0,15625,0,1,1,/[0,15625,0,2,1,/'
reject_changed_observation editorRenewal 'losing the saved usage at cancellation' 's/\[1,46875,1,1,1,/[1,46875,1,1,0,/'
reject_changed_observation editorRenewal 'finishing the interrupted prompt normally' 's/\[0,46875,0,1,1,1,/[0,46875,0,1,1,0,/'
reject_changed_observation editorRenewal 'keeping the cancelled socket alive' 's/\[1,15625,1,1,1,1,0,/[1,15625,1,1,1,1,1,/'
reject_changed_observation editorRenewal 'erasing the interrupted charge' 's/\[0,15625,1,1,1,1,0,15625,/[0,15625,1,1,1,1,0,0,/'
reject_changed_observation editorRenewal 'double charging the interrupted exchange' 's/\[1,46875,0,1,1,1,0,15625,/[1,46875,0,1,1,1,0,31250,/'
reject_changed_observation editorRenewal 'checking the broken index before the cap' 's/\[1,15625,1,1,1,1,0,15625,1,/[1,15625,1,1,1,1,0,15625,2,/'
reject_changed_observation editorRenewal 'misclassifying a local submission failure as spending denial' 's/\[0,46875,1,1,1,1,0,15625,2,/[0,46875,1,1,1,1,0,15625,1,/'
reject_changed_observation editorRenewal 'publishing a fresh marker on spending refusal' 's/\[0,15625,0,1,1,1,0,15625,1,0,/[0,15625,0,1,1,1,0,15625,1,1,/'
reject_changed_observation editorRenewal 'delaying publication until dispatch' 's/\[1,46875,1,1,1,1,0,15625,2,1,/[1,46875,1,1,1,1,0,15625,2,0,/'
reject_changed_observation editorRenewal 'retaining a socket at a denied stale marker' 's/\[1,15625,0,1,1,1,0,15625,1,0,0,/[1,15625,0,1,1,1,0,15625,1,0,1,/'
reject_changed_observation editorRenewal 'removing a renewed socket despite successful submission' 's/\[1,46875,0,1,1,1,0,15625,0,1,1,/[1,46875,0,1,1,1,0,15625,0,1,0,/'
reject_changed_observation editorRenewal 'removing a renewed socket on local rejection' 's/\[0,46875,1,1,1,1,0,15625,2,1,1,/[0,46875,1,1,1,1,0,15625,2,1,0,/'
reject_changed_observation editorRenewal 'making an extra request on strict failure' 's/\[1,46875,1,1,1,1,0,15625,2,1,1,0,/[1,46875,1,1,1,1,0,15625,2,1,1,1,/'
reject_changed_observation editorRenewal 'dispatching at spending equality' 's/\[0,15625,1,1,1,1,0,15625,1,0,0,0,/[0,15625,1,1,1,1,0,15625,1,0,0,1,/'
reject_changed_observation editorRenewal 'skipping the counter follow-up' 's/\[0,46875,0,1,1,1,0,15625,0,1,1,2,/[0,46875,0,1,1,1,0,15625,0,1,1,1,/'
reject_changed_observation editorRenewal 'billing a denied prompt' 's/\[1,15625,0,1,1,1,0,15625,1,0,0,0,0,/[1,15625,0,1,1,1,0,15625,1,0,0,0,1,/'
reject_changed_observation editorRenewal 'charging the malformed submission' 's/\[0,46875,1,1,1,1,0,15625,2,1,1,0,0,/[0,46875,1,1,1,1,0,15625,2,1,1,0,1,/'
reject_changed_observation editorRenewal 'settling only the final answer' 's/\[1,46875,0,1,1,1,0,15625,0,1,1,2,2,/[1,46875,0,1,1,1,0,15625,0,1,1,2,1,/'
reject_changed_observation editorRenewal 'servicing a disconnected probe' 's/\[1,15625,1,1,1,1,0,15625,1,0,0,0,0,0,/[1,15625,1,1,1,1,0,15625,1,0,0,0,0,1,/'
reject_changed_observation editorRenewal 'inheriting the dropped worker count' 's/\[1,46875,1,1,1,1,0,15625,2,1,1,0,0,1,/[1,46875,1,1,1,1,0,15625,2,1,1,0,0,2,/'
reject_changed_observation editorRenewal 'missing a successful model invocation' 's/\[0,46875,0,1,1,1,0,15625,0,1,1,2,2,2,/[0,46875,0,1,1,1,0,15625,0,1,1,2,2,1,/'
reject_changed_observation editorRenewal 'using the dropped generation on success' 's/\[1,46875,0,1,1,1,0,15625,0,1,1,2,2,2,1,/[1,46875,0,1,1,1,0,15625,0,1,1,2,2,2,2,/'
reject_changed_observation editorRenewal 'forgetting the local probe on repair' 's/\[0,46875,1,1,1,1,0,15625,2,1,1,0,0,1,2,/[0,46875,1,1,1,1,0,15625,2,1,1,0,0,1,1,/'
reject_changed_observation editorRenewal 'running a tool on spending refusal' 's/\[0,15625,0,1,1,1,0,15625,1,0,0,0,0,0,0,/[0,15625,0,1,1,1,0,15625,1,0,0,0,0,0,1,/'
reject_changed_observation editorRenewal 'renewing again at final denial' 's/\[1,46875,1,1,1,1,0,15625,2,1,1,0,0,1,2,1\]/[1,46875,1,1,1,1,0,15625,2,1,1,0,0,1,2,0]/'
reject_changed_observation editorRenewal 'changing a stale binding after the second denial' 's/\[0,15625,1,1,1,1,0,15625,1,0,0,0,0,0,0,1\]/[0,15625,1,1,1,1,0,15625,1,0,0,0,0,0,0,0]/'
reject_changed_observation withdrawal 'taking the first eligible line instead of the last' 's/\[5,3,1,2,4,3\]/[5,1,2,3,4,1]/'
reject_changed_observation foregroundPaid 'losing the simultaneous cancellation flag' 's/\[1,1,1,2,1,/[1,1,0,2,1,/'
reject_changed_observation foregroundPaid 'polling a screen instead of the plain queue' 's/\[0,0,1,2,0,/[0,0,1,1,0,/'
reject_changed_observation foregroundPaid 'losing the pre-existing entry' 's/\[0,1,0,2,1,/[0,1,0,2,0,/'
reject_changed_observation foregroundPaid 'consuming pending input at the decision' 's/\[1,1,1,2,1,1,/[1,1,1,2,1,0,/'
reject_changed_observation foregroundPaid 'inventing a new channel receive' 's/\[1,1,0,2,1,1,0,/[1,1,0,2,1,1,1,/'
reject_changed_observation foregroundPaid 'sampling an empty inbox despite pending input' 's/\[0,1,1,2,1,1,0,2,/[0,1,1,2,1,1,0,1,/'
reject_changed_observation foregroundPaid 'evaluating active after a waiting sample' 's/\[1,1,1,2,1,1,0,2,0,/[1,1,1,2,1,1,0,2,2,/'
reject_changed_observation foregroundPaid 'skipping active on empty input' 's/\[1,0,1,2,0,0,0,1,2,/[1,0,1,2,0,0,0,1,0,/'
reject_changed_observation foregroundPaid 'letting cancellation override a waiting entry' 's/\[0,1,1,2,1,1,0,2,0,0,/[0,1,1,2,1,1,0,2,0,2,/'
reject_changed_observation foregroundPaid 'passing the interruption check on cancel' 's/\[1,0,1,2,0,0,0,1,2,2,/[1,0,1,2,0,0,0,1,2,1,/'
reject_changed_observation foregroundPaid 'sampling price through cancellation' 's/\[0,0,1,2,0,0,0,1,2,2,0,/[0,0,1,2,0,0,0,1,2,2,1,/'
reject_changed_observation foregroundPaid 'saving through a waiting veto' 's/\[0,1,0,2,1,1,0,2,0,0,0,0,/[0,1,0,2,1,1,0,2,0,0,0,1,/'
reject_changed_observation foregroundPaid 'mistaking a nested visit for the final return' 's/\[1,0,1,2,0,0,0,1,2,2,0,0,19,/[1,0,1,2,0,0,0,1,2,2,0,0,18,/'
reject_changed_observation foregroundPaid 'reusing the final visit at delivery' 's/\[1,1,0,2,1,1,0,2,0,0,0,0,19,20,/[1,1,0,2,1,1,0,2,0,0,0,0,19,19,/'
reject_changed_observation foregroundPaid 'returning done from an interrupted queue' 's/\[1,0,1,2,0,0,0,1,2,2,0,0,19,20,2,/[1,0,1,2,0,0,0,1,2,2,0,0,19,20,1,/'
reject_changed_observation foregroundPaid 'failing the queue despite early decline' 's/\[1,1,1,2,1,1,0,2,0,0,0,0,19,20,1,/[1,1,1,2,1,1,0,2,0,0,0,0,19,20,2,/'
reject_changed_observation foregroundPaid 'beginning another turn despite pending input' 's/\[0,1,0,2,1,1,0,2,0,0,0,0,0,0,0,1,/[0,1,0,2,1,1,0,2,0,0,0,0,0,0,0,2,/'
reject_changed_observation foregroundPaid 'issuing a second ask through cancellation' 's/\[1,0,1,2,0,0,0,1,2,2,0,0,19,20,2,1,1,/[1,0,1,2,0,0,0,1,2,2,0,0,19,20,2,1,2,/'
reject_changed_observation foregroundPaid 'sending through the double veto' 's/\[1,1,1,2,1,1,0,2,0,0,0,0,19,20,1,1,1,1,/[1,1,1,2,1,1,0,2,0,0,0,0,19,20,1,1,1,2,/'
reject_changed_observation foregroundPaid 'retrying after a settled answer' 's/\[0,0,1,2,0,0,0,1,2,2,0,0,0,0,0,1,0,1,1,/[0,0,1,2,0,0,0,1,2,2,0,0,0,0,0,1,0,1,2,/'
reject_changed_observation foregroundPaid 'creating another model call without dispatch' 's/\[0,1,1,2,1,1,0,2,0,0,0,0,0,0,0,1,0,1,1,1,/[0,1,1,2,1,1,0,2,0,0,0,0,0,0,0,1,0,1,1,2,/'
reject_changed_observation foregroundPaid 'losing the usage record at interruption' 's/\[1,0,1,2,0,0,0,1,2,2,0,0,19,20,2,1,1,1,1,1,1,/[1,0,1,2,0,0,0,1,2,2,0,0,19,20,2,1,1,1,1,1,0,/'
reject_changed_observation foregroundPaid 'doubling the posted call count' 's/\[1,1,0,2,1,1,0,2,0,0,0,0,19,20,1,1,1,1,1,1,1,1,/[1,1,0,2,1,1,0,2,0,0,0,0,19,20,1,1,1,1,1,1,1,2,/'
reject_changed_observation foregroundPaid 'refunding the accepted answer on cancel' 's/\[0,0,1,2,0,0,0,1,2,2,0,0,0,0,0,1,0,1,1,1,1,1,3,/[0,0,1,2,0,0,0,1,2,2,0,0,0,0,0,1,0,1,1,1,1,1,0,/'
reject_changed_observation foregroundPaid 'counting measured cache reads again' 's/\[1,1,1,2,1,1,0,2,0,0,0,0,19,20,1,1,1,1,1,1,1,1,3,27,/[1,1,1,2,1,1,0,2,0,0,0,0,19,20,1,1,1,1,1,1,1,1,3,107,/'
reject_changed_observation foregroundPaid 'writing an unapproved reminder' 's/\[1,1,0,2,1,1,0,2,0,0,0,0,19,20,1,1,1,1,1,1,1,1,3,27,0,/[1,1,0,2,1,1,0,2,0,0,0,0,19,20,1,1,1,1,1,1,1,1,3,27,1,/'
reject_changed_observation foregroundPaid 'adding an interrupt note on queue decline' 's/\[0,1,1,2,1,1,0,2,0,0,0,0,0,0,0,1,0,1,1,1,1,1,3,27,0,0,/[0,1,1,2,1,1,0,2,0,0,0,0,0,0,0,1,0,1,1,1,1,1,3,27,0,1,/'
reject_changed_observation foregroundPaid 'reporting completion after interruption' 's/\[0,0,1,2,0,0,0,1,2,2,0,0,0,0,0,1,0,1,1,1,1,1,3,27,0,1,2,/[0,0,1,2,0,0,0,1,2,2,0,0,0,0,0,1,0,1,1,1,1,1,3,27,0,1,1,/'
reject_changed_observation foregroundPaid 'leaving the goal active on exit' 's/\[0,1,0,2,1,1,0,2,0,0,0,0,0,0,0,1,0,1,1,1,1,1,3,27,0,0,1,4,/[0,1,0,2,1,1,0,2,0,0,0,0,0,0,0,1,0,1,1,1,1,1,3,27,0,0,1,1,/'
reject_changed_observation foregroundPaid 'switching the session after posting' 's/\[1,0,1,2,0,0,0,1,2,2,0,0,19,20,2,1,1,1,1,1,1,1,3,27,0,1,2,4,1,/[1,0,1,2,0,0,0,1,2,2,0,0,19,20,2,1,1,1,1,1,1,1,3,27,0,1,2,4,0,/'
reject_changed_observation foregroundPaid 'replacing the stamp despite equal totals' 's/\[1,1,1,2,1,1,0,2,0,0,0,0,19,20,1,1,1,1,1,1,1,1,3,27,0,0,1,4,1,1\]/[1,1,1,2,1,1,0,2,0,0,0,0,19,20,1,1,1,1,1,1,1,1,3,27,0,0,1,4,1,0]/'
reject_changed_observation foregroundEvidence 'normalizing omission to JSON null' 's/\[0,0,0,0,0,/[0,0,1,0,0,/'
reject_changed_observation foregroundEvidence 'inventing a provider quote' 's/\[0,1,2,0,1,/[0,1,2,1,1,/'
reject_changed_observation foregroundEvidence 'calling missing reads measured' 's/\[1,0,0,0,0,/[1,0,0,0,1,/'
reject_changed_observation foregroundEvidence 'losing valid read telemetry with price' 's/\[1,1,2,0,1,/[1,1,2,0,0,/'
reject_changed_observation foregroundEvidence 'counting omission as measured zero' 's/\[0,0,0,0,0,0,/[0,0,0,0,0,1,/'
reject_changed_observation foregroundEvidence 'losing valid counts when unpriced' 's/\[0,1,2,0,1,1,/[0,1,2,0,1,0,/'
reject_changed_observation foregroundEvidence 'pricing the measured answer for free' 's/\[1,1,2,0,1,1,0,/[1,1,2,0,1,1,1,/'
reject_changed_observation foregroundEvidence 'publishing an unknown total as known' 's/\[1,0,0,0,0,0,0,0,/[1,0,0,0,0,0,0,1,/'
reject_changed_observation foregroundEvidence 'charging an omitted field' 's/\[0,0,0,0,0,0,0,0,0,/[0,0,0,0,0,0,0,0,1,/'
reject_changed_observation foregroundEvidence 'stripping measured input' 's/\[0,1,2,0,1,1,0,0,0,100,/[0,1,2,0,1,1,0,0,0,0,/'
reject_changed_observation foregroundEvidence 'dropping eighty reads' 's/\[1,1,2,0,1,1,0,0,0,100,80,/[1,1,2,0,1,1,0,0,0,100,0,/'
reject_changed_observation foregroundEvidence 'forgetting included writes' 's/\[0,1,2,0,1,1,0,0,0,100,80,5,/[0,1,2,0,1,1,0,0,0,100,80,0,/'
reject_changed_observation foregroundEvidence 'losing generated tokens' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,/[1,1,2,0,1,1,0,0,0,100,80,5,0,/'
reject_changed_observation foregroundEvidence 'treating omitted input as exact' 's/\[1,0,0,0,0,0,0,0,0,0,0,0,0,1,/[1,0,0,0,0,0,0,0,0,0,0,0,0,0,/'
reject_changed_observation foregroundEvidence 'debiting the cache reads twice' 's/\[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,/[0,1,2,0,1,1,0,0,0,100,80,5,7,0,107,/'
reject_changed_observation foregroundEvidence 'pausing before the active decision' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,4,/'
reject_changed_observation foregroundEvidence 'calling the native delivery hook on inactive progress' 's/\[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,0,/[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,/'
reject_changed_observation foregroundEvidence 'skipping the graph inactive poll' 's/\[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,/[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,0,/'
reject_changed_observation foregroundEvidence 'substituting the screen queue' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,1,/'
reject_changed_observation foregroundEvidence 'inventing a queued prompt' 's/\[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,/[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,2,/'
reject_changed_observation foregroundEvidence 'treating missing price as an inactive goal' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,1,/'
reject_changed_observation foregroundEvidence 'checking interruption after inactivity' 's/\[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,0,/[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,1,/'
reject_changed_observation foregroundEvidence 'charging a price decision through the usage veto' 's/\[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,0,0,0,0,0,0,/[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,0,0,0,0,0,2,/'
reject_changed_observation foregroundEvidence 'confusing unavailable spending with a reached cap' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,3,/'
reject_changed_observation foregroundEvidence 'losing the price cap' 's/\[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,/[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,0,/'
reject_changed_observation foregroundEvidence 'using zero subtotal as known spend' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,1,/'
reject_changed_observation foregroundEvidence 'saving after a failed price check' 's/\[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,/[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,1,/'
reject_changed_observation foregroundEvidence 'shifting finalization into delivery' 's/\[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,0,0,0,0,0,19,/[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,0,0,0,0,0,20,/'
reject_changed_observation foregroundEvidence 'reusing the finalization visit' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,19,/'
reject_changed_observation foregroundEvidence 'returning success after unknown price' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,2,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,1,/'
reject_changed_observation foregroundEvidence 'beginning after a usage stop' 's/\[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,0,0,0,0,0,19,20,1,1,/[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,0,0,0,0,0,19,20,1,2,/'
reject_changed_observation foregroundEvidence 'another private ask after refusal' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,2,1,1,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,2,1,2,/'
reject_changed_observation foregroundEvidence 'another logical send under unknown spending' 's/\[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,0,0,0,1,0,1,/[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,0,0,0,1,0,2,/'
reject_changed_observation foregroundEvidence 'hiding a physical retry' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,2,1,1,1,1,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,2,1,1,1,2,/'
reject_changed_observation foregroundEvidence 'losing the journal start' 's/\[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,/[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,/'
reject_changed_observation foregroundEvidence 'dropping a posting on error' 's/\[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,0,0,0,1,0,1,1,1,1,/[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,0,0,0,1,0,1,1,1,0,/'
reject_changed_observation foregroundEvidence 'writing a phantom reminder' 's/\[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,0,0,0,0,0,19,20,1,1,1,1,1,1,1,0,/[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,0,0,0,0,0,19,20,1,1,1,1,1,1,1,1,/'
reject_changed_observation foregroundEvidence 'reporting limit instead of pricing error' 's/\[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,0,0,0,1,0,1,1,1,1,0,3,/[0,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,0,0,0,1,0,1,1,1,1,0,4,/'
reject_changed_observation foregroundEvidence 'persisting the wrong goal on failed delivery' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,2,1,1,1,1,1,1,0,3,4,/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,2,1,1,1,1,1,1,0,3,5,/'
reject_changed_observation foregroundEvidence 'substituting the writer session on usage stop' 's/\[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,0,0,0,0,0,19,20,1,1,1,1,1,1,1,0,1,5,1,/[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,1,2,1,1,0,0,0,0,0,19,20,1,1,1,1,1,1,1,0,1,5,0,/'
reject_changed_observation foregroundEvidence 'changing the stamp despite equal totals' 's/\[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,2,1,1,1,1,1,1,0,3,4,1,1\]/[1,1,2,0,1,1,0,0,0,100,80,5,7,0,27,1,1,2,1,2,1,2,1,0,0,19,20,2,1,1,1,1,1,1,0,3,4,1,0]/'
reject_changed_observation peerGrant 'replacing the live chat with a new opener' 's/\[4,2,0,1,0,/[4,5,0,1,0,/'
reject_changed_observation peerGrant 'keeping the revoked grant during the disabling request' 's/\[3,3,0,0,0,/[3,3,1,0,0,/'
reject_changed_observation peerGrant 'restoring a grant file on idle refresh' 's/\[4,2,0,1,0,/[4,2,1,1,0,/'
reject_changed_observation peerGrant 'suppressing the existing live peer' 's/\[4,2,0,1,0,/[4,2,0,0,0,/'
reject_changed_observation peerGrant 'offering Bash to the fresh terminal after revocation' 's/\[5,4,0,0,0,/[5,4,0,1,0,/'
reject_changed_observation peerGrant 'losing inherited authority on the first resume' 's/\[2,2,1,1,1,/[2,2,1,0,1,/'
reject_changed_observation peerGrant 'keeping the revoked permission on the disabling terminal' 's/\[3,3,0,0,0,/[3,3,0,1,0,/'
reject_changed_observation peerGrant 'saving the stale active bit again' 's/\[4,2,0,1,0,/[4,2,0,1,1,/'
reject_changed_observation peerGrant 'leaking untrusted instructions through explicit Bash' 's/\[1,1,1,1,1,0,/[1,1,1,1,1,1,/'
reject_changed_observation peerGrant 'dropping the intervening user' 's/\[4,2,0,1,0,0,4,/[4,2,0,1,0,0,3,/'
reject_changed_observation peerGrant 'forgetting the intervening answer' 's/\[4,2,0,1,0,0,4,3,/[4,2,0,1,0,0,4,2,/'
reject_changed_observation peerGrant 'dispatching without a held lease' 's/\[4,2,0,1,0,0,4,3,1,/[4,2,0,1,0,0,4,3,0,/'
reject_changed_observation peerGrant 'retaining the lock across idle' 's/\[2,2,1,1,1,0,2,1,1,1,/[2,2,1,1,1,0,2,1,1,0,/'
reject_changed_observation peerGrant 'counting refresh as another open' 's/\[4,2,0,1,0,0,4,3,1,1,3,/[4,2,0,1,0,0,4,3,1,1,4,/'
reject_changed_observation peerGrant 'losing a payment on reopen' 's/\[5,4,0,0,0,0,5,4,1,1,4,5,/[5,4,0,0,0,0,5,4,1,1,4,4,/'
reject_changed_observation peerGrant 'copying a billing stamp while preserving totals' 's/\[4,2,0,1,0,0,4,3,1,1,3,4,4,/[4,2,0,1,0,0,4,3,1,1,3,4,3,/'
reject_changed_observation peerGrant 'restarting the meter on revocation' 's/\[3,3,0,0,0,0,3,2,1,1,3,3,3,3,/[3,3,0,0,0,0,3,2,1,1,3,3,3,1,/'
reject_changed_observation peerGrant 'discarding inherited input tokens' 's/\[2,2,1,1,1,0,2,1,1,1,2,2,2,2,80,/[2,2,1,1,1,0,2,1,1,1,2,2,2,2,40,/'
reject_changed_observation peerGrant 'dropping a peer output charge' 's/\[4,2,0,1,0,0,4,3,1,1,3,4,4,4,160,10,/[4,2,0,1,0,0,4,3,1,1,3,4,4,4,160,7,/'
reject_changed_observation peerGrant 'counting the cached prefix twice' 's/\[2,2,1,1,1,0,2,1,1,1,2,2,2,2,80,3,8,/[2,2,1,1,1,0,2,1,1,1,2,2,2,2,80,3,16,/'
reject_changed_observation peerGrant 'losing the saved user message' 's/\[5,4,0,0,0,0,5,4,1,1,4,5,5,5,200,15,8,5\]/[5,4,0,0,0,0,5,4,1,1,4,5,5,5,200,15,8,4]/'
reject_changed_observation ttyOrigin 'dispatching a folded bang draft' 's/\[0,1,1,1,1,/[0,0,1,1,1,/'
reject_changed_observation ttyOrigin 'parsing a folded model switch' 's/\[1,1,1,1,1,/[1,1,0,1,1,/'
reject_changed_observation ttyOrigin 'changing route after pasted data' 's/\[0,1,1,1,1,/[0,1,1,0,1,/'
reject_changed_observation ttyOrigin 'switching the session for the last turn' 's/\[1,1,1,1,1,/[1,1,1,1,0,/'
reject_changed_observation ttyOrigin 'omitting the explicit tool offer' 's/\[0,1,1,1,1,1,/[0,1,1,1,1,0,/'
reject_changed_observation ttyOrigin 'losing tools on the follow-up' 's/\[1,1,1,1,1,1,1,/[1,1,1,1,1,1,0,/'
reject_changed_observation ttyOrigin 'offering Bash while disabled' 's/\[0,1,1,1,1,1,1,0,/[0,1,1,1,1,1,1,1,/'
reject_changed_observation ttyOrigin 'dropping the re-enabled offer' 's/\[1,1,1,1,1,1,1,0,1,/[1,1,1,1,1,1,1,0,0,/'
reject_changed_observation ttyOrigin 'omitting the printed command from the tool reply' 's/\[1,1,1,1,1,1,1,0,1,1,/[1,1,1,1,1,1,1,0,1,0,/'
reject_changed_observation ttyOrigin 'consuming a command-shaped answer locally' 's/\[0,1,1,1,1,1,1,0,1,1,1,/[0,1,1,1,1,1,1,0,1,1,0,/'
reject_changed_observation ttyOrigin 'consuming the assistant menu command' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,/[1,1,1,1,1,1,1,0,1,1,1,0,/'
reject_changed_observation ttyOrigin 'hiding the denied command' 's/\[0,1,1,1,1,1,1,0,1,1,1,1,1,/[0,1,1,1,1,1,1,0,1,1,1,1,0,/'
reject_changed_observation ttyOrigin 'running before the first POST' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,1,0,/[1,1,1,1,1,1,1,0,1,1,1,1,1,1,/'
reject_changed_observation ttyOrigin 'executing printed text' 's/\[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,/[0,1,1,1,1,1,1,0,1,1,1,1,1,0,1,/'
reject_changed_observation ttyOrigin 'running an assistant answer' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,/[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,1,/'
reject_changed_observation ttyOrigin 'creating the marker without consent' 's/\[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,/[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,1,/'
reject_changed_observation ttyOrigin 'suppressing the authorized private execution' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,/[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,0,/'
reject_changed_observation ttyOrigin 'persisting a graph launch grant' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,/[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,/'
reject_changed_observation ttyOrigin 'retaining the disabled native grant' 's/\[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,/[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,1,/'
reject_changed_observation ttyOrigin 'persisting a graph menu grant' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,/[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,/'
reject_changed_observation ttyOrigin 'forgetting the re-enabled native grant' 's/\[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,1,/[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,0,/'
reject_changed_observation ttyOrigin 'sending an extra private prompt' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,4,/[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,5,/'
reject_changed_observation ttyOrigin 'counting a local command as a structured call' 's/\[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,1,4,1,/[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,1,4,2,/'
reject_changed_observation ttyOrigin 'dropping the completion record' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,4,1,1,/[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,4,1,0,/'
reject_changed_observation ttyOrigin 'billing a local command as a model tool' 's/\[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,1,4,1,1,1,/[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,1,4,1,1,2,/'
reject_changed_observation ttyOrigin 'losing the follow-up posting' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,4,1,1,1,4,/[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,4,1,1,1,3,/'
reject_changed_observation ttyOrigin 'turning a manual command into a result' 's/\[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,1,4,1,1,1,4,3,/[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,1,4,1,1,1,4,4,/'
reject_changed_observation ttyOrigin 'omitting a successful graph exit' 's/\[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,4,1,1,1,4,3,3,/[1,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,4,1,1,1,4,3,2,/'
reject_changed_observation ttyOrigin 'leaking a private item into the next request' 's/\[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,1,4,1,1,1,4,3,0,0\]/[0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,0,0,1,1,0,1,4,1,1,1,4,3,0,1]/'
reject_changed_observation ttyLaunch 'relabeling the checkpoint change as a pre-hook edit' 's/\[1,1,1,1,1,/[1,2,1,1,1,/'
reject_changed_observation ttyLaunch 'adding a model retry after cancellation' 's/\[1,3,1,1,1,/[1,3,2,1,1,/'
reject_changed_observation ttyLaunch 'omitting the original offer on late refusal' 's/\[1,2,1,1,1,/[1,2,1,0,1,/'
reject_changed_observation ttyLaunch 'switching before the first offer' 's/\[1,1,1,1,1,/[1,1,1,1,2,/'
reject_changed_observation ttyLaunch 'losing the checkpoint edit' 's/\[1,1,1,1,1,2,/[1,1,1,1,1,1,/'
reject_changed_observation ttyLaunch 'missing the pre-hook edit' 's/\[1,2,1,1,1,1,2,/[1,2,1,1,1,1,1,/'
reject_changed_observation ttyLaunch 'restoring the saved connection on join' 's/\[1,2,1,1,1,1,2,2,/[1,2,1,1,1,1,2,1,/'
reject_changed_observation ttyLaunch 'accepting a timed out checkpoint' 's/\[1,0,1,1,1,1,1,1,1,/[1,0,1,1,1,1,1,1,0,/'
reject_changed_observation ttyLaunch 'dispatching without a durable reservation' 's/\[0,1,1,1,1,2,0,2,1,1,/[0,1,1,1,1,2,0,2,1,0,/'
reject_changed_observation ttyLaunch 'starting a command before checkpoint release' 's/\[0,0,1,1,1,1,1,1,1,1,0,/[0,0,1,1,1,1,1,1,1,1,1,/'
reject_changed_observation ttyLaunch 'posting during the checkpoint wait' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,/[1,1,1,1,1,2,0,2,1,1,0,1,/'
reject_changed_observation ttyLaunch 'running the second slot under the first hook' 's/\[1,3,1,1,1,1,1,1,1,1,0,0,1,/[1,3,1,1,1,1,1,1,1,1,0,0,2,/'
reject_changed_observation ttyLaunch 'replacing pending before hook release' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,/[1,2,1,1,1,1,2,2,1,1,0,0,1,0,/'
reject_changed_observation ttyLaunch 'leaking the interrupted hook' 's/\[0,3,1,1,1,1,1,1,1,1,0,0,1,1,1,/[0,3,1,1,1,1,1,1,1,1,0,0,1,1,0,/'
reject_changed_observation ttyLaunch 'running a second pre-hook after identity loss' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,2,/'
reject_changed_observation ttyLaunch 'treating Escape as hook success' 's/\[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,/[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,/'
reject_changed_observation ttyLaunch 'executing despite a null exit' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,1,/'
reject_changed_observation ttyLaunch 'executing the interrupted suffix' 's/\[0,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,/[0,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,1,/'
reject_changed_observation ttyLaunch 'firing a post-hook without a launch' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,1,/'
reject_changed_observation ttyLaunch 'skipping post-turn on refusal' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,/'
reject_changed_observation ttyLaunch 'moving cancellation to before the hook' 's/\[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,/[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,2,/'
reject_changed_observation ttyLaunch 'losing the pre-spawn header' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,0,/'
reject_changed_observation ttyLaunch 'creating another header after identity loss' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,1,/'
reject_changed_observation ttyLaunch 'turning an interrupted slot into a placeholder' 's/\[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,/[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,0,/'
reject_changed_observation ttyLaunch 'inventing a result in the cancelled suffix' 's/\[0,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,0,/[0,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,3,/'
reject_changed_observation ttyLaunch 'starting a tool on Perform rejection' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,1,/'
reject_changed_observation ttyLaunch 'dropping the second identity refusal' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,1,/'
reject_changed_observation ttyLaunch 'reporting an exit for the header' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,0,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,1,/'
reject_changed_observation ttyLaunch 'excluding skipped tools from metadata' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,0,2,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,0,0,/'
reject_changed_observation ttyLaunch 'equating starts with spawned commands' 's/\[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,0,1,1,0,1,0,/[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,0,1,1,0,1,1,/'
reject_changed_observation ttyLaunch 'discarding the model call on early error' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,/'
reject_changed_observation ttyLaunch 'posting before recovery' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,1,/'
reject_changed_observation ttyLaunch 'deferring usage on a late refusal' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,0,2,0,1,1,1,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,0,2,0,1,1,0,/'
reject_changed_observation ttyLaunch 'charging another stamp before cancellation' 's/\[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,0,1,1,0,1,0,1,1,1,1,/[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,0,1,1,0,1,0,1,1,1,0,/'
reject_changed_observation ttyLaunch 'discarding the retained reservation' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,/'
reject_changed_observation ttyLaunch 'losing the interrupt marker' 's/\[0,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,0,1,1,0,1,0,1,1,1,1,0,1,/[0,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,0,1,1,0,1,0,1,1,1,1,0,0,/'
reject_changed_observation ttyLaunch 'ending the late refusal as graph failure' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,0,2,0,1,1,1,1,0,0,1,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,0,2,0,1,1,1,1,0,0,2,/'
reject_changed_observation ttyLaunch 'confusing graph failure with turn limit' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,1,/'
reject_changed_observation ttyLaunch 'repairing an already merged turn' 's/\[0,2,1,1,1,1,2,2,1,1,0,0,1,1,1,2,2,1,1,2,1,1,2,2,1,1,2,2,2,2,2,1,1,1,1,0,0,1,0,0,/[0,2,1,1,1,1,2,2,1,1,0,0,1,1,1,2,2,1,1,2,1,1,2,2,1,1,2,2,2,2,2,1,1,1,1,0,0,1,0,1,/'
reject_changed_observation ttyLaunch 'forgetting the deferred journal posting' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,0,/'
reject_changed_observation ttyLaunch 'repeating a payment on reopen' 's/\[1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,2,2,1,1,2,1,1,2,2,1,1,2,2,2,2,2,1,1,1,1,0,0,1,1,0,0,1,/[1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,2,2,1,1,2,1,1,2,2,1,1,2,2,2,2,2,1,1,1,1,0,0,1,1,0,0,2,/'
reject_changed_observation ttyLaunch 'substituting the deferred stamp' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,0,/'
reject_changed_observation ttyLaunch 'dropping read input on recovery' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,32,/'
reject_changed_observation ttyLaunch 'losing the measured reads' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,8,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,0,/'
reject_changed_observation ttyLaunch 'inventing a cache write' 's/\[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,0,2,0,1,1,1,1,0,0,1,1,0,0,1,1,40,8,0,/[1,2,1,1,1,1,2,2,1,1,0,0,1,1,1,1,1,0,0,0,1,3,1,0,2,2,2,2,0,2,0,1,1,1,1,0,0,1,1,0,0,1,1,40,8,1,/'
reject_changed_observation ttyLaunch 'dropping the interrupted output' 's/\[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,0,1,1,0,1,0,1,1,1,1,0,1,3,2,0,0,1,1,40,8,0,2,/[1,3,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,4,0,0,3,0,1,1,0,1,0,1,1,1,1,0,1,3,2,0,0,1,1,40,8,0,0,/'
reject_changed_observation ttyLaunch 'changing measured to unknown' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,8,0,2,1,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,8,0,2,0,/'
reject_changed_observation ttyLaunch 'confusing unknown cost with missing usage' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,8,0,2,1,1,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,8,0,2,1,0,/'
reject_changed_observation ttyLaunch 'inventing a local price' 's/\[1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,2,2,1,1,2,1,1,2,2,1,1,2,2,2,2,2,1,1,1,1,0,0,1,1,0,0,1,1,40,8,0,2,1,1,0,/[1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,2,2,1,1,2,1,1,2,2,1,1,2,2,2,2,2,1,1,1,1,0,0,1,1,0,0,1,1,40,8,0,2,1,1,1,/'
reject_changed_observation ttyLaunch 'retaining pending after recovery' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,8,0,2,1,1,0,0,/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,8,0,2,1,1,0,1,/'
reject_changed_observation ttyLaunch 'replaying commands at reopen' 's/\[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,8,0,2,1,1,0,0,1\]/[1,1,1,1,1,2,0,2,1,1,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,1,1,1,40,8,0,2,1,1,0,0,0]/'
reject_changed_observation lateLogin 'completing the held exchange during the challenger' 's/\[0,1,1,2,1,/[0,1,0,2,1,/'
reject_changed_observation lateLogin 'discarding the issued registration' 's/\[0,0,1,1,0,/[0,0,1,2,0,/'
reject_changed_observation lateLogin 'reusing the old registration on explicit replacement' 's/\[0,1,1,2,1,/[0,1,1,1,1,/'
reject_changed_observation lateLogin 'reusing a dynamic registration after logout' 's/\[0,4,1,1,2,/[0,4,1,2,2,/'
reject_changed_observation lateLogin 'sending an email hint from the original empty record' 's/\[0,0,1,1,0,/[0,0,1,1,2,/'
reject_changed_observation lateLogin 'omitting the retained email hint' 's/\[0,4,1,1,2,/[0,4,1,1,0,/'
reject_changed_observation lateLogin 'changing the host during an ordinary return' 's/\[0,4,1,1,2,1,/[0,4,1,1,2,0,/'
reject_changed_observation lateLogin 'reporting premature success at the held exchange' 's/\[0,0,1,1,0,1,0,/[0,0,1,1,0,1,1,/'
reject_changed_observation lateLogin 'rejecting an earlier captured subject after rotation' 's/\[0,5,0,0,0,0,1,/[0,5,0,0,0,0,3,/'
reject_changed_observation lateLogin 'accepting the current subject on the wrong ordinary browser' 's/\[1,5,0,0,0,0,3,/[1,5,0,0,0,0,1,/'
reject_changed_observation lateLogin 'accepting a scope-free return for plan use' 's/\[2,5,0,0,0,0,2,/[2,5,0,0,0,0,1,/'
reject_changed_observation lateLogin 'confusing an empty plan with a rejected replacement' 's/\[3,1,1,2,1,1,2,/[3,1,1,2,1,1,3,/'
reject_changed_observation lateLogin 'granting explicit replacement authority to an ordinary browser' 's/\[4,1,1,1,0,1,3,/[4,1,1,1,0,1,2,/'
reject_changed_observation lateLogin 'charging a second exchange on release' 's/\[0,5,0,0,0,0,1,0,/[0,5,0,0,0,0,1,1,/'
reject_changed_observation lateLogin 'omitting the discovery replay' 's/\[0,2,1,0,0,0,1,3,/[0,2,1,0,0,0,1,2,/'
reject_changed_observation lateLogin 'omitting the rotation revocation' 's/\[0,3,1,0,0,0,1,2,/[0,3,1,0,0,0,1,1,/'
reject_changed_observation lateLogin 'promoting an inactive subject on logout' 's/\[0,3,1,0,0,0,1,2,0,/[0,3,1,0,0,0,1,2,1,/'
reject_changed_observation lateLogin 'forgetting the second selection on rejected release' 's/\[1,5,0,0,0,0,3,0,0,1,/[1,5,0,0,0,0,3,0,0,0,/'
reject_changed_observation lateLogin 'using a plan bit after logout' 's/\[0,3,1,0,0,0,1,2,0,1,0,/[0,3,1,0,0,0,1,2,0,1,1,/'
reject_changed_observation lateLogin 'reporting an empty grant as absent' 's/\[2,5,0,0,0,0,2,0,1,0,0,1,/[2,5,0,0,0,0,2,0,1,0,0,0,/'
reject_changed_observation lateLogin 'reporting a retained registration as signed in' 's/\[0,3,1,0,0,0,1,2,0,1,0,0,/[0,3,1,0,0,0,1,2,0,1,0,1,/'
reject_changed_observation lateLogin 'erasing the previous registration after replacement' 's/\[0,1,1,2,1,1,1,1,0,1,1,1,1,/[0,1,1,2,1,1,1,1,0,1,1,1,0,/'
reject_changed_observation lateLogin 'clearing both accounts at logout' 's/\[0,3,1,0,0,0,1,2,0,1,0,0,1,1,/[0,3,1,0,0,0,1,2,0,1,0,0,1,0,/'
reject_changed_observation lateLogin 'restoring stale plan scope on release' 's/\[2,5,0,0,0,0,2,0,1,0,0,1,1,1,0,/[2,5,0,0,0,0,2,0,1,0,0,1,1,1,1,/'
reject_changed_observation lateLogin 'losing eligibility of an inactive saved record' 's/\[0,2,1,0,0,0,1,3,0,1,1,1,1,1,1,1,/[0,2,1,0,0,0,1,3,0,1,1,1,1,1,1,0,/'
reject_changed_observation lateLogin 'rewriting the original account on intervening rejection' 's/\[0,4,1,1,2,1,3,1,0,1,0,0,1,1,1,1,1,/[0,4,1,1,2,1,3,1,0,1,0,0,1,1,1,1,0,/'
reject_changed_observation lateLogin 'dropping registration during logout' 's/\[0,3,1,0,0,0,1,2,0,1,0,0,1,1,1,1,1,1,/[0,3,1,0,0,0,1,2,0,1,0,0,1,1,1,1,1,0,/'
reject_changed_observation lateLogin 'retaining logged-out material' 's/\[0,3,1,0,0,0,1,2,0,1,0,0,1,1,1,1,1,1,0,/[0,3,1,0,0,0,1,2,0,1,0,0,1,1,1,1,1,1,1,/'
reject_changed_observation lateLogin 'clearing plan metadata with local material' 's/\[0,3,1,0,0,0,1,2,0,1,0,0,1,1,1,1,1,1,0,1,/[0,3,1,0,0,0,1,2,0,1,0,0,1,1,1,1,1,1,0,0,/'
reject_changed_observation lateLogin 'allowing a scope-free active replacement' 's/\[3,1,1,2,1,1,2,1,0,1,0,1,1,1,1,1,1,1,1,0,0,/[3,1,1,2,1,1,2,1,0,1,0,1,1,1,1,1,1,1,1,0,1,/'
reject_changed_observation lateLogin 'restoring the cleared record from an old snapshot' 's/\[0,5,0,0,0,0,1,0,1,0,1,1,1,1,1,1,0,1,0,1,0,1,/[0,5,0,0,0,0,1,0,1,0,1,1,1,1,1,1,0,1,0,1,0,0,/'
reject_changed_observation lateLogin 'dropping a post-start subject label' 's/\[0,5,0,0,0,0,1,0,1,0,1,1,1,1,1,1,0,1,0,1,0,1,1,/[0,5,0,0,0,0,1,0,1,0,1,1,1,1,1,1,0,1,0,1,0,1,0,/'
reject_changed_observation lateLogin 'losing the second label on publication' 's/\[0,1,1,2,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,/[0,1,1,2,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,0,1,0,/'
reject_changed_observation lateLogin 'overwriting unrelated state on delayed release' 's/\[0,5,0,0,0,0,1,0,1,0,1,1,1,1,1,1,0,1,0,1,0,1,1,1,1,/[0,5,0,0,0,0,1,0,1,0,1,1,1,1,1,1,0,1,0,1,0,1,1,1,0,/'
reject_changed_observation lateLogin 'skipping rotation on a rejected cached bearer' 's/\[0,2,1,0,0,0,1,3,0,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,/[0,2,1,0,0,0,1,3,0,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,/'
reject_changed_observation lateLogin 'revoking the original instead of rotated marker' 's/\[0,3,1,0,0,0,1,2,0,1,0,0,1,1,1,1,1,1,0,1,0,0,1,1,1,0,1,/[0,3,1,0,0,0,1,2,0,1,0,0,1,1,1,1,1,1,0,1,0,0,1,1,1,0,0,/'
reject_changed_observation lateLogin 'writing on rejected identity' 's/\[1,5,0,0,0,0,3,0,0,1,0,0,1,1,1,1,1,1,0,1,0,1,1,1,1,0,0,1\]/[1,5,0,0,0,0,3,0,0,1,0,0,1,1,1,1,1,1,0,1,0,1,1,1,1,0,0,0]/'
reject_changed_observation lateLogin 'skipping the write on a scope denial' 's/\[2,5,0,0,0,0,2,0,1,0,0,1,1,1,0,0,0,1,0,1,0,1,1,1,1,0,0,0\]/[2,5,0,0,0,0,2,0,1,0,0,1,1,1,0,0,0,1,0,1,0,1,1,1,1,0,0,1]/'
reject_changed_observation dialogAccount 'dropping the billing label' 's/\[0,1,1,1,1,/[0,1,0,1,1,/'
reject_changed_observation dialogAccount 'hiding the sharing warning' 's/\[0,1,1,1,1,/[0,1,1,0,1,/'
reject_changed_observation dialogAccount 'hiding the omission warning' 's/\[0,1,1,1,1,/[0,1,1,1,0,/'
reject_changed_observation dialogAccount 'starting without private markers' 's/\[0,1,1,1,1,1,/[0,1,1,1,1,0,/'
reject_changed_observation dialogAccount 'forgetting the replacement before choice' 's/\[1,1,1,1,1,1,2,/[1,1,1,1,1,1,1,/'
reject_changed_observation dialogAccount 'keeping eligibility after logout' 's/\[2,1,1,1,1,1,1,0,/[2,1,1,1,1,1,1,1,/'
reject_changed_observation dialogAccount 'changing the conversation before choice' 's/\[1,0,1,1,1,1,2,1,1,/[1,0,1,1,1,1,2,1,0,/'
reject_changed_observation dialogAccount 'displaying a switch after Keep' 's/\[0,0,1,1,1,1,1,1,1,2,/[0,0,1,1,1,1,1,1,1,1,/'
reject_changed_observation dialogAccount 'declining a confirmed switch after logout' 's/\[2,1,1,1,1,1,1,0,1,1,2,/[2,1,1,1,1,1,1,0,1,1,1,/'
reject_changed_observation dialogAccount 'reusing a provider identity' 's/\[0,1,1,1,1,1,1,1,1,1,2,1,/[0,1,1,1,1,1,1,1,1,1,2,0,/'
reject_changed_observation dialogAccount 'duplicating the switch entry' 's/\[1,1,1,1,1,1,2,1,1,1,2,1,1,/[1,1,1,1,1,1,2,1,1,1,2,1,2,/'
reject_changed_observation dialogAccount 'dropping the prior user' 's/\[1,1,1,1,1,1,2,1,1,1,2,1,1,1,/[1,1,1,1,1,1,2,1,1,1,2,1,1,0,/'
reject_changed_observation dialogAccount 'dropping the prior answer' 's/\[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,/[1,1,1,1,1,1,2,1,1,1,2,1,1,1,0,/'
reject_changed_observation dialogAccount 'copying private reasoning on conversion' 's/\[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,/[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,/'
reject_changed_observation dialogAccount 'copying compaction state on conversion' 's/\[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,0,/[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,1,/'
reject_changed_observation dialogAccount 'forgetting the conversion notice' 's/\[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,0,1,/[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,0,0,/'
reject_changed_observation dialogAccount 'posting after logout' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,2,/'
reject_changed_observation dialogAccount 'pinning the dialog subject across replacement' 's/\[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,0,1,2,2,/[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,0,1,2,1,/'
reject_changed_observation dialogAccount 'sending a plan credential to the anonymous origin' 's/\[1,0,1,1,1,1,2,1,1,2,1,0,0,1,1,1,1,0,1,0,/[1,0,1,1,1,1,2,1,1,2,1,0,0,1,1,1,1,0,1,2,/'
reject_changed_observation dialogAccount 'ignoring plan streaming' 's/\[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,0,1,2,2,1,/[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,0,1,2,2,0,/'
reject_changed_observation dialogAccount 'omitting public history from the new destination' 's/\[0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,0,0,1,2,1,1,1,/[0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,0,0,1,2,1,1,0,/'
reject_changed_observation dialogAccount 'leaking private reasoning to the new destination' 's/\[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,0,1,2,2,1,1,0,/[1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,0,0,1,2,2,1,1,1,/'
reject_changed_observation dialogAccount 'leaking opaque state to the new destination' 's/\[0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,0,0,1,2,1,1,1,0,0,/[0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,0,0,1,2,1,1,1,0,1,/'
reject_changed_observation dialogAccount 'sending the notice on Keep' 's/\[0,0,1,1,1,1,1,1,1,2,1,0,0,1,1,1,1,0,1,0,0,1,1,1,0,/[0,0,1,1,1,1,1,1,1,2,1,0,0,1,1,1,1,0,1,0,0,1,1,1,1,/'
reject_changed_observation dialogAccount 'claiming a reply on failed selection' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,1,/'
reject_changed_observation dialogAccount 'dropping the unsent prompt' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,0,/'
reject_changed_observation dialogAccount 'erasing the local request start' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,1,/'
reject_changed_observation dialogAccount 'counting a refused request as settled' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,2,/'
reject_changed_observation dialogAccount 'posting usage without a reply' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,2,/'
reject_changed_observation dialogAccount 'reverting the adopted route after the error' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,1,/'
reject_changed_observation dialogAccount 'restoring the signed-out subject at restart' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,1,/'
reject_changed_observation dialogAccount 'resuming with the home default' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,1,/'
reject_changed_observation dialogAccount 'using the old grant at restart' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,1,/'
reject_changed_observation dialogAccount 'using the plan grant on a retained origin' 's/\[2,0,1,1,1,1,1,0,1,2,1,0,0,1,1,1,1,0,1,0,0,1,1,1,0,1,1,2,2,2,1,2,1,0,/[2,0,1,1,1,1,1,0,1,2,1,0,0,1,1,1,1,0,1,0,0,1,1,1,0,1,1,2,2,2,1,2,1,2,/'
reject_changed_observation dialogAccount 'ignoring streaming after restart' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,0,/'
reject_changed_observation dialogAccount 'losing portable history across restart' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,0,/'
reject_changed_observation dialogAccount 'restoring private reasoning after restart' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,1,/'
reject_changed_observation dialogAccount 'restoring provider-only records after restart' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,1,/'
reject_changed_observation dialogAccount 'removing the conversion notice after restart' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,0,/'
reject_changed_observation dialogAccount 'hiding the earlier failed prompt on resume' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,1,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,0,/'
reject_changed_observation dialogAccount 'inventing an answer after logout' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,1,0,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,1,1,/'
reject_changed_observation dialogAccount 'erasing the successful resumed reply' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,1,0,3,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,1,0,2,/'
reject_changed_observation dialogAccount 'saving a different final route' 's/\[2,0,1,1,1,1,1,0,1,2,1,0,0,1,1,1,1,0,1,0,0,1,1,1,0,1,1,2,2,2,1,2,1,0,0,1,1,1,0,1,1,3,1,/[2,0,1,1,1,1,1,0,1,2,1,0,0,1,1,1,1,0,1,0,0,1,1,1,0,1,1,2,2,2,1,2,1,0,0,1,1,1,0,1,1,3,2,/'
reject_changed_observation dialogAccount 'adding the refused call to the final bill' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,1,0,3,2,2,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,1,0,3,2,3,/'
reject_changed_observation dialogAccount 'silently using a different session' 's/\[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,1,0,3,2,2,1,/[2,1,1,1,1,1,1,0,1,1,2,1,1,1,1,0,0,1,0,0,0,0,0,0,0,2,1,2,1,1,2,2,2,2,1,1,0,0,1,1,0,3,2,2,0,/'
reject_changed_observation dialogAccount 'changing the home connection' 's/\[0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,0,0,1,2,1,1,1,0,0,1,1,1,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,2,2,1,1\]/[0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,0,0,1,2,1,1,1,0,0,1,1,1,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,2,2,1,0]/'
reject_changed_observation handoffCut 'dropping Start consent' 's/\[6,1,1,1,1,/[6,0,1,1,1,/'
reject_changed_observation handoffCut 'submitting despite Keep' 's/\[0,0,0,1,1,/[0,0,1,1,1,/'
reject_changed_observation handoffCut 'losing the parked edit' 's/\[2,1,0,1,1,/[2,1,0,0,1,/'
reject_changed_observation handoffCut 'omitting the workspace warning' 's/\[5,1,0,1,1,/[5,1,0,1,0,/'
reject_changed_observation handoffCut 'launching before the choice' 's/\[0,0,0,1,1,1,/[0,0,0,1,1,0,/'
reject_changed_observation handoffCut 'delaying the early replacement' 's/\[1,1,0,1,1,1,1,/[1,1,0,1,1,1,0,/'
reject_changed_observation handoffCut 'missing replacement while setting the model' 's/\[2,1,0,1,1,1,0,2,/[2,1,0,1,1,1,0,1,/'
reject_changed_observation handoffCut 'restoring the original inode' 's/\[2,1,0,1,1,1,0,2,1,/[2,1,0,1,1,1,0,2,0,/'
reject_changed_observation handoffCut 'confounding revision with choice removal' 's/\[1,1,0,1,1,1,1,0,1,1,/[1,1,0,1,1,1,1,0,1,0,/'
reject_changed_observation handoffCut 'opening on Keep' 's/\[0,0,0,1,1,1,0,0,0,1,0,/[0,0,0,1,1,1,0,0,0,1,1,/'
reject_changed_observation handoffCut 'opening on a stale confirmation' 's/\[1,1,0,1,1,1,1,0,1,1,0,/[1,1,0,1,1,1,1,0,1,1,1,/'
reject_changed_observation handoffCut 'erasing a stale launch' 's/\[2,1,0,1,1,1,0,2,1,1,1,/[2,1,0,1,1,1,0,2,1,1,0,/'
reject_changed_observation handoffCut 'starting outside the displayed project' 's/\[2,1,0,1,1,1,0,2,1,1,1,1,/[2,1,0,1,1,1,0,2,1,1,1,0,/'
reject_changed_observation handoffCut 'passing native environment markers' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,/[6,1,1,1,1,1,0,1,0,1,1,1,0,/'
reject_changed_observation handoffCut 'repeating initialization' 's/\[3,1,0,1,1,1,0,0,0,1,1,1,1,1,/[3,1,0,1,1,1,0,0,0,1,1,1,1,2,/'
reject_changed_observation handoffCut 'omitting an initialize result' 's/\[5,1,0,1,1,1,0,1,0,1,1,1,1,1,1,/[5,1,0,1,1,1,0,1,0,1,1,1,1,1,0,/'
reject_changed_observation handoffCut 'creating despite early staleness' 's/\[1,1,0,1,1,1,1,0,1,1,0,0,0,0,0,0,/[1,1,0,1,1,1,1,0,1,1,0,0,0,0,0,1,/'
reject_changed_observation handoffCut 'hiding a completed new-session request' 's/\[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,1,/[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,0,/'
reject_changed_observation handoffCut 'substituting the session cwd' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,/[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,0,/'
reject_changed_observation handoffCut 'exporting local MCP servers' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,/[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,0,/'
reject_changed_observation handoffCut 'requesting the session before initialization' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,/[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,1,/'
reject_changed_observation handoffCut 'claiming a reply before peer read' 's/\[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,1,1,1,3,4,/[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,1,1,1,3,2,/'
reject_changed_observation handoffCut 'inventing an offer' 's/\[3,1,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,0,/[3,1,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,/'
reject_changed_observation handoffCut 'ignoring the current selection' 's/\[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,/[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,0,/'
reject_changed_observation handoffCut 'setting an unavailable choice' 's/\[3,1,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,0,0,0,/[3,1,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,0,0,1,/'
reject_changed_observation handoffCut 'setting an already current choice' 's/\[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,/[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,1,/'
reject_changed_observation handoffCut 'configuring before the session reply' 's/\[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,/[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,3,/'
reject_changed_observation handoffCut 'confirming before the request' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,/[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,4,/'
reject_changed_observation handoffCut 'accepting a wrong current value' 's/\[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,0,/[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,/'
reject_changed_observation handoffCut 'installing after late revision loss' 's/\[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,2,/[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,/'
reject_changed_observation handoffCut 'merging absent and unconfirmed choices' 's/\[3,1,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,0,0,0,0,0,0,3,/[3,1,0,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,0,0,0,0,0,0,4,/'
reject_changed_observation handoffCut 'ignoring a rejected configuration' 's/\[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,0,4,0,/[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,0,4,1,/'
reject_changed_observation handoffCut 'falling through after installation' 's/\[5,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,/[5,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,0,/'
reject_changed_observation handoffCut 'prompting immediately on install' 's/\[5,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,0,/[5,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,/'
reject_changed_observation handoffCut 'losing one ordinary prompt' 's/\[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,1,/[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,0,/'
reject_changed_observation handoffCut 'sending before model confirmation' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,7,/[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,5,/'
reject_changed_observation handoffCut 'using a different session' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,7,1,/[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,7,0,/'
reject_changed_observation handoffCut 'appending an extra text block' 's/\[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,1,5,1,1,/[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,1,5,1,0,/'
reject_changed_observation handoffCut 'dropping a reply chunk' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,7,1,1,2,/[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,7,1,1,1,/'
reject_changed_observation handoffCut 'ending before the final chunk' 's/\[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,1,5,1,1,2,8,/[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,1,5,1,1,2,7,/'
reject_changed_observation handoffCut 'hiding an external reply' 's/\[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,1,5,1,1,2,8,1,/[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,1,5,1,1,2,8,0,/'
reject_changed_observation handoffCut 'forgetting messages on the stale path' 's/\[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,2,0,0,0,0,0,0,0,0,6,/[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,2,0,0,0,0,0,0,0,0,0,/'
reject_changed_observation handoffCut 'leaving the rejected child open' 's/\[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,0,4,0,0,0,0,0,0,0,0,6,1,/[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,0,4,0,0,0,0,0,0,0,0,6,0,/'
reject_changed_observation handoffCut 'sending native text before voluntary submission' 's/\[5,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,0,0,0,0,0,0,0,6,1,0,/[5,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,0,0,0,0,0,0,0,6,1,1,/'
reject_changed_observation handoffCut 'disclosing a parked canary' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,7,1,1,2,10,1,10,1,0,0,/[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,7,1,1,2,10,1,10,1,0,1,/'
reject_changed_observation handoffCut 'starting a fallback call after refusal' 's/\[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,0,4,0,0,0,0,0,0,0,0,6,1,0,0,0,/[4,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,0,4,0,0,0,0,0,0,0,0,6,1,0,0,1,/'
reject_changed_observation handoffCut 'billing a delegated answer locally' 's/\[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,7,1,1,2,10,1,10,1,0,0,0,0,/[6,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,1,7,1,1,2,10,1,10,1,0,0,0,1,/'
reject_changed_observation handoffCut 'appending the delegation to parked history' 's/\[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,1,5,1,1,2,8,1,8,1,0,0,0,0,1,/[7,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,3,4,1,1,0,0,0,0,5,1,1,5,1,1,2,8,1,8,1,0,0,0,0,0,/'
reject_changed_observation handoffCut 'changing the native route on installation' 's/\[5,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,0,0,0,0,0,0,0,6,1,0,0,0,0,1,1,/[5,1,0,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,5,1,0,0,0,0,0,0,0,6,1,0,0,0,0,1,0,/'
reject_changed_observation handoffCut 'publishing credentials on selection' 's/\[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,2,0,0,0,0,0,0,0,0,6,1,0,0,0,0,1,1,1\]/[2,1,0,1,1,1,0,2,1,1,1,1,1,1,1,1,1,1,3,4,1,0,1,5,6,1,2,0,0,0,0,0,0,0,0,6,1,0,0,0,0,1,1,0]/'
reject_changed_observation returnCut 'wrong native name' 's/\[2,2,1,0,1,/[2,1,1,0,1,/'
reject_changed_observation returnCut 'leaving on Keep' 's/\[0,2,0,1,1,/[0,2,1,1,1,/'
reject_changed_observation returnCut 'skipping stale challenge' 's/\[3,2,1,1,1,/[3,2,1,0,1,/'
reject_changed_observation returnCut 'missing native edit' 's/\[1,1,1,0,1,/[1,1,1,0,0,/'
reject_changed_observation returnCut 'absent old answer' 's/\[4,2,0,1,1,1,/[4,2,0,1,1,0,/'
reject_changed_observation returnCut 'displaying the edit on open' 's/\[1,1,1,0,1,1,0,/[1,1,1,0,1,1,1,/'
reject_changed_observation returnCut 'unbound peer' 's/\[0,2,0,1,1,1,0,1,/[0,2,0,1,1,1,0,0,/'
reject_changed_observation returnCut 'no first prompt' 's/\[2,2,1,0,1,1,0,1,1,/[2,2,1,0,1,1,0,1,0,/'
reject_changed_observation returnCut 'native log in delegated view' 's/\[1,1,1,0,1,1,0,1,1,0,/[1,1,1,0,1,1,0,1,1,1,/'
reject_changed_observation returnCut 'losing delegated text' 's/\[0,2,0,1,1,1,0,1,1,0,1,/[0,2,0,1,1,1,0,1,1,0,0,/'
reject_changed_observation returnCut 'selecting a different model' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,/[2,2,1,0,1,1,0,1,1,0,1,1,/'
reject_changed_observation returnCut 'missing no-import warning' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,/[2,2,1,0,1,1,0,1,1,0,1,2,0,/'
reject_changed_observation returnCut 'missing byte-identical replacement' 's/\[3,2,1,1,1,1,0,1,1,0,1,2,1,1,/[3,2,1,1,1,1,0,1,1,0,1,2,1,0,/'
reject_changed_observation returnCut 'altering replacement contents' 's/\[4,2,0,1,1,1,0,1,1,0,1,2,1,1,1,/[4,2,0,1,1,1,0,1,1,0,1,2,1,1,0,/'
reject_changed_observation returnCut 'closing peer during consent' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,0,/'
reject_changed_observation returnCut 'accepting stale Leave' 's/\[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,/[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,2,/'
reject_changed_observation returnCut 'validating despite Keep' 's/\[4,2,0,1,1,1,0,1,1,0,1,2,1,1,1,1,1,/[4,2,0,1,1,1,0,1,1,0,1,2,1,1,1,1,3,/'
reject_changed_observation returnCut 'disconnect on Keep' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,1,/'
reject_changed_observation returnCut 'stale return regains control' 's/\[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,/[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,2,/'
reject_changed_observation returnCut 'no native replay on Leave' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,0,/'
reject_changed_observation returnCut 'substituting edited answer' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,1,/'
reject_changed_observation returnCut 'showing peer answer on return' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,1,/'
reject_changed_observation returnCut 'displaying private note' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,1,/'
reject_changed_observation returnCut 'changing session despite Keep' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,2,/'
reject_changed_observation returnCut 'missing home model' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,1,/'
reject_changed_observation returnCut 'stale profile publication' 's/\[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,1,/[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,2,/'
reject_changed_observation returnCut 'sending after revision loss' 's/\[4,2,0,1,1,1,0,1,1,0,1,2,1,1,1,1,1,0,3,0,0,1,0,1,1,1,2,/[4,2,0,1,1,1,0,1,1,0,1,2,1,1,1,1,1,0,3,0,0,1,0,1,1,1,1,/'
reject_changed_observation returnCut 'dropping second answer' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,0,/'
reject_changed_observation returnCut 'failing to close on Leave' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,0,/'
reject_changed_observation returnCut 'starting another peer' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,2,/'
reject_changed_observation returnCut 'extra session creation' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,2,/'
reject_changed_observation returnCut 'reconfiguring external at exit' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,2,/'
reject_changed_observation returnCut 'extra peer prompt' 's/\[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,/[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,2,/'
reject_changed_observation returnCut 'lost update' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,1,/'
reject_changed_observation returnCut 'lost second finish' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,1,/'
reject_changed_observation returnCut 'extra frame' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,11,/'
reject_changed_observation returnCut 'missing EOF' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,0,/'
reject_changed_observation returnCut 'swapping equal-count envelopes' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,0,/'
reject_changed_observation returnCut 'sending native canary' 's/\[4,2,0,1,1,1,0,1,1,0,1,2,1,1,1,1,1,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,0,/[4,2,0,1,1,1,0,1,1,0,1,2,1,1,1,1,1,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,1,/'
reject_changed_observation returnCut 'starting native inference' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,1,/'
reject_changed_observation returnCut 'posting peer cost locally' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,1,/'
reject_changed_observation returnCut 'appending delegated transcript item' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,4,/'
reject_changed_observation returnCut 'moving user item' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,1,/'
reject_changed_observation returnCut 'dropping private item' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,0,/'
reject_changed_observation returnCut 'importing peer text' 's/\[4,2,0,1,1,1,0,1,1,0,1,2,1,1,1,1,1,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,/[4,2,0,1,1,1,0,1,1,0,1,2,1,1,1,1,1,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,1,/'
reject_changed_observation returnCut 'mutating parked log before quit' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,0,/'
reject_changed_observation returnCut 'switching native identity' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,0,/'
reject_changed_observation returnCut 'losing preferences on quit' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,0,/'
reject_changed_observation returnCut 'reopening wrong model' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,/'
reject_changed_observation returnCut 'missing old row on resume' 's/\[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,/[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,0,/'
reject_changed_observation returnCut 'showing edit on resume' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,1,/'
reject_changed_observation returnCut 'restoring delegated reply' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,0,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,1,/'
reject_changed_observation returnCut 'restoring second delegated reply' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,1,/'
reject_changed_observation returnCut 'assuming unchanged journal on resume' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,1,/'
reject_changed_observation returnCut 'restarting a delegated child' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,0,0,0,1,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,0,0,0,0,/'
reject_changed_observation returnCut 'skipping same-model home publication' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,1,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,/'
reject_changed_observation returnCut 'skipping same-model session publication' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,1,1,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,1,0,/'
reject_changed_observation returnCut 'mutating transcript across restart' 's/\[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,/[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,0,/'
reject_changed_observation returnCut 'adding two resume records at once' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,2,/'
reject_changed_observation returnCut 'using another chat for first marker' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,0,0,0,1,1,1,1,1,1,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,0,0,0,1,1,1,1,1,0,/'
reject_changed_observation returnCut 'losing model on second resume' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,0,0,0,1,1,1,1,1,1,2,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,0,0,0,1,1,1,1,1,1,1,/'
reject_changed_observation returnCut 'replaying old row twice' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,1,1,1,1,1,1,1,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,1,1,1,1,1,1,2,/'
reject_changed_observation returnCut 'rendering edit on second resume' 's/\[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,0,0,0,1,1,1,1,1,1,2,1,0,/[2,2,1,0,1,1,0,1,1,0,1,2,1,0,1,1,2,1,2,1,0,0,0,2,2,2,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,2,1,0,0,0,0,1,1,1,1,1,1,2,1,1,/'
reject_changed_observation returnCut 'showing peer on second resume' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1,1,1,1,0,0,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1,1,1,1,0,1,/'
reject_changed_observation returnCut 'leaking later peer text on second resume' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1,1,1,1,0,0,0,/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1,1,1,1,0,0,1,/'
reject_changed_observation returnCut 'suppressing second marker' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,2,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,1,/'
reject_changed_observation returnCut 'replacing first marker with equal count' 's/\[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1,1,1,1,0,0,0,2,1,/[3,2,1,1,1,1,0,1,1,0,1,2,1,1,1,1,3,0,3,0,0,1,0,1,1,1,2,0,0,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1,1,1,1,0,0,0,2,0,/'
reject_changed_observation returnCut 'changing messages on second resume' 's/\[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,2,1,1,/[1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,2,1,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,2,1,10,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,2,1,0,/'
reject_changed_observation returnCut 'posting on second resume' 's/\[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1,1,1,1,0,0,0,2,1,1,1\]/[0,2,0,1,1,1,0,1,1,0,1,2,1,0,1,1,1,0,3,0,0,1,0,1,1,1,1,1,0,1,1,1,2,4,2,14,1,1,0,0,0,3,2,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1,1,1,1,0,0,0,2,1,1,0]/'
reject_changed_observation busyPick 'missing lock contention' 's/\[0,1,1,1,1,/[0,0,1,1,1,/'
reject_changed_observation busyPick 'treating the choice as typed' 's/\[0,1,1,1,1,/[0,1,0,1,1,/'
reject_changed_observation busyPick 'starting on the requested alias' 's/\[0,1,1,1,1,/[0,1,1,2,1,/'
reject_changed_observation busyPick 'removing the live alias' 's/\[0,1,1,1,1,/[0,1,1,1,0,/'
reject_changed_observation busyPick 'hiding a duplicate label' 's/\[0,1,1,1,1,2,/[0,1,1,1,1,1,/'
reject_changed_observation busyPick 'selecting the wrong connection' 's/\[0,1,1,1,1,2,1,/[0,1,1,1,1,2,0,/'
reject_changed_observation busyPick 'losing the external row' 's/\[0,1,1,1,1,2,1,1,/[0,1,1,1,1,2,1,0,/'
reject_changed_observation busyPick 'typing before contention' 's/\[1,1,0,1,1,0,0,0,1,/[1,1,0,1,1,0,0,0,0,/'
reject_changed_observation busyPick 'checking the wrong lock' 's/\[0,1,1,1,1,2,1,1,1,1,/[0,1,1,1,1,2,1,1,1,0,/'
reject_changed_observation busyPick 'omitting reselection guidance' 's/\[0,1,1,1,1,2,1,1,1,1,1,/[0,1,1,1,1,2,1,1,1,1,0,/'
reject_changed_observation busyPick 'requesting a bare retry' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,/[0,1,1,1,1,2,1,1,1,1,1,1,/'
reject_changed_observation busyPick 'restoring a raw command' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,/[0,1,1,1,1,2,1,1,1,1,1,0,3,/'
reject_changed_observation busyPick 'dropping the ordinary draft' 's/\[1,1,0,1,1,0,0,0,1,1,0,1,2,/[1,1,0,1,1,0,0,0,1,1,0,1,1,/'
reject_changed_observation busyPick 'cancelling a manual command' 's/\[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,/[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,/'
reject_changed_observation busyPick 'releasing before rejection' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,0,/'
reject_changed_observation busyPick 'offering an early return' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,0,/'
reject_changed_observation busyPick 'exposing peer traffic on rejection' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,0,/'
reject_changed_observation busyPick 'not joining the competing holder' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,0,/'
reject_changed_observation busyPick 'leaving the file locked' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,0,/'
reject_changed_observation busyPick 'omitting the second Enter' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,0,/'
reject_changed_observation busyPick 'redirecting the retry' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,2,/'
reject_changed_observation busyPick 'ignoring the manual alias' 's/\[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,/[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,/'
reject_changed_observation busyPick 'configuring before status' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,/'
reject_changed_observation busyPick 'prompting on empty Enter' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,1,/'
reject_changed_observation busyPick 'forgetting the draft retry' 's/\[1,1,0,1,1,0,0,0,1,1,0,1,2,1,1,1,1,1,1,1,0,1,/[1,1,0,1,1,0,0,0,1,1,0,1,2,1,1,1,1,1,1,1,0,0,/'
reject_changed_observation busyPick 'misrouting the voluntary prompt' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,2,/'
reject_changed_observation busyPick 'substituting a prompt session' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,0,/'
reject_changed_observation busyPick 'dropping the lease during the prompt' 's/\[1,1,0,1,1,0,0,0,1,1,0,1,2,1,1,1,1,1,1,1,0,1,1,1,1,/[1,1,0,1,1,0,0,0,1,1,0,1,2,1,1,1,1,1,1,1,0,1,1,1,0,/'
reject_changed_observation busyPick 'displaying a different model' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,2,/'
reject_changed_observation busyPick 'overwriting the parked state' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,/'
reject_changed_observation busyPick 'failing to reopen the duplicate picker' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,1,/'
reject_changed_observation busyPick 'losing the fresh target' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,0,/'
reject_changed_observation busyPick 'skipping the Leave prompt' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,0,/'
reject_changed_observation busyPick 'resuming the wrong model' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,1,/'
reject_changed_observation busyPick 'leaving a peer live on return' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,0,/'
reject_changed_observation busyPick 'spawning a second peer' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,2,/'
reject_changed_observation busyPick 'allocating an extra session' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,2,/'
reject_changed_observation busyPick 'skipping activation' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,0,/'
reject_changed_observation busyPick 'sending an alias request after cancellation' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,1,/'
reject_changed_observation busyPick 'sending an alias request on draft retry' 's/\[1,1,0,1,1,0,0,0,1,1,0,1,2,1,1,1,1,1,1,1,0,1,1,1,1,1,1,2,1,1,3,1,1,1,1,0,/[1,1,0,1,1,0,0,0,1,1,0,1,2,1,1,1,1,1,1,1,0,1,1,1,1,1,1,2,1,1,3,1,1,1,1,1,/'
reject_changed_observation busyPick 'faking manual activation locally' 's/\[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,2,1,1,2,1,2,1,1,3,1,1,1,1,1,/[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,2,1,1,2,1,2,1,1,3,1,1,1,1,0,/'
reject_changed_observation busyPick 'inserting a switch before the voluntary prompt' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,7,/'
reject_changed_observation busyPick 'swapping manual request order' 's/\[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,2,1,1,2,1,2,1,1,3,1,1,1,1,1,7,9,/[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,2,1,1,2,1,2,1,1,3,1,1,1,1,1,7,7,/'
reject_changed_observation busyPick 'duplicating a draft prompt' 's/\[1,1,0,1,1,0,0,0,1,1,0,1,2,1,1,1,1,1,1,1,0,1,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,/[1,1,0,1,1,0,0,0,1,1,0,1,2,1,1,1,1,1,1,1,0,1,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,2,/'
reject_changed_observation busyPick 'finishing twice' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,2,/'
reject_changed_observation busyPick 'hiding two switch frames' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,12,/'
reject_changed_observation busyPick 'losing frame order' 's/\[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,2,1,1,2,1,2,1,1,3,1,1,1,1,1,7,9,1,1,12,1,/[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,2,1,1,2,1,2,1,1,3,1,1,1,1,1,7,9,1,1,12,0,/'
reject_changed_observation busyPick 'starting native inference' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,0,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,1,/'
reject_changed_observation busyPick 'billing the delegated answer' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,0,0,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,0,1,/'
reject_changed_observation busyPick 'leaking into saved history' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,0,0,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,0,0,0,/'
reject_changed_observation busyPick 'replacing the parked chat' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,0,0,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,0,0,1,0,/'
reject_changed_observation busyPick 'forgetting the fresh native preference' 's/\[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,0,0,1,1,1,/[0,1,1,1,1,2,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,2,1,1,3,1,1,1,1,0,0,7,1,1,10,1,0,0,1,1,0,/'
reject_changed_observation busyPick 'changing the provider listing' 's/\[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,2,1,1,2,1,2,1,1,3,1,1,1,1,1,7,9,1,1,12,1,0,0,1,1,1,1\]/[2,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,2,1,1,2,1,2,1,1,3,1,1,1,1,1,7,9,1,1,12,1,0,0,1,1,1,0]/'
reject_changed_observation repairPick 'dropping seed reply' 's/\[0,1,1,1,0,/[0,0,1,1,0,/'
reject_changed_observation repairPick 'losing actual picker focus' 's/\[1,1,1,1,1,/[1,1,0,1,1,/'
reject_changed_observation repairPick 'cutting before idle' 's/\[2,1,1,1,0,/[2,1,1,0,0,/'
reject_changed_observation repairPick 'omitting invalid config' 's/\[1,1,1,1,1,/[1,1,1,1,0,/'
reject_changed_observation repairPick 'failing to move the original' 's/\[2,1,1,1,0,1,/[2,1,1,1,0,0,/'
reject_changed_observation repairPick 'rejecting the valid control' 's/\[0,1,1,1,0,0,1,/[0,1,1,1,0,0,0,/'
reject_changed_observation repairPick 'confirming invalid choice' 's/\[1,1,1,1,1,0,0,/[1,1,1,1,1,0,1,/'
reject_changed_observation repairPick 'reporting stale selection success' 's/\[2,1,1,1,0,1,0,/[2,1,1,1,0,1,1,/'
reject_changed_observation repairPick 'misdiagnosing invalid setting' 's/\[1,1,1,1,1,0,0,1,/[1,1,1,1,1,0,0,0,/'
reject_changed_observation repairPick 'missing repair advice' 's/\[1,1,1,1,1,0,0,1,1,/[1,1,1,1,1,0,0,1,0,/'
reject_changed_observation repairPick 'missing replacement notice' 's/\[2,1,1,1,0,1,0,0,0,1,/[2,1,1,1,0,1,0,0,0,0,/'
reject_changed_observation repairPick 'keeping picker open' 's/\[0,1,1,1,0,0,1,0,0,0,1,/[0,1,1,1,0,0,1,0,0,0,0,/'
reject_changed_observation repairPick 'dropping the parked line' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,/[2,1,1,1,0,1,0,0,0,1,1,0,/'
reject_changed_observation repairPick 'prepending rejected command on repair' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,/[1,1,1,1,1,0,0,1,1,0,1,1,1,/'
reject_changed_observation repairPick 'prepending rejected command on removal' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,/[2,1,1,1,0,1,0,0,0,1,1,1,1,/'
reject_changed_observation repairPick 'leaking the lock' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,0,/'
reject_changed_observation repairPick 'reusing old chat' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,1,/'
reject_changed_observation repairPick 'replacing repaired lock' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,0,/'
reject_changed_observation repairPick 'reusing removed provider identity' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,1,/'
reject_changed_observation repairPick 'ignoring failed repair' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,0,/'
reject_changed_observation repairPick 'publishing broken selection' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,2,/'
reject_changed_observation repairPick 'saving removed selection at home' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,2,/'
reject_changed_observation repairPick 'prompting during recovery' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,0,/'
reject_changed_observation repairPick 'resetting cursor in repaired session' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,0,/'
reject_changed_observation repairPick 'resetting cursor in new chat' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,0,/'
reject_changed_observation repairPick 'missing accepted model on wire' 's/\[0,1,1,1,0,0,1,0,0,0,1,1,0,1,1,1,1,0,2,2,1,1,2,/[0,1,1,1,0,0,1,0,0,0,1,1,0,1,1,1,1,0,2,2,1,1,1,/'
reject_changed_observation repairPick 'using failed model after repair' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,2,/'
reject_changed_observation repairPick 'using failed model on new chat' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,2,/'
reject_changed_observation repairPick 'missing prior pair on repair' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,0,/'
reject_changed_observation repairPick 'transferring old pair to replacement' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,1,/'
reject_changed_observation repairPick 'duplicating edited input' 's/\[0,1,1,1,0,0,1,0,0,0,1,1,0,1,1,1,1,0,2,2,1,1,2,1,1,/[0,1,1,1,0,0,1,0,0,0,1,1,0,1,1,1,1,0,2,2,1,1,2,1,2,/'
reject_changed_observation repairPick 'sending restored command' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,0,/'
reject_changed_observation repairPick 'ignoring reselection' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,0,/'
reject_changed_observation repairPick 'keeping old model despite reselection' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,/'
reject_changed_observation repairPick 'forgetting edited pair' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,1,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,0,/'
reject_changed_observation repairPick 'retaining old pair after removal' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,1,4,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,1,6,/'
reject_changed_observation repairPick 'corrupting saved input' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,6,1,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,6,0,/'
reject_changed_observation repairPick 'adding phantom call' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,1,4,1,2,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,1,4,1,3,/'
reject_changed_observation repairPick 'skipping settlement' 's/\[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,6,1,3,3,/[1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,6,1,3,2,/'
reject_changed_observation repairPick 'diverging preferences' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,1,4,1,2,2,1,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,1,4,1,2,2,0,/'
reject_changed_observation repairPick 'mutating archived source' 's/\[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,1,4,1,2,2,1,1,/[2,1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,3,1,4,1,2,2,1,0,/'
reject_changed_observation repairPick 'leaking requests after quit' 's/\[0,1,1,1,0,0,1,0,0,0,1,1,0,1,1,1,1,0,2,2,1,1,2,1,1,1,1,3,1,6,1,3,3,1,0,1\]/[0,1,1,1,0,0,1,0,0,0,1,1,0,1,1,1,1,0,2,2,1,1,2,1,1,1,1,3,1,6,1,3,3,1,0,0]/'
reject_changed_observation ttyPrefix 'omitting goal activation' 's/\[0,1,1,1,3,1,2,3,1,/[0,1,1,1,3,1,2,3,0,/'
reject_changed_observation ttyPrefix 'changing the sent objective' 's/\[0,1,1,1,3,1,2,3,1,1,/[0,1,1,1,3,1,2,3,1,0,/'
reject_changed_observation ttyPrefix 'granting an extra tool' 's/\[1,1,1,1,3,/[1,1,1,1,4,/'
reject_changed_observation ttyPrefix 'reordering the tool schema' 's/\[1,1,1,1,3,1,/[1,1,1,1,3,3,/'
reject_changed_observation ttyPrefix 'skipping the checkpoint' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,/[0,1,1,1,3,1,2,3,1,1,1,0,/'
reject_changed_observation ttyPrefix 'replacing the reserved stamp' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,/[0,1,1,1,3,1,2,3,1,1,1,1,0,/'
reject_changed_observation ttyPrefix 'starting before release' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,/[1,1,1,1,3,1,2,3,1,1,1,1,1,1,/'
reject_changed_observation ttyPrefix 'charging at checkpoint' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,1,/'
reject_changed_observation ttyPrefix 'losing the pre-hook' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,0,/'
reject_changed_observation ttyPrefix 'starting twice' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,/[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,2,/'
reject_changed_observation ttyPrefix 'rewriting during the hook' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,0,/'
reject_changed_observation ttyPrefix 'parking before the hook' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,/[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,0,/'
reject_changed_observation ttyPrefix 'missing the last replacement' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,/'
reject_changed_observation ttyPrefix 'skipping a permitted command' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,/[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,0,/'
reject_changed_observation ttyPrefix 'launching despite replacement' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,1,/'
reject_changed_observation ttyPrefix 'running a revoked post-Bash hook' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,1,/'
reject_changed_observation ttyPrefix 'dropping post-turn on refusal' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,0,/'
reject_changed_observation ttyPrefix 'recording command output on refusal' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,2,/'
reject_changed_observation ttyPrefix 'assigning a successful tool result' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,1,/'
reject_changed_observation ttyPrefix 'reporting a process exit on refusal' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,1,/'
reject_changed_observation ttyPrefix 'counting a refused launch as Bash' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,1,/'
reject_changed_observation ttyPrefix 'permuting the audit trail' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,/[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,0,/'
reject_changed_observation ttyPrefix 'posting twice' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,2,/'
reject_changed_observation ttyPrefix 'orphaning the stamp' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,0,/'
reject_changed_observation ttyPrefix 'leaving a pending response' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,0,/[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,/'
reject_changed_observation ttyPrefix 'counting cached reads as new input' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,0,40,8,/[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,0,40,0,/'
reject_changed_observation ttyPrefix 'forgetting the goal debit' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,34,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,0,/'
reject_changed_observation ttyPrefix 'substituting saved history' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,/[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,0,/'
reject_changed_observation ttyPrefix 'sending a retry' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,2,1,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,2,0,/'
reject_changed_observation ttyPrefix 'holding through idle' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,1,1,1,/[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,1,1,2,/'
reject_changed_observation ttyPrefix 'losing the lock during send' 's/\[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,1,1,1,2,/[0,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,1,1,1,1,/'
reject_changed_observation ttyPrefix 'losing the lock at reserve' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,2,1,1,2,2,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,2,1,1,2,1,/'
reject_changed_observation ttyPrefix 'losing the lock at hook' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,2,1,1,2,2,2,/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,2,1,1,2,2,1,/'
reject_changed_observation ttyPrefix 'leaking the lock after exit' 's/\[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,2,1,1,2,2,2,1\]/[1,1,1,1,3,1,2,3,1,1,1,1,1,0,0,1,1,1,1,2,1,0,0,1,1,1,2,0,1,0,1,1,1,1,1,0,40,8,0,2,1,1,1,34,0,1,2,1,1,2,2,2,2]/'
reject_changed_observation ttyPark 'dispatching before idle release' 's/\[0,1,2,1,1,/[0,2,2,1,1,/'
reject_changed_observation ttyPark 'exposing the reservation to another holder' 's/\[1,1,2,1,1,/[1,1,1,1,1,/'
reject_changed_observation ttyPark 'losing the new route' 's/\[2,1,2,2,1,/[2,1,2,1,1,/'
reject_changed_observation ttyPark 'writing the replacement into session metadata' 's/\[3,1,1,2,2,/[3,1,1,2,1,/'
reject_changed_observation ttyPark 'submitting twice' 's/\[5,1,1,2,2,1,/[5,1,1,2,2,2,/'
reject_changed_observation ttyPark 'dropping Bash from the offer' 's/\[0,1,2,1,1,1,3,1,/[0,1,2,1,1,1,3,0,/'
reject_changed_observation ttyPark 'losing the unperformed reservation' 's/\[2,1,2,2,1,1,3,1,2,3,1,/[2,1,2,2,1,1,3,1,2,3,0,/'
reject_changed_observation ttyPark 'changing the pending identity' 's/\[1,1,2,1,1,1,3,1,2,3,1,1,/[1,1,2,1,1,1,3,1,2,3,1,0,/'
reject_changed_observation ttyPark 'losing the transcript generation' 's/\[4,1,1,2,2,1,3,1,2,3,0,0,1,/[4,1,1,2,2,1,3,1,2,3,0,0,0,/'
reject_changed_observation ttyPark 'leaving a goal active after error' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,/[3,1,1,2,2,1,3,1,2,3,0,0,1,1,/'
reject_changed_observation ttyPark 'changing the goal cap' 's/\[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,/[4,1,1,2,2,1,3,1,2,3,0,0,1,2,34,/'
reject_changed_observation ttyPark 'charging before release' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,/[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,34,/'
reject_changed_observation ttyPark 'parking before settlement' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,/'
reject_changed_observation ttyPark 'losing goal usage only on quit' 's/\[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,/[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,/'
reject_changed_observation ttyPark 'repairing lifetime but not the goal' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,/[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,/'
reject_changed_observation ttyPark 'counting usage again on second reopen' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,68,/'
reject_changed_observation ttyPark 'estimating known units' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,1,/'
reject_changed_observation ttyPark 'rewriting clean reopen status' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,/[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,1,/'
reject_changed_observation ttyPark 'starting a second session early' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,/'
reject_changed_observation ttyPark 'skipping a passive open' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,1,/'
reject_changed_observation ttyPark 'relaunching the model' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,/[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,2,/'
reject_changed_observation ttyPark 'dropping the durable call' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,/[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,0,/'
reject_changed_observation ttyPark 'starting a denied tool' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,1,/'
reject_changed_observation ttyPark 'ending an unstarted tool' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,1,/'
reject_changed_observation ttyPark 'reporting graph success' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,2,/'
reject_changed_observation ttyPark 'losing the failure result' 's/\[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,/[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,0,/'
reject_changed_observation ttyPark 'posting twice with unchanged spending' 's/\[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,/[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,2,/'
reject_changed_observation ttyPark 'deferring the charge until restart' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,0,/'
reject_changed_observation ttyPark 'repairing an already merged transcript' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,0,/[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,1,/'
reject_changed_observation ttyPark 'repairing twice on restart' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,1,/'
reject_changed_observation ttyPark 'substituting the original stamp' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,0,/'
reject_changed_observation ttyPark 'leaving the billing receipt open' 's/\[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,0,0,0,1,0,/[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,0,0,0,1,1,/'
reject_changed_observation ttyPark 'dropping lifetime accounting' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,/[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,0,/'
reject_changed_observation ttyPark 'inflating the turn counter' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,2,/'
reject_changed_observation ttyPark 'billing an unstarted tool' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,/[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,1,1,/'
reject_changed_observation ttyPark 'counting a Bash launch' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,1,/'
reject_changed_observation ttyPark 'dropping cached reads' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,0,/'
reject_changed_observation ttyPark 'inventing a known rate' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,1,/'
reject_changed_observation ttyPark 'appending a duplicate result' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,4,/'
reject_changed_observation ttyPark 'omitting the interrupted output' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,0,/'
reject_changed_observation ttyPark 'dropping the turn marker' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,0,/'
reject_changed_observation ttyPark 'marking an effect' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,1,/'
reject_changed_observation ttyPark 'executing a command on reopen' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,/[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,1,/'
reject_changed_observation ttyPark 'issuing another provider request' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,2,/'
reject_changed_observation ttyPark 'altering the goal after settlement' 's/\[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,1,/[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,/'
reject_changed_observation ttyPark 'changing lifetime usage after reopen' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,1,1,/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,1,0,/'
reject_changed_observation ttyPark 'permuting journal events' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,1\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,0]/'
reject_changed_observation ttyRefusal 'discarding the reserved reply' 's/\[1,1,2,1,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,1,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0\]/[1,1,2,1,1,1,3,1,2,3,0,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,1,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'changing the pending stamp' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0\]/[2,1,2,2,1,1,3,1,2,3,1,0,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'launching a refused command' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,1,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2]/'
reject_changed_observation ttyRefusal 'losing the lock before Perform' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0\]/[2,1,1,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'dropping the route replacement' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0\]/[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,1,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'replacing the connection ID too' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0\]/[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,2,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'changing unrelated options' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0\]/[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,0,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'changing the home base' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,1,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0\]/[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,0,1,0,35,1,1,40,8,0,2,34,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'trusting historical Bash authority on reopen' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,1,1,1,0,2,1,1,1,1,1,1,1,1,40,8,0,2,34,1,0,1,1,0\]/[5,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,1,1,1,0,2,1,1,1,1,2,1,1,1,40,8,0,2,34,1,0,1,1,0]/'
reject_changed_observation ttyRefusal 'dispatching a tool on refusal' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,1,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2]/'
reject_changed_observation ttyRefusal 'reporting successful execution' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,1,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2]/'
reject_changed_observation ttyRefusal 'discarding the failure' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,0,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2]/'
reject_changed_observation ttyRefusal 'inventing an execution in the transcript' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,0,1,0,0,1,0,0,1,0,2,1,1,1,1,0,1,1,1,40,8,0,2,34,1,34,0,1,2]/'
reject_changed_observation ttyRefusal 'omitting passive billing identity' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,1,1,1,0,2,1,1,1,1,1,1,1,1,40,8,0,2,34,1,0,1,1,0\]/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,0,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,1,1,1,0,2,1,1,1,1,1,1,1,1,40,8,0,2,34,1,0,1,1,0]/'
reject_changed_observation ttyRefusal 'marking unknown rates priced' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,0,3,1,1,1,0,0,1,1,1,1,0,2,1,1,1,1,1,1,1,1,40,8,0,2,34,1,0,1,1,0\]/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,34,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,8,0,2,1,1,3,1,1,1,0,0,1,1,1,1,0,2,1,1,1,1,1,1,1,1,40,8,0,2,34,1,0,1,1,0]/'
reject_changed_observation ttyRefusal 'swapping the original case' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,1,2,1,1,1,1,0,35,1,1,40,7,0,2,35,0,0,1,1,0\]/[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,0,2,1,1,1,1,0,35,1,1,40,7,0,2,35,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'converting equality into spare budget' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,0,0,1,1,2,1,1,1,1,0,0,2,1,40,7,0,2,35,1,35,0,1,3\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,0,0,1,1,2,1,1,1,1,0,1,2,1,40,7,0,2,35,1,35,0,1,3]/'
reject_changed_observation ttyRefusal 'changing the exact-limit frame' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,0,0,1,1,2,1,1,1,1,0,0,2,1,40,7,0,2,35,1,35,0,1,3\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,0,0,1,1,2,1,1,1,1,0,0,2,1,40,7,0,2,35,1,35,0,1,2]/'
reject_changed_observation ttyRefusal 'posting again on first reopen' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,1,1,1,1,2,1,1,1,1,1,0,2,1,40,7,0,2,35,1,0,1,1,0\]/[5,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,2,1,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,1,1,1,1,2,1,1,1,1,1,0,2,1,40,7,0,2,35,1,0,1,1,0]/'
reject_changed_observation ttyRefusal 'charging twice after quit' 's/\[4,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,1,1,1,1,2,1,1,1,1,0,0,2,1,40,7,0,2,35,1,0,1,1,0\]/[4,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,1,1,1,1,2,1,1,1,1,0,0,2,1,40,7,0,2,35,1,35,1,1,0]/'
reject_changed_observation ttyRefusal 'silently allowing the alternate route' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,0,0,1,1,2,1,1,1,1,0,0,2,1,40,7,0,2,35,1,35,0,1,3\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,0,0,1,1,2,1,1,1,1,0,0,2,1,40,7,0,2,35,1,35,0,0,3]/'
reject_changed_observation ttyRefusal 'counting measured reads as fresh' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,0,0,1,1,2,1,1,1,1,0,0,2,1,40,7,0,2,35,1,35,0,1,3\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,7,0,2,1,0,3,1,1,1,0,0,1,0,0,1,1,2,1,1,1,1,0,0,2,1,40,7,0,2,35,1,35,0,1,3]/'
reject_changed_observation ttyRefusal 'treating overage as exact' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,0,0,1,2,2,1,1,1,1,0,0,3,1,40,0,0,2,42,1,42,0,1,3\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,0,0,1,2,2,1,1,1,1,0,0,2,1,40,0,0,2,42,1,42,0,1,3]/'
reject_changed_observation ttyRefusal 'clipping real overage' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,0,0,1,2,2,1,1,1,1,0,0,3,1,40,0,0,2,42,1,42,0,1,3\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,35,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,0,0,1,2,2,1,1,1,1,0,0,3,1,40,0,0,2,42,1,42,0,1,3]/'
reject_changed_observation ttyRefusal 'refusing to post over budget' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,0,0,1,2,2,1,1,1,1,0,0,3,1,40,0,0,2,42,1,42,0,1,3\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,1,0,1,1,0,0,1,1,0,1,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,0,0,1,2,2,1,1,1,1,0,0,3,1,40,0,0,2,42,1,42,0,1,3]/'
reject_changed_observation ttyRefusal 'losing the original counter' 's/\[5,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,1,1,1,2,2,1,1,1,1,1,0,3,1,40,0,0,2,42,1,0,1,1,0\]/[5,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,2,1,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,1,1,1,2,2,1,1,1,1,1,0,3,1,0,0,0,2,42,1,0,1,1,0]/'
reject_changed_observation ttyRefusal 'dropping the overage journal' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,1,1,1,2,2,1,1,1,1,1,0,3,1,40,0,0,2,42,1,0,1,1,0\]/[6,1,1,2,2,1,3,1,2,3,0,0,1,3,35,42,0,2,3,2,1,1,0,0,1,1,0,0,0,0,1,0,1,1,0,0,40,0,0,2,1,0,3,1,1,1,0,0,1,1,1,1,2,2,1,1,1,1,1,0,3,1,40,0,0,2,42,1,0,1,1,0]/'
reject_changed_observation ttyRefusal 'confusing known zero with absent input' 's/\[1,1,2,1,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,3,1,1,1,1,1,0,35,1,1,0,0,0,0,0,0,0,1,1,0\]/[1,1,2,1,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,3,1,1,1,1,1,0,35,1,0,0,0,0,0,0,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'inventing output tokens' 's/\[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,0,0,1,1,0\]/[2,1,2,2,1,1,3,1,2,3,1,1,0,1,35,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,3,2,1,1,1,1,0,35,1,1,0,0,0,2,0,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'charging a measured zero' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,0,0,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,1,0,0,1,2\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,0,0,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,1,1,0,1,2]/'
reject_changed_observation ttyRefusal 'dropping the zero usage event' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,0,0,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,1,0,0,1,2\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,1,0,1,1,0,0,1,1,0,1,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,0,0,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,1,0,0,1,2]/'
reject_changed_observation ttyRefusal 'estimating a measured zero' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,0,0,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,1,0,0,1,2\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,1,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,0,0,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,1,0,0,1,2]/'
reject_changed_observation ttyRefusal 'exhausting on zero' 's/\[3,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,0,0,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,1,0,0,1,2\]/[3,1,1,2,2,1,3,1,2,3,0,0,1,3,35,0,0,2,1,0,1,1,0,0,1,1,1,1,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,0,0,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,1,0,0,1,2]/'
reject_changed_observation ttyRefusal 'forgetting measured cache status' 's/\[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,1,0,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,1,1,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,1,0,1,1,0\]/[4,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,1,0,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,1,1,1,3,2,1,1,1,1,0,35,1,1,0,0,0,0,0,0,0,1,1,0]/'
reject_changed_observation ttyRefusal 'modifying passive history' 's/\[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,1,1,1,3,2,1,1,1,1,1,35,1,1,0,0,0,0,0,1,0,1,1,0\]/[6,1,1,2,2,1,3,1,2,3,0,0,1,2,35,0,0,2,3,2,1,1,0,0,1,1,1,0,0,0,1,0,1,1,0,0,0,0,0,0,1,0,3,1,1,1,0,0,1,1,1,1,3,2,1,1,1,1,1,35,1,1,0,0,0,0,0,1,0,0,1,0]/'
reject_changed_observation dirtyRefresh 'reloading a clean revision' 's/\[0,2,1,1,1,/[0,2,2,1,1,/'
reject_changed_observation dirtyRefresh 'losing the clean goal debit' 's/\[0,2,1,1,1,1,3,27,/[0,2,1,1,1,1,3,0,/'
reject_changed_observation dirtyRefresh 'rewriting a paid tail' 's/\[0,3,1,2,1,1,3,27,1,0,0,0,0,1245,/[0,3,1,2,1,1,3,27,1,0,0,0,0,1235,/'
reject_changed_observation dirtyRefresh 'dropping the reserved stamp' 's/\[1,0,0,0,0,0,1,0,0,0,1,1,/[1,0,0,0,0,0,1,0,0,0,1,0,/'
reject_changed_observation dirtyRefresh 'finishing the failed slot' 's/\[1,1,0,0,0,0,1,0,0,0,1,1,1,1,0,0,0,1,0,/[1,1,0,0,0,0,1,0,0,0,1,1,1,1,0,0,0,1,1,/'
reject_changed_observation dirtyRefresh 'replacing a passive gate with a cache hit' 's/\[1,2,3,1,1,/[1,2,1,1,1,/'
reject_changed_observation dirtyRefresh 'replaying the interrupted tool' 's/\[1,4,3,2,1,1,3,27,1,0,0,0,0,1235,1,1,0,1,/[1,4,3,2,1,1,3,27,1,0,0,0,0,1235,1,1,0,2,/'
reject_changed_observation dirtyRefresh 'losing the interrupted placeholder' 's/\[2,1,0,0,0,0,1,0,0,0,1,/[2,1,0,0,0,0,1,0,0,0,0,/'
reject_changed_observation dirtyRefresh 'using a dirty cache for input' 's/\[2,2,2,1,1,/[2,2,1,1,1,/'
reject_changed_observation dirtyRefresh 'omitting the recovered charge' 's/\[2,2,2,1,1,1,3,27,1,0,0,0,0,123,1,1,/[2,2,2,1,1,1,3,27,1,0,0,0,0,123,1,0,/'
reject_changed_observation dirtyRefresh 'forgetting merged recovery' 's/\[2,2,2,1,1,1,3,27,1,0,0,0,0,123,1,1,0,1,0,1,/[2,2,2,1,1,1,3,27,1,0,0,0,0,123,1,1,0,1,0,0,/'
reject_changed_observation dirtyRefresh 'dropping goal accounting only' 's/\[2,2,2,1,1,1,3,27,/[2,2,2,1,1,1,3,0,/'
reject_changed_observation dirtyRefresh 'keeping a stale live goal' 's/\[2,2,2,1,1,1,3,27,1,0,0,0,0,123,1,1,0,1,0,1,0,100,80,7,1,1,1,3,27,/[2,2,2,1,1,1,3,27,1,0,0,0,0,123,1,1,0,1,0,1,0,100,80,7,1,1,1,3,0,/'
reject_changed_observation dirtyRefresh 'forgetting cached input' 's/\[2,3,2,2,1,1,3,27,1,0,0,0,0,1235,1,1,0,1,0,1,0,100,80,/[2,3,2,2,1,1,3,27,1,0,0,0,0,1235,1,1,0,1,0,1,0,100,0,/'
reject_changed_observation dirtyRefresh 'advancing without the repaired result' 's/\[2,3,2,2,1,1,3,27,1,0,0,0,0,1235,/[2,3,2,2,1,1,3,27,1,0,0,0,0,15,/'
reject_changed_observation dirtyRefresh 'publishing a speculative live generation' 's/\[2,3,2,2,1,1,3,27,1,0,0,0,0,1235,1,1,0,1,0,1,0,100,80,7,2,/[2,3,2,2,1,1,3,27,1,0,0,0,0,1235,1,1,0,1,0,1,0,100,80,7,1,/'
reject_changed_observation dirtyRefresh 'repeating repair at second resume' 's/\[2,5,2,2,1,1,3,27,1,0,0,0,0,1235,1,1,0,1,0,1,/[2,5,2,2,1,1,3,27,1,0,0,0,0,1235,1,1,0,1,0,2,/'
reject_changed_observation dirtyRefresh 'erasing a receipt before journal append' 's/\[3,1,0,0,1,1,3,27,1,1,/[3,1,0,0,1,1,3,27,1,0,/'
reject_changed_observation dirtyRefresh 'replacing a saved result with a placeholder' 's/\[3,1,0,0,1,1,3,27,1,1,2,/[3,1,0,0,1,1,3,27,1,1,1,/'
reject_changed_observation dirtyRefresh 'dropping a successful tool end' 's/\[3,1,0,0,1,1,3,27,1,1,2,1,1,1,0,0,0,1,1,/[3,1,0,0,1,1,3,27,1,1,2,1,1,1,0,0,0,1,0,/'
reject_changed_observation dirtyRefresh 'failing to repair the original usage' 's/\[3,2,3,1,1,1,3,27,1,0,0,0,0,124,1,1,/[3,2,3,1,1,1,3,27,1,0,0,0,0,124,1,0,/'
reject_changed_observation dirtyRefresh 'duplicating a passive summary' 's/\[3,5,3,1,1,2,3,27,2,0,0,0,0,124,12,1,1,/[3,5,3,1,1,2,3,27,2,0,0,0,0,124,12,1,2,/'
reject_changed_observation dirtyRefresh 'publishing the usage before repair' 's/\[4,1,0,0,1,1,3,27,1,1,2,1,1,1,0,/[4,1,0,0,1,1,3,27,1,1,2,1,1,1,1,/'
reject_changed_observation dirtyRefresh 'clearing a live outstanding receipt' 's/\[4,1,0,0,1,1,3,27,1,1,2,1,1,1,0,0,0,1,1,0,1,100,80,7,0,1,1,3,27,1,1,/[4,1,0,0,1,1,3,27,1,1,2,1,1,1,0,0,0,1,1,0,1,100,80,7,0,1,1,3,27,1,0,/'
reject_changed_observation dirtyRefresh 'accepting unchanged dirty summary state' 's/\[4,2,2,1,1,/[4,2,1,1,1,/'
reject_changed_observation dirtyRefresh 'leaving the old receipt in place' 's/\[4,2,2,1,1,1,3,27,1,0,/[4,2,2,1,1,1,3,27,1,1,/'
reject_changed_observation dirtyRefresh 'leaving the old answer pending' 's/\[4,2,2,1,1,1,3,27,1,0,0,/[4,2,2,1,1,1,3,27,1,0,2,/'
reject_changed_observation dirtyRefresh 'overwriting the summary stamp' 's/\[4,3,2,1,1,2,3,27,2,/[4,3,2,1,1,2,3,27,1,/'
reject_changed_observation dirtyRefresh 'reversing the usage order' 's/\[4,3,2,1,1,2,3,27,2,0,0,0,0,124,12,/[4,3,2,1,1,2,3,27,2,0,0,0,0,124,21,/'
reject_changed_observation dirtyRefresh 'billing summary as a turn' 's/\[4,3,2,1,1,/[4,3,2,1,2,/'
reject_changed_observation dirtyRefresh 'posting the original again after summary' 's/\[4,4,2,1,1,2,3,27,2,0,0,0,0,124,12,/[4,4,2,1,1,2,3,27,2,0,0,0,0,124,121,/'
reject_changed_observation dirtyRefresh 'counting the duplicate as another call' 's/\[4,4,2,1,1,2,/[4,4,2,1,1,3,/'
reject_changed_observation dirtyRefresh 'misreporting summary usage' 's/\[4,4,2,1,1,2,3,27,2,0,0,0,0,124,12,1,1,1,1,1,1,112,82,10,/[4,4,2,1,1,2,3,27,2,0,0,0,0,124,12,1,1,1,1,1,1,112,82,7,/'
reject_changed_observation dirtyRefresh 'doubling only the raw journal' 's/\[4,5,2,1,1,2,3,27,2,0,0,0,0,124,12,1,/[4,5,2,1,1,2,3,27,2,0,0,0,0,124,12,2,/'
reject_changed_observation dirtyRefresh 'disagreeing with live transcript' 's/\[4,5,2,1,1,2,3,27,2,0,0,0,0,124,12,1,1,1,1,1,1,112,82,10,1,1,2,3,27,2,0,124\]/[4,5,2,1,1,2,3,27,2,0,0,0,0,124,12,1,1,1,1,1,1,112,82,10,1,1,2,3,27,2,0,123]/'
reject_changed_observation checkpointRefresh 'unconditionally reloading clean input' 's/\[0,2,1,1,0,/[0,2,2,1,0,/'
reject_changed_observation checkpointRefresh 'inventing an outstanding pending batch' 's/\[0,2,1,1,0,/[0,2,1,1,1,/'
reject_changed_observation checkpointRefresh 'forgetting a passive session' 's/\[1,2,3,1,0,0,0,0,0,123,0,2,123,123,1,1,1,1,0,0,0,0,1,1,1,1,2,/[1,2,3,1,0,0,0,0,0,123,0,2,123,123,1,1,1,1,0,0,0,0,1,1,1,1,1,/'
reject_changed_observation checkpointRefresh 'losing the prior charge' 's/\[2,0,0,0,0,0,0,0,0,12,0,1,12,12,0,0,1,1,0,0,0,0,1,1,1,1,1,1,1,0,0,19\]/[2,0,0,0,0,0,0,0,0,12,0,1,12,12,0,0,1,1,0,0,0,0,1,1,1,1,1,1,1,0,0,0]/'
reject_changed_observation checkpointRefresh 'reporting success on failed publication' 's/\[2,1,0,2,0,/[2,1,0,1,0,/'
reject_changed_observation checkpointRefresh 'dropping checkpoint items' 's/\[2,1,0,2,0,123,/[2,1,0,2,0,0,/'
reject_changed_observation checkpointRefresh 'advancing the checkpoint twice' 's/\[2,1,0,2,0,123,1,/[2,1,0,2,0,123,2,/'
reject_changed_observation checkpointRefresh 'losing predecessor identity' 's/\[2,1,0,2,0,123,1,1,/[2,1,0,2,0,123,1,0,/'
reject_changed_observation checkpointRefresh 'substituting the staged hash' 's/\[2,1,0,2,0,123,1,1,1,/[2,1,0,2,0,123,1,1,0,/'
reject_changed_observation checkpointRefresh 'inventing a new last-good file' 's/\[2,1,0,2,0,123,1,1,1,12,0,1,/[2,1,0,2,0,123,1,1,1,12,0,2,/'
reject_changed_observation checkpointRefresh 'publishing metadata before last-good' 's/\[2,1,0,2,0,123,1,1,1,12,0,1,123,123,0,/[2,1,0,2,0,123,1,1,1,12,0,1,123,123,1,/'
reject_changed_observation checkpointRefresh 'rolling back the live generation prematurely' 's/\[2,1,0,2,0,123,1,1,1,12,0,1,123,123,0,1,/[2,1,0,2,0,123,1,1,1,12,0,1,123,123,0,0,/'
reject_changed_observation checkpointRefresh 'using a pending-only gate' 's/\[2,2,2,2,0,/[2,2,1,2,0,/'
reject_changed_observation checkpointRefresh 'leaving a staged checkpoint after reclaim' 's/\[2,2,2,2,0,0,/[2,2,2,2,0,123,/'
reject_changed_observation checkpointRefresh 'retaining the seed after repair' 's/\[2,2,2,2,0,0,0,0,0,123,/[2,2,2,2,0,0,0,0,0,12,/'
reject_changed_observation checkpointRefresh 'installing an unmatched transcript' 's/\[2,2,2,2,0,0,0,0,0,123,0,2,123,123,1,1,1,/[2,2,2,2,0,0,0,0,0,123,0,2,123,123,1,1,0,/'
reject_changed_observation checkpointRefresh 'logging a tool repair' 's/\[2,2,2,2,0,0,0,0,0,123,0,2,123,123,1,1,1,1,0,0,0,0,1,1,1,1,1,2,1,0,0,/[2,2,2,2,0,0,0,0,0,123,0,2,123,123,1,1,1,1,0,0,0,0,1,1,1,1,1,2,1,0,1,/'
reject_changed_observation checkpointRefresh 'forgetting passive repair' 's/\[3,2,3,2,0,0,0,0,0,123,0,2,123,123,1,/[3,2,3,2,0,0,0,0,0,123,0,2,123,123,0,/'
reject_changed_observation checkpointRefresh 'prematurely consuming a clean edit' 's/\[4,2,1,1,0,0,0,0,0,123,0,2,124,123,/[4,2,1,1,0,0,0,0,0,123,0,2,124,124,/'
reject_changed_observation checkpointRefresh 'omitting the edit note' 's/\[4,3,1,1,0,0,0,0,0,123,0,2,1245,/[4,3,1,1,0,0,0,0,0,123,0,2,124,/'
reject_changed_observation checkpointRefresh 'adopting the edit as accepted history' 's/\[4,3,1,1,0,0,0,0,0,123,/[4,3,1,1,0,0,0,0,0,124,/'
reject_changed_observation checkpointRefresh 'adding a second input for the note' 's/\[4,3,1,1,0,0,0,0,0,123,0,2,1245,1245,2,2,1,1,1,1,1,1,1,1,1,1,1,2,/[4,3,1,1,0,0,0,0,0,123,0,2,1245,1245,2,2,1,1,1,1,1,1,1,1,1,1,1,3,/'
reject_changed_observation checkpointRefresh 'forgetting edit rollback' 's/\[5,2,3,1,0,0,0,0,0,123,0,2,124,124,1,1,1,1,1,1,1,/[5,2,3,1,0,0,0,0,0,123,0,2,124,124,1,1,1,1,1,1,0,/'
reject_changed_observation checkpointRefresh 'losing edited content on resume' 's/\[5,2,3,1,0,0,0,0,0,123,0,2,124,/[5,2,3,1,0,0,0,0,0,123,0,2,123,/'
reject_changed_observation checkpointRefresh 'adding an extra billing event' 's/\[5,5,3,1,0,0,0,0,0,123,0,2,124,124,1,1,1,1,1,1,1,1,1,1,1,1,4,2,1,/[5,5,3,1,0,0,0,0,0,123,0,2,124,124,1,1,1,1,1,1,1,1,1,1,1,1,4,2,2,/'
reject_changed_observation checkpointRefresh 'skipping reload for an edited checkpoint' 's/\[6,2,2,2,0,/[6,2,1,2,0,/'
reject_changed_observation checkpointRefresh 'mistaking an edit for staged content' 's/\[6,2,2,2,0,0,0,0,0,12,0,1,124,124,/[6,2,2,2,0,0,0,0,0,12,0,1,124,123,/'
reject_changed_observation checkpointRefresh 'promoting edited generation' 's/\[6,2,2,2,0,0,0,0,0,12,0,1,124,124,0,/[6,2,2,2,0,0,0,0,0,12,0,1,124,124,1,/'
reject_changed_observation checkpointRefresh 'misaligning live and raw hashes' 's/\[6,2,2,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,/[6,2,2,2,0,0,0,0,0,12,0,1,124,124,0,0,1,0,/'
reject_changed_observation checkpointRefresh 'losing the original rollback target' 's/\[6,2,2,2,0,0,0,0,0,12,/[6,2,2,2,0,0,0,0,0,123,/'
reject_changed_observation checkpointRefresh 'duplicating the edit in prepare' 's/\[6,3,2,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,1,1,1,1,1,1,1,1,1,2,1,1,/[6,3,2,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,1,1,1,1,1,1,1,1,1,2,1,2,/'
reject_changed_observation checkpointRefresh 'appending a spurious note' 's/\[6,3,2,2,0,0,0,0,0,12,0,1,124,/[6,3,2,2,0,0,0,0,0,12,0,1,1245,/'
reject_changed_observation checkpointRefresh 'clearing the edit on passive load' 's/\[6,4,2,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,1,1,1,1,/[6,4,2,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,1,1,1,0,/'
reject_changed_observation checkpointRefresh 'inventing a new receipt' 's/\[6,5,2,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,1,1,1,1,1,1,1,1,3,2,1,1,0,19\]/[6,5,2,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,1,1,1,1,1,1,1,1,3,2,1,1,0,23]/'
reject_changed_observation checkpointRefresh 'forgetting the passive edit' 's/\[7,2,3,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,1,/[7,2,3,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,0,/'
reject_changed_observation checkpointRefresh 'replaying the edit again' 's/\[7,5,3,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,1,1,1,1,1,1,1,1,4,2,1,1,/[7,5,3,2,0,0,0,0,0,12,0,1,124,124,0,0,1,1,1,1,1,1,1,1,1,1,4,2,1,2,/'
reject_changed_observation consoleReturned 'losing the original lock' 's/\[0,0,0,0,2,/[0,0,0,0,1,/'
reject_changed_observation consoleReturned 'discarding the reservation' 's/\[0,1,0,0,2,1,0,0,0,0,0,0,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,1,/[0,1,0,0,2,1,0,0,0,0,0,0,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,0,/'
reject_changed_observation consoleReturned 'substituting a pending batch' 's/\[0,2,0,0,2,2,0,0,0,0,0,0,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,1,/[0,2,0,0,2,2,0,0,0,0,0,0,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,2,/'
reject_changed_observation consoleReturned 'allowing the obstructed directory' 's/\[0,2,0,0,2,2,/[0,2,0,0,2,1,/'
reject_changed_observation consoleReturned 'hiding the start' 's/\[0,2,0,0,2,2,0,0,0,0,0,0,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,1,1,1,1,0,0,1,/[0,2,0,0,2,2,0,0,0,0,0,0,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,1,1,1,1,0,0,0,/'
reject_changed_observation consoleReturned 'accepting the wrong error' 's/\[0,3,0,0,2,2,0,0,1,/[0,3,0,0,2,2,0,0,0,/'
reject_changed_observation consoleReturned 'crossing a generation before cleanup' 's/\[0,3,0,0,2,2,0,0,1,0,0,1,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,1,1,/[0,3,0,0,2,2,0,0,1,0,0,1,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,1,0,/'
reject_changed_observation consoleReturned 'unlocking before error handling' 's/\[0,3,0,0,2,/[0,3,0,0,1,/'
reject_changed_observation consoleReturned 'losing the slash failure' 's/\[0,4,0,0,1,1,1,/[0,4,0,0,1,1,0,/'
reject_changed_observation consoleReturned 'pausing before recovery' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,2,/'
reject_changed_observation consoleReturned 'zeroing only goal units' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,0,/'
reject_changed_observation consoleReturned 'estimating measured input' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,1,/'
reject_changed_observation consoleReturned 'counting a placeholder as a tool' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,1,/'
reject_changed_observation consoleReturned 'omitting the original stamp' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,0,/'
reject_changed_observation consoleReturned 'leaving a billing receipt' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,1,/'
reject_changed_observation consoleReturned 'advancing without a result' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1,/'
reject_changed_observation consoleReturned 'reporting an extra tool end' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,1,0,1,1,1,0,0,1,0,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,1,0,1,1,1,0,0,1,1,/'
reject_changed_observation consoleReturned 'forgetting result usage' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,1,0,1,1,1,0,0,1,0,0,1,1,1,1,1,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,1,0,1,1,1,0,0,1,0,0,1,1,1,1,0,/'
reject_changed_observation consoleReturned 'failing to link the paid event' 's/\[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,1,0,1,1,1,0,0,1,0,0,1,1,1,1,1,1,/[0,4,0,0,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,1,0,1,1,1,0,0,1,0,0,1,1,1,1,1,0,/'
reject_changed_observation consoleReturned 'losing recovery on resume' 's/\[0,6,0,0,1,1,0,2,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,1,1,2,1,1,0,0,1,0,0,1,1,/[0,6,0,0,1,1,0,2,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,1,1,2,1,1,0,0,1,0,0,1,0,/'
reject_changed_observation consoleReturned 'misreading actual cancellation' 's/\[1,3,1,0,2,2,0,0,1,1,/[1,3,1,0,2,2,0,0,1,0,/'
reject_changed_observation consoleReturned 'converting cancellation to error' 's/\[1,3,1,0,2,2,0,0,1,1,0,2,/[1,3,1,0,2,2,0,0,1,1,0,1,/'
reject_changed_observation consoleReturned 'dropping the interruption generation' 's/\[1,4,1,0,1,1,1,0,0,0,0,0,2,/[1,4,1,0,1,1,1,0,0,0,0,0,1,/'
reject_changed_observation consoleReturned 'saving before settlement' 's/\[1,4,1,0,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1345,1,0,1,1,1,0,0,1,0,1,1,1,1,2,1,1,1,12357968,/[1,4,1,0,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1345,1,0,1,1,1,0,0,1,0,1,1,1,1,2,1,1,1,12356798,/'
reject_changed_observation consoleReturned 'dropping the note' 's/\[1,4,1,0,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1345,/[1,4,1,0,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,/'
reject_changed_observation consoleReturned 'duplicating the interrupt' 's/\[1,4,1,0,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1345,1,0,1,1,1,0,0,1,0,1,/[1,4,1,0,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1345,1,0,1,1,1,0,0,1,0,2,/'
reject_changed_observation consoleReturned 'overwriting interrupted classification' 's/\[1,4,1,0,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1345,1,0,1,1,1,0,0,1,0,1,1,1,1,2,/[1,4,1,0,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1345,1,0,1,1,1,0,0,1,0,1,1,1,1,1,/'
reject_changed_observation consoleReturned 'duplicating a charge on reopen' 's/\[1,7,1,0,1,1,0,3,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1345,1,1,3,1,1,0,0,1,0,1,1,/[1,7,1,0,1,1,0,3,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1345,1,1,3,1,1,0,0,1,0,1,2,/'
reject_changed_observation consoleReturned 'replacing completed text with partial' 's/\[2,3,0,1,2,2,0,0,1,0,0,/[2,3,0,1,2,2,0,0,1,0,1,/'
reject_changed_observation consoleReturned 'discarding the completed message' 's/\[2,4,0,1,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,1234,/[2,4,0,1,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,134,/'
reject_changed_observation consoleReturned 'losing measured reads' 's/\[2,4,0,1,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,/[2,4,0,1,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,0,/'
reject_changed_observation consoleReturned 'dropping included writes' 's/\[2,4,0,1,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,5,/[2,4,0,1,1,1,1,0,0,0,0,0,1,2,3,27,27,0,0,1,1,0,0,100,80,0,/'
reject_changed_observation consoleReturned 'advancing a passive generation' 's/\[2,7,0,1,1,1,0,3,0,0,0,0,1,/[2,7,0,1,1,1,0,3,0,0,0,0,2,/'
reject_changed_observation consoleReturned 'dispatching twice' 's/\[3,3,1,1,2,2,0,0,1,1,0,2,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,1,1,1,1,1,0,1,/[3,3,1,1,2,2,0,0,1,1,0,2,0,1,1,27,0,0,27,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,1,1,1,1,1,0,2,/'
reject_changed_observation consoleReturned 'submitting the message twice' 's/\[3,4,1,1,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,0,1,1,1,1,/[3,4,1,1,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,0,1,1,1,2,/'
reject_changed_observation consoleReturned 'counting a partial message' 's/\[3,4,1,1,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,0,1,1,1,1,0,/[3,4,1,1,1,1,1,0,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,0,1,1,1,1,1,/'
reject_changed_observation consoleReturned 'reporting a mismatched history' 's/\[3,5,1,1,1,1,0,1,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,/[3,5,1,1,1,1,0,1,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,0,/'
reject_changed_observation consoleReturned 'losing measured usage linkage' 's/\[3,7,1,1,1,1,0,3,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,1,3,1,1,1,0,1,0,1,1,1,1,2,1,1,1,/[3,7,1,1,1,1,0,3,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,1,3,1,1,1,0,1,0,1,1,1,1,2,1,1,0,/'
reject_changed_observation consoleReturned 'dropping the second resume' 's/\[3,7,1,1,1,1,0,3,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,1,3,/[3,7,1,1,1,1,0,3,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,1,2,/'
reject_changed_observation consoleReturned 'clearing settlement after quit' 's/\[3,7,1,1,1,1,0,3,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,1,3,1,1,1,0,1,0,1,1,1,1,2,1,1,1,12345796811,1\]/[3,7,1,1,1,1,0,3,0,0,0,0,2,3,3,27,27,0,0,1,1,0,0,100,80,5,7,1,0,0,0,0,12345,1,1,3,1,1,1,0,1,0,1,1,1,1,2,1,1,1,12345796811,0]/'
reject_changed_observation missingTranscript 'changing the clean source' 's/\[0,0,0,0,1,0,2,3,3,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,1,1,0,1\]/[0,0,0,0,1,0,2,3,3,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,1,1,0,0]/'
reject_changed_observation missingTranscript 'charging early' 's/\[0,1,0,0,1,0,2,3,3,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,/[0,1,0,0,1,0,2,3,3,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,2,/'
reject_changed_observation missingTranscript 'dropping a clean result' 's/\[0,2,1,1,0,0,3,345,/[0,2,1,1,0,0,3,34,/'
reject_changed_observation missingTranscript 'corrupting the wrong copy' 's/\[1,1,0,0,1,0,1,0,3,0,1,/[1,1,0,0,1,0,1,0,3,0,0,/'
reject_changed_observation missingTranscript 'treating malformed as missing' 's/\[1,1,0,0,1,0,1,/[1,1,0,0,1,0,0,/'
reject_changed_observation missingTranscript 'recording damage as a user edit' 's/\[1,2,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,1,0,/[1,2,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,1,1,/'
reject_changed_observation missingTranscript 'forgetting the pre-damage submission' 's/\[2,0,0,0,1,0,2,3,/[2,0,0,0,1,0,2,0,/'
reject_changed_observation missingTranscript 'retaining the removed transcript' 's/\[2,1,0,0,1,0,0,/[2,1,0,0,1,0,2,/'
reject_changed_observation missingTranscript 'accepting an absent digest' 's/\[2,1,0,0,1,0,0,0,3,0,1,0,/[2,1,0,0,1,0,0,0,3,0,1,1,/'
reject_changed_observation missingTranscript 'losing the backup before resume' 's/\[2,1,0,0,1,0,0,0,3,/[2,1,0,0,1,0,0,0,0,/'
reject_changed_observation missingTranscript 'dropping a reserved reply' 's/\[2,1,0,0,1,/[2,1,0,0,0,/'
reject_changed_observation missingTranscript 'inserting a nonexistent checkpoint' 's/\[2,1,0,0,1,0,/[2,1,0,0,1,1,/'
reject_changed_observation missingTranscript 'refusing a checked copy' 's/\[2,2,1,1,0,/[2,2,3,1,0,/'
reject_changed_observation missingTranscript 'advancing twice during repair' 's/\[2,2,1,1,0,/[2,2,1,2,0,/'
reject_changed_observation missingTranscript 'replacing a saved result with a placeholder' 's/\[2,2,1,1,0,0,3,345,/[2,2,1,1,0,0,3,346,/'
reject_changed_observation missingTranscript 'omitting the repaired backup' 's/\[2,2,1,1,0,0,3,345,345,/[2,2,1,1,0,0,3,345,3,/'
reject_changed_observation missingTranscript 'charging only the lifetime meter' 's/\[2,2,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,/[2,2,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,0,/'
reject_changed_observation missingTranscript 'replaying a local tool' 's/\[2,3,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,1,0,3,1,/[2,3,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,1,0,3,2,/'
reject_changed_observation missingTranscript 'logging a second tool end' 's/\[2,3,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,1,0,3,1,1,/[2,3,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,1,0,3,1,2,/'
reject_changed_observation missingTranscript 'duplicating recovery' 's/\[2,3,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,1,/[2,3,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,2,/'
reject_changed_observation missingTranscript 'losing a pending receipt' 's/\[5,0,0,0,1,0,2,3,3,0,1,1,0,0,1,1,100,80,7,1,1,27,2,2,/[5,0,0,0,1,0,2,3,3,0,1,1,0,0,1,1,100,80,7,1,1,27,2,0,/'
reject_changed_observation missingTranscript 'posting before repair' 's/\[5,1,0,0,1,0,0,0,3,0,1,0,0,0,1,1,100,80,7,1,1,27,2,2,0,/[5,1,0,0,1,0,0,0,3,0,1,0,0,0,1,1,100,80,7,1,1,27,2,2,2,/'
reject_changed_observation missingTranscript 'retaining the receipt after repair' 's/\[5,2,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,/[5,2,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,2,/'
reject_changed_observation missingTranscript 'losing the merged result behind the same debit' 's/\[5,2,1,1,0,0,3,345,/[5,2,1,1,0,0,3,3,/'
reject_changed_observation missingTranscript 'serving a stale live view' 's/\[5,2,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,1,0,2,1,1,345,/[5,2,1,1,0,0,3,345,345,0,0,1,0,0,1,1,100,80,7,1,2,27,2,0,2,1,0,2,1,1,3,/'
reject_changed_observation missingTranscript 'leaving a pending turn' 's/\[5,2,1,1,0,/[5,2,1,1,1,/'
reject_changed_observation missingTranscript 'overwriting earlier history' 's/\[8,1,0,0,1,0,0,0,123,/[8,1,0,0,1,0,0,0,3,/'
reject_changed_observation missingTranscript 'substituting the old stamp' 's/\[8,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,2,27,2,/[8,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,2,27,1,/'
reject_changed_observation missingTranscript 'reversing the paid order' 's/\[8,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,2,27,2,0,12,/[8,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,2,27,2,0,21,/'
reject_changed_observation missingTranscript 'discarding earlier input' 's/\[8,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,/[8,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,100,/'
reject_changed_observation missingTranscript 'discarding prior cache reads' 's/\[8,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,/[8,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,80,/'
reject_changed_observation missingTranscript 'advancing before the missing cut' 's/\[11,0,0,0,1,/[11,0,0,1,1,/'
reject_changed_observation missingTranscript 'forgetting the prior debit' 's/\[11,1,0,0,1,0,0,0,123,0,1,0,0,0,2,2,112,82,10,1,1,27,2,2,1,/[11,1,0,0,1,0,0,0,123,0,1,0,0,0,2,2,112,82,10,1,1,27,2,2,0,/'
reject_changed_observation missingTranscript 'inventing an edit rollback' 's/\[11,2,1,1,0,0,3,12345,12345,0,0,1,0,/[11,2,1,1,0,0,3,12345,12345,0,0,1,1,/'
reject_changed_observation missingTranscript 'charging the result twice' 's/\[11,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,2,27,2,0,12,/[11,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,2,27,2,0,122,/'
reject_changed_observation missingTranscript 'publishing a stale hash' 's/\[11,2,1,1,0,0,3,12345,12345,0,0,1,/[11,2,1,1,0,0,3,12345,12345,0,0,0,/'
reject_changed_observation missingTranscript 'dropping a prior call' 's/\[11,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,/[11,2,1,1,0,0,3,12345,12345,0,0,1,0,0,2,1,/'
reject_changed_observation missingTranscript 'erasing the prior transcript' 's/\[11,3,1,1,0,0,3,12345,/[11,3,1,1,0,0,3,345,/'
reject_changed_observation missingTranscript 'reviving the goal' 's/\[11,3,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,2,/[11,3,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,1,/'
reject_changed_observation missingTranscript 'discarding the second reopen' 's/\[11,3,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,2,27,2,0,12,1,0,3,/[11,3,1,1,0,0,3,12345,12345,0,0,1,0,0,2,2,112,82,10,1,2,27,2,0,12,1,0,2,/'
reject_changed_observation delayedGoal 'changing the verb' 's/\[0,1,0,1,1,/[0,2,0,1,1,/'
reject_changed_observation delayedGoal 'hiding the active display' 's/\[0,1,0,1,1,/[0,1,0,0,1,/'
reject_changed_observation delayedGoal 'moving cancellation before settlement' 's/\[0,1,0,1,1,/[0,1,0,1,2,/'
reject_changed_observation delayedGoal 'charging cache reads twice' 's/\[0,1,0,1,1,27,/[0,1,0,1,1,107,/'
reject_changed_observation delayedGoal 'missing cancellation' 's/\[0,1,0,1,1,27,1,1,/[0,1,0,1,1,27,1,0,/'
reject_changed_observation delayedGoal 'sending a provider followup' 's/\[0,1,0,1,1,27,1,1,1,/[0,1,0,1,1,27,1,1,0,/'
reject_changed_observation delayedGoal 'substituting the queued command' 's/\[0,1,0,1,1,27,1,1,1,1,/[0,1,0,1,1,27,1,1,1,2,/'
reject_changed_observation delayedGoal 'dropping a same-run clear' 's/\[0,1,0,1,1,27,1,1,1,1,2,2,0,1,1,2,21121,0,0,/[0,1,0,1,1,27,1,1,1,1,2,2,0,1,1,2,21121,0,2,/'
reject_changed_observation delayedGoal 'refusing all edits' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,/[1,1,1,1,1,27,1,1,1,1,2,2,/'
reject_changed_observation delayedGoal 'missing metadata turnover' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,/[1,1,1,1,1,27,1,1,1,1,2,4,0,/'
reject_changed_observation delayedGoal 'equating generation and revision' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,/[1,1,1,1,1,27,1,1,1,1,2,4,1,0,/'
reject_changed_observation delayedGoal 'skipping refresh' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,1,/'
reject_changed_observation delayedGoal 'showing the stale target' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,2,/'
reject_changed_observation delayedGoal 'unlocking too early' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21111,/'
reject_changed_observation delayedGoal 'clearing the peer in memory' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,0,/'
reject_changed_observation delayedGoal 'clearing before fresh consent' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,0,/'
reject_changed_observation delayedGoal 'rewriting rejected metadata' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,1,/'
reject_changed_observation delayedGoal 'modifying in place' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,0,/'
reject_changed_observation delayedGoal 'painting the old target' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,2,/'
reject_changed_observation delayedGoal 'hiding the stale rejection' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,0,/'
reject_changed_observation delayedGoal 'silently retrying without consent' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,0,/'
reject_changed_observation delayedGoal 'losing the explicit clear' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,4,/'
reject_changed_observation delayedGoal 'skipping the fresh save' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,0,/'
reject_changed_observation delayedGoal 'conflating pause and clear' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,1,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,2,/'
reject_changed_observation delayedGoal 'extra lifetime debit' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,1,1,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,1,2,/'
reject_changed_observation delayedGoal 'duplicating paid history' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,1,1,1,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,1,1,2,/'
reject_changed_observation delayedGoal 'omitting a peer resume' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,1,1,1,2,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,1,1,1,1,/'
reject_changed_observation delayedGoal 'forgetting history despite equal counts' 's/\[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,1,1,1,2,1,/[1,1,1,1,1,27,1,1,1,1,2,4,1,1,2,4,21121,4,4,0,1,4,3,1,0,1,1,1,1,2,0,/'
reject_changed_observation delayedGoal 'assuming missing output was zero' 's/\[2,2,0,1,3,0,0,/[2,2,0,1,3,0,1,/'
reject_changed_observation delayedGoal 'unparking before the driver read' 's/\[2,2,0,1,3,0,0,1,1,2,3,/[2,2,0,1,3,0,0,1,1,2,2,/'
reject_changed_observation delayedGoal 'dropping the original pause' 's/\[2,2,0,1,3,0,0,1,1,2,3,3,0,1,1,3,21121,2,2,/[2,2,0,1,3,0,0,1,1,2,3,3,0,1,1,3,21121,2,3,/'
reject_changed_observation delayedGoal 'losing the usage stop on edit' 's/\[3,2,1,1,3,0,0,1,1,2,3,5,/[3,2,1,1,3,0,0,1,1,2,3,4,/'
reject_changed_observation delayedGoal 'pausing before fresh consent' 's/\[3,2,1,1,3,0,0,1,1,2,3,5,1,1,2,5,21121,5,5,/[3,2,1,1,3,0,0,1,1,2,3,5,1,1,2,5,21121,5,4,/'
reject_changed_observation delayedGoal 'claiming pause on rejection' 's/\[3,2,1,1,3,0,0,1,1,2,3,5,1,1,2,5,21121,5,5,0,1,5,3,/[3,2,1,1,3,0,0,1,1,2,3,5,1,1,2,5,21121,5,5,0,1,5,2,/'
reject_changed_observation delayedGoal 'forgetting the final pause' 's/\[3,2,1,1,3,0,0,1,1,2,3,5,1,1,2,5,21121,5,5,0,1,5,3,1,4,/[3,2,1,1,3,0,0,1,1,2,3,5,1,1,2,5,21121,5,5,0,1,5,3,1,5,/'
reject_changed_observation delayedGoal 'losing a worker exit' 's/\[3,2,1,1,3,0,0,1,1,2,3,5,1,1,2,5,21121,5,5,0,1,5,3,1,4,1,2,1,1,2,1,2\]/[3,2,1,1,3,0,0,1,1,2,3,5,1,1,2,5,21121,5,5,0,1,5,3,1,4,1,2,1,1,2,1,1]/'
reject_changed_observation tierCrossing 'charging all writes at the short rate' 's/\[511,1,1,384,25,1,1824000000\]/[511,1,1,384,25,1,1784000000]/'
reject_changed_observation tierCrossing 'switching tiers at equality' 's/\[512,1,1,384,25,1,1834000000\]/[512,1,1,384,25,1,3628000000]/'
reject_changed_observation tierCrossing 'ignoring the long tariff' 's/\[513,1,1,384,25,1,3648000000\]/[513,1,1,384,25,1,1844000000]/'
reject_changed_observation tierCrossing 'forgetting measured reads' 's/\[513,1,1,384,/[513,1,1,0,/'
reject_changed_observation tierCrossing 'omitting extended writes from total writes' 's/\[513,1,1,384,25,/[513,1,1,384,20,/'
reject_changed_observation tierCrossing 'inventing a read observation' 's/\[511,1,0,0,/[511,1,1,0,/'
reject_changed_observation tierCrossing 'waiving the unmeasured bill' 's/\[511,1,0,0,0,1,5190000000\]/[511,1,0,0,0,1,0]/'
reject_changed_observation tierCrossing 'erasing measured zero' 's/\[511,1,1,0,/[511,1,0,0,/'
reject_changed_observation tierCrossing 'accepting the invalid duration split' 's/\[513,0,0,0,/[513,1,0,0,/'
reject_changed_observation tierCrossing 'billing a malformed sample' 's/\[513,0,0,0,0,0,/[513,0,0,0,0,1,/'
reject_changed_observation tierCrossing 'changing input costs with output rates' 's/\[60,100,3348000000,/[60,100,5348000000,/'
reject_changed_observation tierCrossing 'using the long input tier on reset' 's/\[60,100,3348000000,5120000000,/[60,100,3348000000,10240000000,/'
reject_changed_observation tierCrossing 'ignoring the first output premium' 's/\[60,100,3348000000,5120000000,9348000000,/[60,100,3348000000,5120000000,7348000000,/'
reject_changed_observation tierCrossing 'missing the later output premium' 's/\[60,100,3348000000,5120000000,9348000000,7026000000,/[60,100,3348000000,5120000000,9348000000,5026000000,/'
reject_changed_observation tierCrossing 'applying the premium below threshold' 's/\[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,/[60,100,3348000000,5120000000,9348000000,7026000000,11120000000,/'
reject_changed_observation tierCrossing 'keeping reset cold forever' 's/\[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,/[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,9120000000,/'
reject_changed_observation tierCrossing 'dropping the last tail' 's/\[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,84252000000,/[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,25722000000,/'
reject_changed_observation tierCrossing 'replacing paid reset with free reset' 's/\[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,84252000000,63456000000,/[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,84252000000,0,/'
reject_changed_observation tierCrossing 'zeroing downside before crossing' 's/\[40,100,3348000000,5120000000,7348000000,5026000000,9120000000,4512000000,62252000000,63456000000,3030000000,/[40,100,3348000000,5120000000,7348000000,5026000000,9120000000,4512000000,62252000000,63456000000,0,/'
reject_changed_observation tierCrossing 'preserving stale downside' 's/\[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,84252000000,63456000000,0,/[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,84252000000,63456000000,3030000000,/'
reject_changed_observation tierCrossing 'authorizing reset before crossing' 's/\[40,100,3348000000,5120000000,7348000000,5026000000,9120000000,4512000000,62252000000,63456000000,3030000000,0,/[40,100,3348000000,5120000000,7348000000,5026000000,9120000000,4512000000,62252000000,63456000000,3030000000,1,/'
reject_changed_observation tierCrossing 'refusing reset after crossing' 's/\[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,84252000000,63456000000,0,1,/[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,84252000000,63456000000,0,0,/'
reject_changed_observation tierCrossing 'overriding the paired-risk win' 's/\[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,84252000000,63456000000,0,1,1\]/[60,100,3348000000,5120000000,9348000000,7026000000,9120000000,4512000000,84252000000,63456000000,0,1,0]/'
reject_changed_observation switchPrices 'repricing the first charge' 's/\[1000000000,1001000000000,/[1000000000000,1001000000000,/'
reject_changed_observation switchPrices 'waiving the second charge' 's/\[1000000000,1001000000000,/[1000000000,1000000000,/'
reject_changed_observation switchPrices 'allowing work past the cap' 's/\[1000000000,1001000000000,0\]/[1000000000,1001000000000,1]/'
reject_changed_observation switchPrices 'losing an output at zero price' 's/\[1000,1,/[1000,0,/'
reject_changed_observation switchPrices 'inventing measured reads before migration' 's/\[1000,1,0,/[1000,1,1,/'
reject_changed_observation switchPrices 'inventing measured reads after migration' 's/\[1000,1,0,0,0\],\[1000,1,0,/[1000,1,0,0,0],[1000,1,1,/'
reject_changed_observation switchPrices 'creating a write at migration' 's/\[1000,1,0,0,0\],\[1000,1,0,0,0\]/[1000,1,0,0,0],[1000,1,0,0,1]/'
reject_changed_observation writeDefaults 'using the short price on one long write' 's/\[0,0,1,1,1,1840000000\]/[0,0,1,1,1,1640000000]/'
reject_changed_observation writeDefaults 'charging all writes at the long price' 's/\[0,0,1,1,1,1840000000\]/[0,0,1,1,1,2240000000]/'
reject_changed_observation writeDefaults 'counting long writes twice' 's/\[0,0,3,1,1,2240000000\]/[0,0,3,1,1,2840000000]/'
reject_changed_observation writeDefaults 'overriding the price of short writes too' 's/\[0,1,0,1,1,1640000000\]/[0,1,0,1,1,1091000000]/'
reject_changed_observation writeDefaults 'ignoring a cheaper explicit price' 's/\[0,1,1,1,1,1457000000\]/[0,1,1,1,1,1840000000]/'
reject_changed_observation writeDefaults 'accepting four long writes out of three' 's/\[0,1,4,0,0,0\]/[0,1,4,1,0,0]/'
reject_changed_observation writeDefaults 'using the short price in the rewind catalog' 's/\[1,0,1,1,1,156000000\]/[1,0,1,1,1,144000000]/'
reject_changed_observation writeDefaults 'treating all writes as short in the rewind catalog' 's/\[1,0,3,1,1,180000000\]/[1,0,3,1,1,144000000]/'
reject_changed_observation writeDefaults 'ignoring the explicit price on the array tier' 's/\[1,1,1,1,1,149000000\]/[1,1,1,1,1,156000000]/'
reject_changed_observation writeDefaults 'billing a malformed array-tier sample' 's/\[1,1,4,0,0,0\]/[1,1,4,0,1,0]/'
reject_changed_observation prebusyGoal 'dropping an ordinary continuation' 's/\[0,0,0,1,1,9,0,0\]/[0,0,0,0,1,9,0,0]/'
reject_changed_observation prebusyGoal 'cancelling the resumed run' 's/\[0,1,0,1,1,9,1,0\]/[0,1,1,1,1,9,1,0]/'
reject_changed_observation prebusyGoal 'vetoing a new run via a retired packet' 's/\[0,2,0,1,1,9,1,0\]/[0,2,0,0,1,9,1,0]/'
reject_changed_observation prebusyGoal 'suppressing the busy cancellation flag' 's/\[0,3,1,0,0,9,1,1\]/[0,3,0,0,0,9,1,1]/'
reject_changed_observation prebusyGoal 'losing a pre-busy debit' 's/\[0,4,0,0,0,9,1,1\]/[0,4,0,0,0,0,1,1]/'
reject_changed_observation prebusyGoal 'resetting the early veto on begin' 's/\[0,4,0,0,0,9,1,1\]/[0,4,0,1,0,9,1,1]/'
reject_changed_observation prebusyGoal 'saving the declined reminder' 's/\[0,5,0,0,0,9,1,1\]/[0,5,0,0,1,9,1,1]/'
reject_changed_observation prebusyGoal 'creating a packet without a stop' 's/\[1,0,0,1,1,9,0,0\]/[1,0,0,1,1,9,1,0]/'
reject_changed_observation prebusyGoal 'reusing a pause token after resume' 's/\[1,1,0,1,1,9,1,0\]/[1,1,0,1,1,9,1,1]/'
reject_changed_observation prebusyGoal 'forgetting a retired packet before delivery' 's/\[1,2,0,1,1,9,1,0\]/[1,2,0,1,1,9,0,0]/'
reject_changed_observation prebusyGoal 'refusing the original parked pause' 's/\[1,3,1,0,0,9,1,1\]/[1,3,1,0,0,9,1,0]/'
reject_changed_observation prebusyGoal 'setting global cancellation before begin' 's/\[1,4,0,0,0,9,1,1\]/[1,4,1,0,0,9,1,1]/'
reject_changed_observation prebusyGoal 'continuing before the busy update' 's/\[1,5,0,0,0,9,1,1\]/[1,5,0,1,0,9,1,1]/'
reject_changed_observation successiveStops 'dropping the completion preview' 's/\[0,4,6,1,1,6,99,1,1,6,1,6,0,0,6,0,1,0,1,1,221111\]/[0,4,0,1,1,6,99,1,1,6,1,6,0,0,6,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'losing interruption on a paid answer' 's/\[0,4,6,1,1,6,99,1,1,6,1,6,0,0,6,0,1,0,1,1,221111\]/[0,4,6,1,1,6,99,1,0,6,1,6,0,0,6,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'writing after a refused pause' 's/\[0,4,6,1,1,6,99,1,1,6,1,6,0,0,6,0,1,0,1,1,221111\]/[0,4,6,1,1,6,99,1,1,6,1,6,1,0,6,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'consuming permission twice' 's/\[0,4,6,1,1,6,99,1,1,6,1,6,0,0,6,0,1,0,1,1,221111\]/[0,4,6,1,1,6,99,1,1,6,1,6,0,1,6,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'letting completion beat exact exhaustion' 's/\[1,4,7,1,1,7,100,1,1,7,1,7,0,0,7,0,1,0,1,1,221111\]/[1,4,7,1,1,6,100,1,1,7,1,7,0,0,7,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'discounting output at equality' 's/\[1,4,7,1,1,7,100,1,1,7,1,7,0,0,7,0,1,0,1,1,221111\]/[1,4,7,1,1,7,99,1,1,7,1,7,0,0,7,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'dropping the new clear' 's/\[1,4,7,1,1,7,100,1,1,7,1,7,0,0,7,0,1,0,1,1,221111\]/[1,4,7,1,1,7,100,1,1,7,1,7,0,0,7,0,0,0,1,1,221111]/'
reject_changed_observation successiveStops 'inventing missing output' 's/\[2,4,3,1,1,3,0,0,1,3,1,2,1,0,2,0,1,0,1,1,221111\]/[2,4,3,1,1,3,0,1,1,3,1,2,1,0,2,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'ignoring the usage limit' 's/\[2,4,3,1,1,3,0,0,1,3,1,2,1,0,2,0,1,0,1,1,221111\]/[2,4,3,1,1,6,0,0,1,3,1,2,1,0,2,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'omitting a successful pause write' 's/\[2,4,3,1,1,3,0,0,1,3,1,2,1,0,2,0,1,0,1,1,221111\]/[2,4,3,1,1,3,0,0,1,3,1,2,0,0,2,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'applying a tool after interruption' 's/\[3,1,0,1,1,1,99,1,1,2,1,2,1,0,2,0,1,0,1,1,221111\]/[3,1,0,1,1,6,99,1,1,2,1,2,1,0,2,0,1,0,1,1,221111]/'
reject_changed_observation successiveStops 'forgetting the late debit' 's/\[3,1,0,1,1,1,99,1,1,2,1,2,1,0,2,0,1,0,1,1,221111\]/[3,1,0,1,1,1,99,1,1,2,1,2,1,0,2,0,1,0,0,1,221111]/'
reject_changed_observation successiveStops 'charging for the stop' 's/\[3,1,0,1,1,1,99,1,1,2,1,2,1,0,2,0,1,0,1,1,221111\]/[3,1,0,1,1,1,99,1,1,2,1,2,1,0,2,0,1,0,1,2,221111]/'
reject_changed_observation successiveStops 'admitting a busy claimant' 's/\[4,4,6,1,1,6,99,1,1,6,0,6,0,1,0,1,0,0,1,1,221111\]/[4,4,6,1,1,6,99,1,1,6,1,6,0,1,0,1,0,0,1,1,221111]/'
reject_changed_observation successiveStops 'burning permission on a lock miss' 's/\[4,4,6,1,1,6,99,1,1,6,0,6,0,1,0,1,0,0,1,1,221111\]/[4,4,6,1,1,6,99,1,1,6,0,6,0,0,0,1,0,0,1,1,221111]/'
reject_changed_observation successiveStops 'omitting the clear write' 's/\[4,4,6,1,1,6,99,1,1,6,0,6,0,1,0,1,0,0,1,1,221111\]/[4,4,6,1,1,6,99,1,1,6,0,6,0,1,0,0,0,0,1,1,221111]/'
reject_changed_observation successiveStops 'keeping a cleared goal' 's/\[4,4,6,1,1,6,99,1,1,6,0,6,0,1,0,1,0,0,1,1,221111\]/[4,4,6,1,1,6,99,1,1,6,0,6,0,1,6,1,0,0,1,1,221111]/'
reject_changed_observation successiveStops 'claiming the lock across idle' 's/\[4,4,6,1,1,6,99,1,1,6,0,6,0,1,0,1,0,0,1,1,221111\]/[4,4,6,1,1,6,99,1,1,6,0,6,0,1,0,1,0,0,1,1,222222]/'
reject_changed_observation idleGoalEdit 'charging for a paused edit' 's/\[0,0,1,2,54,100,2,3,0,0,0,1,2,2,54,100,2,3\]/[0,0,1,2,54,100,2,3,1,0,0,1,2,2,54,100,2,3]/'
reject_changed_observation idleGoalEdit 'losing the paused edit' 's/\[0,0,1,2,54,100,2,3,0,0,0,1,2,2,54,100,2,3\]/[0,0,1,2,54,100,2,3,0,0,0,1,1,2,54,100,2,3]/'
reject_changed_observation idleGoalEdit 'resetting prior usage' 's/\[0,0,1,2,54,100,2,3,0,0,0,1,2,2,54,100,2,3\]/[0,0,1,2,54,100,2,3,0,0,0,1,2,2,0,100,2,3]/'
reject_changed_observation idleGoalEdit 'blocking a reviewed paid edit' 's/\[0,1,1,3,54,100,2,3,1,46,6,0,2,3,81,100,3,6\]/[0,1,1,3,54,100,2,3,0,46,6,0,2,3,81,100,3,6]/'
reject_changed_observation idleGoalEdit 'forgetting the remaining budget' 's/\[0,1,1,3,54,100,2,3,1,46,6,0,2,3,81,100,3,6\]/[0,1,1,3,54,100,2,3,1,100,6,0,2,3,81,100,3,6]/'
reject_changed_observation idleGoalEdit 'losing a native journal entry' 's/\[0,1,1,3,54,100,2,3,1,46,6,0,2,3,81,100,3,6\]/[0,1,1,3,54,100,2,3,1,46,5,0,2,3,81,100,3,6]/'
reject_changed_observation idleGoalEdit 'retaining the old paid amount' 's/\[0,1,1,3,54,100,2,3,1,46,6,0,2,3,81,100,3,6\]/[0,1,1,3,54,100,2,3,1,46,6,0,2,3,81,100,3,3]/'
reject_changed_observation idleGoalEdit 'starting an unseen paid edit' 's/\[0,2,1,3,54,100,2,3,0,0,0,1,1,3,54,100,2,3\]/[0,2,1,3,54,100,2,3,1,0,0,1,1,3,54,100,2,3]/'
reject_changed_observation idleGoalEdit 'mutating the unseen objective' 's/\[0,2,1,3,54,100,2,3,0,0,0,1,1,3,54,100,2,3\]/[0,2,1,3,54,100,2,3,0,0,0,1,2,3,54,100,2,3]/'
reject_changed_observation idleGoalEdit 'posting after failed reclaim' 's/\[0,3,1,3,54,100,2,3,0,0,0,1,1,3,54,100,2,3\]/[0,3,1,3,54,100,2,3,0,0,0,1,1,3,54,100,3,3]/'
reject_changed_observation idleGoalEdit 'turning a restored edit into a paid one' 's/\[0,3,1,3,54,100,2,3,0,0,0,1,1,3,54,100,2,3\]/[0,3,1,3,54,100,2,3,0,0,0,0,1,3,54,100,2,3]/'
reject_changed_observation idleGoalEdit 'losing the graph peer charge' 's/\[1,0,1,2,54,100,2,3,0,0,0,1,2,2,54,100,2,3\]/[1,0,1,2,54,100,2,1,0,0,0,1,2,2,54,100,2,3]/'
reject_changed_observation idleGoalEdit 'issuing a duplicate graph restart' 's/\[1,1,1,3,54,100,2,3,1,46,7,0,2,3,81,100,3,6\]/[1,1,1,3,54,100,2,3,2,46,7,0,2,3,81,100,3,6]/'
reject_changed_observation idleGoalEdit 'using native journal width for graph' 's/\[1,1,1,3,54,100,2,3,1,46,7,0,2,3,81,100,3,6\]/[1,1,1,3,54,100,2,3,1,46,6,0,2,3,81,100,3,6]/'
reject_changed_observation idleGoalEdit 'forgetting graph goal usage' 's/\[1,1,1,3,54,100,2,3,1,46,7,0,2,3,81,100,3,6\]/[1,1,1,3,54,100,2,3,1,46,7,0,2,3,54,100,3,6]/'
reject_changed_observation idleGoalEdit 'reopening at the old graph status' 's/\[1,2,1,3,54,100,2,3,0,0,0,1,1,3,54,100,2,3\]/[1,2,1,3,54,100,2,3,0,0,0,1,1,2,54,100,2,3]/'
reject_changed_observation idleGoalEdit 'issuing a graph edit after missed reclaim' 's/\[1,3,1,3,54,100,2,3,0,0,0,1,1,3,54,100,2,3\]/[1,3,1,3,54,100,2,3,1,0,0,1,1,3,54,100,2,3]/'
reject_changed_observation idleGoalEdit 'changing the budget on a refused graph edit' 's/\[1,3,1,3,54,100,2,3,0,0,0,1,1,3,54,100,2,3\]/[1,3,1,3,54,100,2,3,0,0,0,1,1,3,54,0,2,3]/'
reject_changed_observation goalRetryUsage 'suppressing a permitted retry' 's/\[0,0,3,1,2,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,1,2,0,0,1,1,0,36,20000\]/[0,0,2,1,2,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,1,2,0,0,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'forgetting the zero-delay retry' 's/\[0,0,3,1,2,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,1,2,0,0,1,1,0,36,20000\]/[0,0,3,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,1,2,0,0,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'charging the unreported refusal' 's/\[0,0,3,1,2,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,1,2,0,0,1,1,0,36,20000\]/[0,0,3,1,3,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,1,2,0,0,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'attributing success to the refused request' 's/\[0,0,3,1,2,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,1,2,0,0,1,1,0,36,20000\]/[0,0,3,1,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,1,2,0,0,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'retrying a disclosed report' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,3,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'announcing a forbidden retry' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,1,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'dropping the reported failure charge' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,1,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'relabeling the opening visit' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,2,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'erasing preceding cache reads' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,0,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'losing short writes on the opening visit' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,0,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'posting against a nonexistent retry' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'settling the previous turn' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,1,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'reusing a billing stamp' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,1,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'inflating cached input' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,10,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'dropping the second short write' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,0,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'charging only input' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,0,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'losing cache evidence' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,0,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'losing usage completeness' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,0,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'dropping the failed charge price' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,0,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'misplacing the failed provider quote' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,10000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'forgetting protected spending' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,10000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'discounting writes twice' 's/\[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[0,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,34,2,0,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'counting the retry as another call' 's/\[1,0,3,1,2,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,1,2,0,0,1,1,0,36,20000\]/[1,0,3,1,2,1,1,1,100,80,5,7,1,1,1,10000,10000,3,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,3,0,3,0,0,1,2,0,0,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'inventing an estimate on measured evidence' 's/\[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,1,3,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'pausing instead of limiting at equality' 's/\[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,1,0,0,3,3,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'reporting success after graph failure' 's/\[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,2,1,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'erasing the local slash failure' 's/\[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,0,1,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'losing the provider status' 's/\[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,0,1,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'missing token ceiling equality' 's/\[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,0,1,0,36,20000]/'
reject_changed_observation goalRetryUsage 'allowing protected spending' 's/\[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,0,0,36,20000]/'
reject_changed_observation goalRetryUsage 'counting the quote twice' 's/\[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,0,36,20000\]/[1,1,2,0,2,1,1,1,100,80,5,7,1,1,1,10000,10000,2,2,2,10,8,2,7,1,1,1,20000,20000,30000,36,2,0,3,0,0,3,3,1,1,1,1,20000,36,20000]/'
reject_changed_observation goalSummaryMixed 'changing the first turn' 's/\[0,0,277,1,1,1,200,0,1,1,1,1000,980,5,7,1,1,20000,14400,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1\]/[0,0,277,1,1,2,200,0,1,1,1,1000,980,5,7,1,1,20000,14400,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'losing the initial debit' 's/\[0,0,277,1,1,1,200,0,1,1,1,1000,980,5,7,1,1,20000,14400,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1\]/[0,0,277,1,1,1,200,0,1,1,1,1000,980,5,7,1,1,20000,14400,1,0,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'advancing a turn on the retry' 's/\[0,0,277,2,2,2,429,2,0,0,0,0,0,0,0,0,0,0,0,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1\]/[0,0,277,2,2,2,429,2,0,0,0,0,0,0,0,0,0,0,0,2,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'losing the 429' 's/\[0,0,277,2,2,2,429,2,0,0,0,0,0,0,0,0,0,0,0,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1\]/[0,0,277,2,2,2,200,2,0,0,0,0,0,0,0,0,0,0,0,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'replacing the pending stamp' 's/\[0,0,277,2,2,2,429,2,0,0,0,0,0,0,0,0,0,0,0,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1\]/[0,0,277,2,2,2,429,3,0,0,0,0,0,0,0,0,0,0,0,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'posting the rate refusal' 's/\[0,0,277,2,2,2,429,2,0,0,0,0,0,0,0,0,0,0,0,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1\]/[0,0,277,2,2,2,429,2,2,0,0,0,0,0,0,0,0,0,0,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'including summary units before its reply' 's/\[0,0,277,2,2,2,429,2,0,0,0,0,0,0,0,0,0,0,0,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1\]/[0,0,277,2,2,2,429,2,0,0,0,0,0,0,0,0,0,0,0,1,1,243,0,1,1,1,14400,5600,1,0,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'replaying the original turn number on the wire' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,1,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'charging the first attempt' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,2,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'posting on the next ledger turn' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,2,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'reissuing a stamp' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,3,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'subtracting short writes as reads' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,2,200,10,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'dropping the write split' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,2,200,0,0,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'conflating explicit zero with omission' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,0,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'overwriting the provider quote' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,25800,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'selecting the quote over the measured price' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,30000,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'counting writes twice' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,253,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'inventing an estimate' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,1,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'forgetting the protected difference' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,5600,2,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'recording the quote as summary expense' 's/\[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,25800000000,4,2,3,0,0,1\]/[0,0,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,25800,1,2,243,0,1,1,1,40200,9800,2,30000000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'ignoring the last completion units' 's/\[0,0,277,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,277,0,3,1,1,49500,40500,3,25800000000,4,2,3,0,0,1\]/[0,0,277,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,243,0,3,1,1,49500,40500,3,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'overriding exact exhaustion' 's/\[0,0,277,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,277,0,3,1,1,49500,40500,3,25800000000,4,2,3,0,0,1\]/[0,0,277,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,277,0,2,1,1,49500,40500,3,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'charging inspection as a prompt' 's/\[0,0,277,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,277,0,3,1,1,49500,40500,3,25800000000,4,2,3,0,0,1\]/[0,0,277,5,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,277,0,3,1,1,49500,40500,3,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'limiting with slack' 's/\[0,0,278,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,277,0,2,1,1,49500,40500,3,25800000000,4,2,3,0,0,1\]/[0,0,278,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,277,0,3,1,1,49500,40500,3,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'inventing measured reads' 's/\[0,1,277,3,3,2,200,2,3,1,2,200,0,10,16,0,1,30000,30000,1,2,243,1,1,1,1,44400,5600,2,30000000000,4,2,3,0,0,1\]/[0,1,277,3,3,2,200,2,3,1,2,200,0,10,16,1,1,30000,30000,1,2,243,1,1,1,1,44400,5600,2,30000000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'losing completeness for absent reads' 's/\[0,1,277,3,3,2,200,2,3,1,2,200,0,10,16,0,1,30000,30000,1,2,243,1,1,1,1,44400,5600,2,30000000000,4,2,3,0,0,1\]/[0,1,277,3,3,2,200,2,3,1,2,200,0,10,16,0,0,30000,30000,1,2,243,1,1,1,1,44400,5600,2,30000000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'charging a guessed summary estimate' 's/\[0,1,277,3,3,2,200,2,3,1,2,200,0,10,16,0,1,30000,30000,1,2,243,1,1,1,1,44400,5600,2,30000000000,4,2,3,0,0,1\]/[0,1,277,3,3,2,200,2,3,1,2,200,0,10,16,0,1,30000,25800,1,2,243,1,1,1,1,44400,5600,2,30000000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'clearing the estimate on measured completion' 's/\[0,1,277,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,277,1,3,1,1,53700,36300,3,30000000000,4,2,3,0,0,1\]/[0,1,277,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,277,0,3,1,1,53700,36300,3,30000000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'restoring a precise goal from an estimate' 's/\[0,1,277,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,277,1,3,1,1,53700,36300,3,30000000000,4,2,3,0,0,1\]/[0,1,277,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,277,0,3,1,1,53700,36300,3,30000000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'reopening with the wrong charge owner' 's/\[0,1,278,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,277,1,2,1,1,53700,36300,3,30000000000,4,2,3,0,0,1\]/[0,1,278,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,277,1,2,1,1,53700,36300,2,30000000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'guessing an overlapping split' 's/\[0,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,1,2,0,0,1\]/[0,2,278,3,3,2,200,2,3,1,2,200,0,10,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,1,2,0,0,1]/'
reject_changed_observation goalSummaryMixed 'dropping an invalid-split quote' 's/\[0,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,1,2,0,0,1\]/[0,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,0,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,1,2,0,0,1]/'
reject_changed_observation goalSummaryMixed 'advancing a goal on invalid evidence' 's/\[0,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,1,2,0,0,1\]/[0,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,243,1,4,1,0,44400,5600,2,30000000000,3,1,2,0,0,1]/'
reject_changed_observation goalSummaryMixed 'missing the usage barrier' 's/\[0,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,1,2,0,0,1\]/[0,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,1,1,0,44400,5600,2,30000000000,3,1,2,0,0,1]/'
reject_changed_observation goalSummaryMixed 'restoring completeness from invalid counters' 's/\[0,2,278,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,1,2,0,0,1\]/[0,2,278,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,27,1,4,1,1,44400,5600,2,30000000000,3,1,2,0,0,1]/'
reject_changed_observation goalSummaryMixed 'forgetting the retry' 's/\[1,0,277,1,1,1,200,0,1,1,1,1000,980,5,7,1,1,20000,14400,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,1,0,1\]/[1,0,277,1,1,1,200,0,1,1,1,1000,980,5,7,1,1,20000,14400,1,1,27,0,1,1,1,14400,5600,1,0,4,2,3,1,0,0]/'
reject_changed_observation goalSummaryMixed 'substituting native status for successful Sigil' 's/\[1,0,277,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,277,0,3,1,1,49500,40500,3,25800000000,4,2,3,1,0,1\]/[1,0,277,4,4,2,200,0,4,2,3,321,300,3,13,1,1,40000,9300,2,3,277,0,3,1,1,49500,40500,3,25800000000,4,2,3,0,0,1]/'
reject_changed_observation goalSummaryMixed 'sending after invalid evidence' 's/\[1,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,2,2,2,1,1\]/[1,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,4,2,2,2,1,1]/'
reject_changed_observation goalSummaryMixed 'losing the Sigil preparation' 's/\[1,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,2,2,2,1,1\]/[1,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,1,2,2,1,1]/'
reject_changed_observation goalSummaryMixed 'adding a debit for preparation' 's/\[1,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,2,2,2,1,1\]/[1,2,278,3,3,2,200,2,3,1,2,200,0,0,16,0,0,30000,30000,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,2,3,2,1,1]/'
reject_changed_observation goalSummaryMixed 'concealing the graph guard' 's/\[1,2,278,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,2,2,2,1,1\]/[1,2,278,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,2,2,1,1,1]/'
reject_changed_observation goalSummaryMixed 'reporting success after grant refusal' 's/\[1,2,278,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,2,2,2,1,1\]/[1,2,278,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,27,1,4,1,0,44400,5600,2,30000000000,3,2,2,2,0,1]/'
reject_changed_observation goalResumeParts 'sending the opening request on the temporary model' 's/\[0,0,44,1,1,1,1,0,1,1,1,5400,1,0,27,0,2,1,5400,10000\]/[0,0,44,1,1,2,1,0,1,1,1,5400,1,0,27,0,2,1,5400,10000]/'
reject_changed_observation goalResumeParts 'counting initial cache writes twice' 's/\[0,0,44,1,1,1,1,0,1,1,1,5400,1,0,27,0,2,1,5400,10000\]/[0,0,44,1,1,1,1,0,1,1,1,5400,1,0,32,0,2,1,5400,10000]/'
reject_changed_observation goalResumeParts 'dropping the opening price difference' 's/\[0,0,44,1,1,1,1,0,1,1,1,5400,1,0,27,0,2,1,5400,10000\]/[0,0,44,1,1,1,1,0,1,1,1,5400,1,0,27,0,2,1,5400,5400]/'
reject_changed_observation goalResumeParts 'losing a temporary override' 's/\[0,0,44,2,2,2,2,0,2,2,2,2580,1,1,36,0,1,1,7980,30000\]/[0,0,44,2,2,1,2,0,2,2,2,2580,1,1,36,0,1,1,7980,30000]/'
reject_changed_observation goalResumeParts 'posting part one as a main turn' 's/\[0,0,44,2,2,2,2,0,2,2,2,2580,1,1,36,0,1,1,7980,30000\]/[0,0,44,2,2,2,1,0,2,2,2,2580,1,1,36,0,1,1,7980,30000]/'
reject_changed_observation goalResumeParts 'repricing the temporary summary as the quote' 's/\[0,0,44,2,2,2,2,0,2,2,2,2580,1,1,36,0,1,1,7980,30000\]/[0,0,44,2,2,2,2,0,2,2,2,20000,1,1,36,0,1,1,7980,30000]/'
reject_changed_observation goalResumeParts 'counting both parts on the first answer' 's/\[0,0,44,2,2,2,2,0,2,2,2,2580,1,1,36,0,1,1,7980,30000\]/[0,0,44,2,2,2,2,0,2,2,2,2580,1,2,36,0,1,1,7980,30000]/'
reject_changed_observation goalResumeParts 'losing output in the first part' 's/\[0,0,44,2,2,2,2,0,2,2,2,2580,1,1,36,0,1,1,7980,30000\]/[0,0,44,2,2,2,2,0,2,2,2,2580,1,1,29,0,1,1,7980,30000]/'
reject_changed_observation goalResumeParts 'advancing a main turn on a summary' 's/\[0,0,44,3,3,2,2,0,3,3,2,1380,1,2,41,0,1,1,9360,60000\]/[0,0,44,3,3,2,2,0,3,3,2,1380,2,2,41,0,1,1,9360,60000]/'
reject_changed_observation goalResumeParts 'reusing the first receipt' 's/\[0,0,44,3,3,2,2,0,3,3,2,1380,1,2,41,0,1,1,9360,60000\]/[0,0,44,3,3,2,2,0,3,2,2,1380,1,2,41,0,1,1,9360,60000]/'
reject_changed_observation goalResumeParts 'claiming the saved model paid for part two' 's/\[0,0,44,3,3,2,2,0,3,3,2,1380,1,2,41,0,1,1,9360,60000\]/[0,0,44,3,3,2,2,0,3,3,1,1380,1,2,41,0,1,1,9360,60000]/'
reject_changed_observation goalResumeParts 'losing the second summary charge' 's/\[0,0,44,3,3,2,2,0,3,3,2,1380,1,2,41,0,1,1,9360,60000\]/[0,0,44,3,3,2,2,0,2,3,2,1380,1,2,41,0,1,1,9360,60000]/'
reject_changed_observation goalResumeParts 'omitting the second part units' 's/\[0,0,44,3,3,2,2,0,3,3,2,1380,1,2,41,0,1,1,9360,60000\]/[0,0,44,3,3,2,2,0,3,3,2,1380,1,2,36,0,1,1,9360,60000]/'
reject_changed_observation goalResumeParts 'forgetting earlier quote protection' 's/\[0,0,44,3,3,2,2,0,3,3,2,1380,1,2,41,0,1,1,9360,60000\]/[0,0,44,3,3,2,2,0,3,3,2,1380,1,2,41,0,1,1,9360,30000]/'
reject_changed_observation goalResumeParts 'failing to use the temporary route on completion' 's/\[0,0,44,4,4,2,1,0,4,4,2,890,2,2,44,0,4,1,10250,100000\]/[0,0,44,4,4,1,1,0,4,4,2,890,2,2,44,0,4,1,10250,100000]/'
reject_changed_observation goalResumeParts 'ignoring completion at equality' 's/\[0,0,44,4,4,2,1,0,4,4,2,890,2,2,44,0,4,1,10250,100000\]/[0,0,44,4,4,2,1,0,4,4,2,890,2,2,41,0,4,1,10250,100000]/'
reject_changed_observation goalResumeParts 'completing despite equality' 's/\[0,0,44,4,4,2,1,0,4,4,2,890,2,2,44,0,4,1,10250,100000\]/[0,0,44,4,4,2,1,0,4,4,2,890,2,2,44,0,5,1,10250,100000]/'
reject_changed_observation goalResumeParts 'reopening an exhausted goal' 's/\[0,0,44,5,4,0,0,0,4,0,0,0,2,2,44,0,4,1,10250,100000\]/[0,0,44,5,5,0,0,0,4,0,0,0,2,2,44,0,4,1,10250,100000]/'
reject_changed_observation goalResumeParts 'ignoring budget headroom' 's/\[0,1,45,4,4,2,1,0,4,4,2,890,2,2,44,0,5,1,10250,100000\]/[0,1,45,4,4,2,1,0,4,4,2,890,2,2,44,0,4,1,10250,100000]/'
reject_changed_observation goalResumeParts 'allowing another turn after completion' 's/\[0,1,45,5,4,0,0,0,4,0,0,0,2,2,44,0,5,1,10250,100000\]/[0,1,45,5,4,0,0,0,5,0,0,0,2,2,44,0,5,1,10250,100000]/'
reject_changed_observation goalResumeParts 'advancing the goal on impossible counters' 's/\[0,2,44,2,2,2,2,0,2,2,2,20000,1,1,27,1,3,1,25400,30000\]/[0,2,44,2,2,2,2,0,2,2,2,20000,1,1,36,1,3,1,25400,30000]/'
reject_changed_observation goalResumeParts 'dropping the quote on invalid usage' 's/\[0,2,44,2,2,2,2,0,2,2,2,20000,1,1,27,1,3,1,25400,30000\]/[0,2,44,2,2,2,2,0,2,2,2,0,1,1,27,1,3,1,25400,30000]/'
reject_changed_observation goalResumeParts 'forgetting estimated evidence at usage stop' 's/\[0,2,44,2,2,2,2,0,2,2,2,20000,1,1,27,1,3,1,25400,30000\]/[0,2,44,2,2,2,2,0,2,2,2,20000,1,1,27,0,3,1,25400,30000]/'
reject_changed_observation goalResumeParts 'issuing a second part after unusable usage' 's/\[0,2,44,2,2,2,2,0,2,2,2,20000,1,1,27,1,3,1,25400,30000\]/[0,2,44,2,3,2,2,0,2,2,2,20000,1,1,27,1,3,1,25400,30000]/'
reject_changed_observation goalResumeParts 'charging a refused restart' 's/\[0,2,44,3,2,0,0,28000,2,0,0,0,1,1,27,1,3,1,25400,30000\]/[0,2,44,3,2,0,0,28000,3,0,0,0,1,1,27,1,3,1,25400,30000]/'
reject_changed_observation goalResumeParts 'checking the recorded subtotal instead of protected total' 's/\[0,2,44,3,2,0,0,28000,2,0,0,0,1,1,27,1,3,1,25400,30000\]/[0,2,44,3,2,0,0,28000,2,0,0,0,1,1,27,1,3,1,25400,25400]/'
reject_changed_observation goalResumeParts 'ignoring the capped restart attempt' 's/\[0,2,44,3,2,0,0,28000,2,0,0,0,1,1,27,1,3,1,25400,30000\]/[0,2,44,3,2,0,0,0,2,0,0,0,1,1,27,1,3,1,25400,30000]/'
reject_changed_observation goalResumeParts 'reusing the temporary model after explicit restart' 's/\[0,2,44,4,3,1,1,40000,3,3,1,3300,2,1,44,1,4,1,28700,70000\]/[0,2,44,4,3,2,1,40000,3,3,1,3300,2,1,44,1,4,1,28700,70000]/'
reject_changed_observation goalResumeParts 'inventing another summary' 's/\[0,2,44,4,3,1,1,40000,3,3,1,3300,2,1,44,1,4,1,28700,70000\]/[0,2,44,4,3,1,1,40000,3,3,1,3300,2,2,44,1,4,1,28700,70000]/'
reject_changed_observation goalResumeParts 'dropping the estimate after a measured completion' 's/\[0,2,44,4,3,1,1,40000,3,3,1,3300,2,1,44,1,4,1,28700,70000\]/[0,2,44,4,3,1,1,40000,3,3,1,3300,2,1,44,0,4,1,28700,70000]/'
reject_changed_observation goalResumeParts 'discarding protected overrun' 's/\[0,2,44,4,3,1,1,40000,3,3,1,3300,2,1,44,1,4,1,28700,70000\]/[0,2,44,4,3,1,1,40000,3,3,1,3300,2,1,44,1,4,1,28700,40000]/'
reject_changed_observation goalResumeParts 'reporting an absent price as known' 's/\[0,3,44,2,2,2,2,0,2,2,2,0,1,1,27,1,3,0,5400,0\]/[0,3,44,2,2,2,2,0,2,2,2,0,1,1,27,1,3,1,5400,0]/'
reject_changed_observation goalResumeParts 'forgetting a received but unpriced answer' 's/\[0,3,44,2,2,2,2,0,2,2,2,0,1,1,27,1,3,0,5400,0\]/[0,3,44,2,2,2,2,0,1,2,2,0,1,1,27,1,3,0,5400,0]/'
reject_changed_observation goalResumeParts 'restarting under unknown pricing' 's/\[0,3,44,3,2,0,0,40000,2,0,0,0,1,1,27,1,3,0,5400,0\]/[0,3,44,3,3,0,0,40000,2,0,0,0,1,1,27,1,3,0,5400,0]/'
reject_changed_observation goalResumeParts 'restoring price certainty on a measured reply' 's/\[0,3,44,4,3,1,1,0,3,3,1,3300,2,1,44,1,4,0,8700,0\]/[0,3,44,4,3,1,1,0,3,3,1,3300,2,1,44,1,4,1,8700,0]/'
reject_changed_observation goalResumeParts 'erasing the known subtotal on reopen' 's/\[0,3,44,5,3,0,0,0,3,0,0,0,2,1,44,1,4,0,8700,0\]/[0,3,44,5,3,0,0,0,3,0,0,0,2,1,44,1,4,0,0,0]/'
reject_changed_observation goalResumeParts 'claiming the protected total is available on reopen' 's/\[0,3,44,5,3,0,0,0,3,0,0,0,2,1,44,1,4,0,8700,0\]/[0,3,44,5,3,0,0,0,3,0,0,0,2,1,44,1,4,0,8700,70000]/'
reject_changed_observation goalResumeParts 'using a native-only witness' 's/\[1,0,44,1,1,1,1,0,1,1,1,5400,1,0,27,0,2,1,5400,10000\]/[0,0,44,1,1,1,1,0,1,1,1,5400,1,0,27,0,2,1,5400,10000]/'
reject_changed_observation goalResumeParts 'mislabeling the Sigil part stamp' 's/\[1,0,44,3,3,2,2,0,3,3,2,1380,1,2,41,0,1,1,9360,60000\]/[1,0,44,3,3,2,2,0,3,2,2,1380,1,2,41,0,1,1,9360,60000]/'
reject_changed_observation goalResumeParts 'losing the restored route debit in Sigil' 's/\[1,2,44,4,3,1,1,40000,3,3,1,3300,2,1,44,1,4,1,28700,70000\]/[1,2,44,4,3,1,1,40000,3,3,2,3300,2,1,44,1,4,1,28700,70000]/'
reject_changed_observation goalResumeParts 'confusing explicit uncapped recovery with a paid retry' 's/\[1,3,44,4,3,1,1,0,3,3,1,3300,2,1,44,1,4,0,8700,0\]/[1,3,44,4,3,1,1,40000,3,3,1,3300,2,1,44,1,4,0,8700,0]/'
reject_changed_observation goalResumeParts 'issuing another Sigil main request after exhaustion' 's/\[1,3,44,5,3,0,0,0,3,0,0,0,2,1,44,1,4,0,8700,0\]/[1,3,44,5,4,0,0,0,3,0,0,0,2,1,44,1,4,0,8700,0]/'
reject_changed_observation socketHeld 'losing a note on an unanswered socket' 's/\[1,1,2,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[0,1,2,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation socketHeld 'disabling legitimate HTTP fallback' 's/\[1,1,2,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,0,2,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation socketHeld 'losing the fallback trace' 's/\[1,1,2,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation socketHeld 'billing a provisional delta' 's/\[1,1,2,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,1,2,0,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation socketHeld 'turning a delta into a saved answer' 's/\[1,1,2,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[1,1,2,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation socketHeld 'restoring a consumed note' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[1,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'sending HTTP after successful continuation' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,1,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'losing a successful trace' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,0,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'forgetting the steered user' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,1,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'missing steer attribution' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,0,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'omitting the prior answer' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,1,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'losing the second model call' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,1,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'colliding two billing stamps' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,1,2,2,53,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'missing the continuation turn' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,2,2,1,53,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'forgetting the paid prefix' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,2,2,2,13,8,9,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'losing output on the second response' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,2,2,2,53,8,2,50000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'dropping the second price' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,2,2,2,53,8,9,20000,0,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'double protecting an included quote' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,50000,1,1,20000,1,2,30000]/'
reject_changed_observation socketHeld 'swapping the first price' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,30000,1,2,30000]/'
reject_changed_observation socketHeld 'renumbering a continuation as a separate request' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,2,2,30000]/'
reject_changed_observation socketHeld 'sharing a turn between reported answers' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,1,30000]/'
reject_changed_observation socketHeld 'swapping the second price' 's/\[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,30000\]/[0,0,1,1,2,1,2,2,2,2,2,53,8,9,50000,0,1,1,20000,1,2,20000]/'
reject_changed_observation socketHeld 'losing a note despite paid disconnect' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[0,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'retrying a completed paid response' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,1,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'opening an extra trace after paid disconnect' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,2,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'reporting a failed exchange as success' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,1,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'publishing an unacknowledged user' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,1,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'publishing held text after disconnect' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,1,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'opening a spurious continuation' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,2,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'dropping the paid stamp' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,0,1,1,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'charging the same socket reply twice' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,2,1,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'losing the paid turn on failure' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,1,0,40,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'subtracting cache reads from total input' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,1,1,32,8,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'forgetting cache reads after disconnect' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,1,1,40,0,2,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'losing paid output after disconnect' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,1,1,40,8,0,20000,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'losing the protected subtotal' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,1,1,40,8,2,0,0,1,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'charging an unsent fallback' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,2,1,20000,0,0,0]/'
reject_changed_observation socketHeld 'claiming the held answer paid for a second turn' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,2,20000,0,0,0]/'
reject_changed_observation socketHeld 'clearing the held price' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,0,0,0,0]/'
reject_changed_observation socketHeld 'inventing a continuation receipt' 's/\[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,0,0,0\]/[1,0,1,0,1,0,0,1,1,1,1,40,8,2,20000,0,1,1,20000,1,0,0]/'
reject_changed_observation sigilDisconnect 'posting a dependent fragment on fallback failure' 's/\[1,2,2,0,3,0,2,3,4,3\]/[1,2,3,0,3,0,2,3,4,3]/'
reject_changed_observation sigilDisconnect 'retrying an unpriced paid predecessor' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,1,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'forgetting an unpriced predecessor' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,0,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'consuming a note before disconnect' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,1,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'publishing a queued note as an ordinary user' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,1,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'omitting the failed ask' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,0,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'counting a failed graph step as a returned call' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,1,1,1,1,40,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'saving dependent text' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,2,1,1,40,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'attributing the charge to a replacement' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,2,1,40,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'renumbering the first paid turn' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,1,2,40,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'losing input on the abandoned prefix' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,0,8,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'losing paid cached reads' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,0,0,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'inventing cache writes' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,8,8,2,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'dropping output on the abandoned prefix' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,8,0,0,1,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'forgetting measured cache evidence' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,8,0,2,0,1,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'discarding complete usage with an unknown price' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,0,0,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'turning an unknown price into measured zero' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'scrambling a restored charged queue' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,0,3,3,3]/'
reject_changed_observation sigilDisconnect 'replaying a priced predecessor over HTTP' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,20000,3,4,3\]/[1,1,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,20000,3,4,3]/'
reject_changed_observation sigilDisconnect 'billing the dependent fragment as a second call' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,20000,3,4,3\]/[1,0,2,0,0,1,0,1,1,1,40,8,0,2,1,1,1,20000,3,4,3]/'
reject_changed_observation sigilDisconnect 'loosening paid failure result semantics' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,20000,3,4,3\]/[1,0,1,0,0,1,1,1,1,1,40,8,0,2,1,1,1,20000,3,4,3]/'
reject_changed_observation sigilDisconnect 'dropping certainty on a priced reply' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,20000,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,0,20000,3,4,3]/'
reject_changed_observation sigilDisconnect 'dropping a quote after paid failure' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,20000,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,0,3,4,3]/'
reject_changed_observation sigilDisconnect 'losing the final queued note' 's/\[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,20000,3,4,3\]/[1,0,1,0,0,1,0,1,1,1,40,8,0,2,1,1,1,20000,3,4,0]/'
reject_changed_observation goalForcedContext 'opening without goal tools' 's/\[0,0,1,1,1,2,1,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[0,0,1,1,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation goalForcedContext 'exposing a summary before overflow' 's/\[0,1,2,1,4,2,1,0,1,0,1,1,4,1,0,1,1,0,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,1,2,1,4,2,1,0,1,1,1,1,4,1,0,1,1,0,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'deleting the original assistant' 's/\[0,1,2,1,4,2,1,0,1,0,1,1,4,1,0,1,1,0,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,1,2,1,4,2,1,0,0,0,1,1,4,1,0,1,1,0,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'dropping the first read' 's/\[0,1,2,1,4,2,1,0,1,0,1,1,4,1,0,1,1,0,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,1,2,1,4,2,1,0,1,0,0,1,4,1,0,1,1,0,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'deleting the first result' 's/\[0,1,2,1,4,2,1,0,1,0,1,1,4,1,0,1,1,0,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,1,2,1,4,2,1,0,1,0,1,0,4,1,0,1,1,0,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'billing the rejected POST' 's/\[0,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,2,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'routing overflow to a main retry' 's/\[0,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,2,3,1,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'granting summary tools' 's/\[0,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,2,3,2,1,2,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'duplicating the summary task' 's/\[0,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,2,3,2,2,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'omitting summary intent' 's/\[0,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'prematurely charging the goal' 's/\[0,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[0,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,123,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'restoring the original opening after installation' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,1,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'hiding the forged summary on wire' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,0,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'retaining the old canonical opening' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,1,1,1,4,1,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'publishing without a wrapped summary' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,1,1,1,4,0,0,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'losing the retained pair' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,0,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'substituting a forged objective' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,0,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'leaving the paid intent open' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,1,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'advancing a turn for the summary' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,2,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'billing the refused request instead of the summary' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,2,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'treating summary prose as completion' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,2,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'charging cached reads' 's/\[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[0,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,223,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'losing the new objective read' 's/\[0,4,5,1,6,2,0,0,1,1,2,2,6,0,1,2,2,0,1,1,0,1,1,157,2,3,4,3,2,0,1521,1400,18,36,38700,90000\]/[0,4,5,1,6,2,0,0,1,1,2,2,6,0,1,2,1,0,1,1,0,1,1,157,2,3,4,3,2,0,1521,1400,18,36,38700,90000]/'
reject_changed_observation goalForcedContext 'reusing stale goal usage' 's/\[0,4,5,1,6,2,0,0,1,1,2,2,6,0,1,2,2,0,1,1,0,1,1,157,2,3,4,3,2,0,1521,1400,18,36,38700,90000\]/[0,4,5,1,6,2,0,0,1,1,2,2,6,0,1,2,2,0,1,1,0,1,1,27,2,3,4,3,2,0,1521,1400,18,36,38700,90000]/'
reject_changed_observation goalForcedContext 'dropping a second tool output' 's/\[0,4,5,1,6,2,0,0,1,1,2,2,6,0,1,2,2,0,1,1,0,1,1,157,2,3,4,3,2,0,1521,1400,18,36,38700,90000\]/[0,4,5,1,6,2,0,0,1,1,2,1,6,0,1,2,2,0,1,1,0,1,1,157,2,3,4,3,2,0,1521,1400,18,36,38700,90000]/'
reject_changed_observation goalForcedContext 'adding a final retry' 's/\[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[0,5,6,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000]/'
reject_changed_observation goalForcedContext 'ending before actual completion' 's/\[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,1,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000]/'
reject_changed_observation goalForcedContext 'allowing a forged shell action' 's/\[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,1,1621,1480,23,43,44100,100000]/'
reject_changed_observation goalForcedContext 'dropping a posting' 's/\[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,3,5,4,3,0,1621,1480,23,43,44100,100000]/'
reject_changed_observation goalForcedContext 'counting summary as a tool' 's/\[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,4,0,1621,1480,23,43,44100,100000]/'
reject_changed_observation goalForcedContext 'losing cache writes' 's/\[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,0,43,44100,100000]/'
reject_changed_observation goalForcedContext 'losing quote protection' 's/\[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,44100]/'
reject_changed_observation goalForcedContext 'billing provider quotes as measured cost' 's/\[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[0,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,100000,100000]/'
reject_changed_observation goalForcedContext 'substituting a native opening for Sigil' 's/\[1,0,1,1,1,2,1,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0\]/[0,0,1,1,1,2,1,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]/'
reject_changed_observation goalForcedContext 'ignoring overflow in Sigil' 's/\[1,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[1,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,0,0,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'closing Sigil before the real update' 's/\[1,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[1,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,2,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'losing Sigil summary debit' 's/\[1,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[1,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,0,1,1,0,1,1,123,1,2,3,1,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'revoking real read tools in Sigil' 's/\[1,4,5,1,6,2,0,0,1,1,2,2,6,0,1,2,2,0,1,1,0,1,1,157,2,3,4,3,2,0,1521,1400,18,36,38700,90000\]/[1,4,5,1,6,0,0,0,1,1,2,2,6,0,1,2,2,0,1,1,0,1,1,157,2,3,4,3,2,0,1521,1400,18,36,38700,90000]/'
reject_changed_observation goalForcedContext 'charging the Sigil goal twice' 's/\[1,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[1,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,0,1,1,0,2,1,368,3,4,5,4,3,0,1621,1480,23,43,44100,100000]/'
reject_changed_observation goalForcedContext 'leaking the opening onto the Marked wire' 's/\[2,1,2,1,3,2,0,1,0,0,1,1,4,1,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[2,1,2,1,3,2,1,1,0,0,1,1,4,1,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'omitting the standalone note' 's/\[2,1,2,1,3,2,0,1,0,0,1,1,4,1,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[2,1,2,1,3,2,0,0,0,0,1,1,4,1,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'leaving the raw marked assistant on the projected wire' 's/\[2,1,2,1,3,2,0,1,0,0,1,1,4,1,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[2,1,2,1,3,2,0,1,1,0,1,1,4,1,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'overwriting the canonical opening on projection' 's/\[2,1,2,1,3,2,0,1,0,0,1,1,4,1,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[2,1,2,1,3,2,0,1,0,0,1,1,4,0,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'detaching the pair from the projected input' 's/\[2,1,2,1,3,2,0,1,0,0,1,1,4,1,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[2,1,2,1,3,2,0,1,0,0,1,0,4,1,0,1,1,1,0,0,0,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'projecting the summary task as a note' 's/\[2,2,3,2,1,0,0,0,0,0,0,0,4,1,0,1,1,1,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000\]/[2,2,3,2,1,0,0,1,0,0,0,0,4,1,0,1,1,1,1,0,1,1,1,27,1,1,1,1,1,0,1000,980,5,7,14400,20000]/'
reject_changed_observation goalForcedContext 'restoring the old note after the source changed' 's/\[2,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,1,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[2,3,4,1,4,2,0,1,1,1,1,1,4,0,1,1,1,1,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'duplicating the accepted projection' 's/\[2,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,1,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[2,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,2,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'dropping the retained assistant after compaction' 's/\[2,3,4,1,4,2,0,0,1,1,1,1,4,0,1,1,1,1,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000\]/[2,3,4,1,4,2,0,0,0,1,1,1,4,0,1,1,1,1,1,1,0,1,1,123,1,2,3,2,1,0,1200,1100,15,23,29400,50000]/'
reject_changed_observation goalForcedContext 'losing the second saved read after projection' 's/\[2,4,5,1,6,2,0,0,1,1,2,2,6,0,1,2,2,1,1,1,0,1,1,157,2,3,4,3,2,0,1521,1400,18,36,38700,90000\]/[2,4,5,1,6,2,0,0,1,1,2,2,6,0,1,1,2,1,1,1,0,1,1,157,2,3,4,3,2,0,1521,1400,18,36,38700,90000]/'
reject_changed_observation goalForcedContext 'turning Marked output into shell authority' 's/\[2,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,1,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[2,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,1,1,1,0,2,1,184,3,4,5,4,3,1,1621,1480,23,43,44100,100000]/'
reject_changed_observation goalForcedContext 'confusing physical attempts with posted calls' 's/\[2,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,1,1,1,0,2,1,184,3,4,5,4,3,0,1621,1480,23,43,44100,100000\]/[2,5,5,0,0,0,0,0,0,0,0,0,8,0,1,3,3,1,1,1,0,2,1,184,3,4,5,5,3,0,1621,1480,23,43,44100,100000]/'
# Resolve the pinned Lean executable and import paths once for all workers.
lake env python3 controls.py "$dir"
printf 'Conformance passed. Lean checked %s source files and %s behavior comparisons.\n' \
    "$(grep -c '^checked.*Source depends' "$dir/replay.log")" \
    "$(grep -c 'Agrees depends' "$dir/replay.log")"
