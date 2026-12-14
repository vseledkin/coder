#!/bin/sh
# Check only data from this invocation's seven Docker trials.
set -eu
file=$1
test -s "$file"
if LC_ALL=C grep -q '[^][0-9,]' "$file"; then
    echo "Invalid Harbor observations" >&2
    exit 1
fi
mkdir -p target/verification
dir=$(mktemp -d "$PWD/target/verification/harbor.XXXXXXXX")
cp "$file" "$dir/trials.json"
echo "Harbor verification evidence in $dir"
cd verification
lake build
cp Audit.lean "$dir/Harbor.lean"
{
    printf 'theorem harborAgrees : Coder.Accounting.trials = %s := by decide\n' "$(cat "$dir/trials.json")"
    echo 'run_cmd Lean.Elab.Command.liftCoreM <| audit [``harborAgrees]'
} >> "$dir/Harbor.lean"
lake env lean -DwarningAsError=true "$dir/Harbor.lean" > "$dir/replay.log" 2>&1 ||
    { cat "$dir/replay.log"; exit 1; }
grep '^harborAgrees depends' "$dir/replay.log"

# A known zero has code 1. Substituting it for an unknown cost must fail.
{
    echo 'import Coder.Accounting'
    sed -n '/^theorem harborAgrees /s/1910,0,0,0,0,0,0\]/1910,0,0,0,0,0,1]/p' "$dir/Harbor.lean"
} > "$dir/Zero.lean"
if lake env lean "$dir/Zero.lean" > "$dir/negative.log" 2>&1 ||
    ! grep -Fq 'Coder.Accounting.trials =' "$dir/negative.log" ||
    ! grep -q 'is false' "$dir/negative.log"; then
    cat "$dir/negative.log"
    echo 'Expected Lean to reject a zero substituted for an unknown Harbor cost' >&2
    exit 1
fi
# Misclassifying a turn cap as a completed task must also fail.
{
    echo 'import Coder.Accounting'
    sed -n '/^theorem harborAgrees /s/\[5,1,1,100,10,20,/[5,0,1,100,10,20,/p' "$dir/Harbor.lean"
} > "$dir/Cap.lean"
if lake env lean "$dir/Cap.lean" > "$dir/cap-negative.log" 2>&1 ||
    ! grep -Fq 'Coder.Accounting.trials =' "$dir/cap-negative.log" ||
    ! grep -q 'is false' "$dir/cap-negative.log"; then
    cat "$dir/cap-negative.log"
    echo 'Expected Lean to reject a turn cap reported as a completed task' >&2
    exit 1
fi
echo 'Lean verified seven Harbor reports and rejected an invented zero cost and a mislabeled cap.'
