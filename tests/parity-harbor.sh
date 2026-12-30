#!/bin/sh
# Run non-root Harbor trials with a deterministic in-container provider.
set -eu
if test -z "${CODER_HARBOR_BINARY:-}"; then
    # Use the Docker engine's architecture and the task's libc. Never send
    # the reference checkout, credentials or trial outputs to the builder.
    mkdir -p target/harbor-linux
    archive=$(mktemp "$PWD/target/harbor-linux/build.XXXXXXXX")
    trap 'rm -f "$archive"' EXIT
    COPYFILE_DISABLE=1 tar --exclude='.DS_Store' -czf "$archive" Cargo.toml Cargo.lock src crates tests/harbor-build.Dockerfile
    docker build -f tests/harbor-build.Dockerfile --output type=local,dest=target/harbor-linux - <"$archive"
    CODER_HARBOR_BINARY="$PWD/target/harbor-linux/coder"
fi
export CODER_HARBOR_BINARY PYTHONPATH="$PWD" PYTHONDONTWRITEBYTECODE=1 HARBOR_TELEMETRY=0
trials="$PWD/target/harbor-trials"
name="coder-$(date +%Y%m%d-%H%M%S)-$$"
run_trial() {
    scenario=$1
    model=$2
    shift 2
    harbor trial start --path "$PWD/tests/harbor" --trials-dir "$trials" --trial-name "$name-$scenario" \
        --agent coder_harbor:CoderAgent --model "openai/$model" \
        --agent-kwarg "api_base=http://127.0.0.1:8042/$scenario/v1" --agent-kwarg reasoning_effort=high \
        --agent-kwarg keep_reasoning_items=off --agent-kwarg parallel_tool_calls=no "$@"
}
for scenario in bench partial quoted zero; do
    run_trial "$scenario" gpt-6-astra
done
run_trial unpriced unpriced-local --agent-kwarg 'pricing_per_token={}'
run_trial turncap gpt-6-astra --agent-kwarg max_turns=1
run_trial costcap gpt-6-astra --agent-kwarg max_cost_usd=0.001
python3 tests/harbor_results.py "$trials/$name"
if test "${1:-}" = --prove; then
    sh verification/check-harbor.sh "$trials/$name.json"
fi
