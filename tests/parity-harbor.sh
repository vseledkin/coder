#!/bin/sh
# Run a real, non-root Harbor trial with a deterministic in-container provider.
set -eu
: "${CODER_HARBOR_BINARY:=$PWD/target/release/coder}"
export CODER_HARBOR_BINARY PYTHONPATH="$PWD" PYTHONDONTWRITEBYTECODE=1 HARBOR_TELEMETRY=0
trials="$PWD/target/harbor-trials"
name="coder-$(date +%Y%m%d-%H%M%S)-$$"
harbor trial start --path "$PWD/tests/harbor" --trials-dir "$trials" --trial-name "$name" \
    --agent coder_harbor:CoderAgent --model openai/gpt-6-astra \
    --agent-kwarg api_base=http://127.0.0.1:8042/bench/v1 --agent-kwarg reasoning_effort=high \
    --agent-kwarg keep_reasoning_items=off --agent-kwarg parallel_tool_calls=no
python3 - "$trials/$name" <<'PY'
import json
import math
from pathlib import Path
import sys

from coder_harbor import CoderAgent

trial = Path(sys.argv[1])
agent = CoderAgent(trial / "agent", base_url="http://127.0.0.1:8042/custom",
                   model_api_key_name="FIXTURE_KEY", workdir="/custom",
                   model="123", status_line="no", stream="yes",
                   accounts='{"gw-":"team-a"}', tool_output_max_chars="111")
settings = agent._config()
assert settings["model"] == "123" and agent.task_dir == "/custom"
assert settings["api_key_env"] == "FIXTURE_KEY"
assert settings["api_base"] == "http://127.0.0.1:8042/custom"
assert settings["status_line"] is False and settings["stream"] is True
assert settings["accounts"] == {"gw-": "team-a"} and settings["tool_output_max_chars"] == 111
result = json.loads((trial / "result.json").read_text())
assert result["exception_info"] is None
assert result["verifier_result"]["rewards"]["reward"] == 1.0
agent = result["agent_result"]
assert (agent["n_input_tokens"], agent["n_cache_tokens"], agent["n_output_tokens"]) == (200, 20, 40)
assert math.isclose(agent["cost_usd"], 0.00382)
assert agent["metadata"]["bash_calls"] == 1
assert agent["metadata"]["context_window"] is None
session, = (trial / "agent/harness/sessions").iterdir()
transcript = (session / "transcript.json").read_text()
assert "Task completed." in transcript and "do-not-replay" not in transcript
assert "you are runner" in (session / "task.md").read_text()
config = json.loads((session / "config.json").read_text())
assert config["parallel_tool_calls"] is config["keep_reasoning_items"] is False
print("Verified the file, transcript, Bash call, cache usage, tokens and cost.")
PY
