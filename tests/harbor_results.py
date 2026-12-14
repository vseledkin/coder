"""Verify trial artifacts and compare published Harbor totals with the Rust session."""

import json
import math
from pathlib import Path
import sys

from coder_harbor import CoderAgent

# Separate completeness flags protect real zeros and quoted costs.
# Amounts below are integer microdollars.
cases = [
    ("bench", (200, 20, 40), 3820, True, True),
    ("partial", (100, 10, 20), 1910, False, False),
    ("quoted", (100, 10, 20), 6910, False, True),
    ("zero", (0, 0, 0), 0, True, True),
    ("unpriced", (200, 20, 40), 0, True, False),
    ("turncap", (100, 10, 20), 1910, True, True),
    ("costcap", (100, 10, 20), 1910, True, True),
]


def verify_trial(index, trial, agent, user):
    """Check native session artifacts and encode only measured values for Lean."""
    scenario, counts, subtotal, complete, priced = cases[index]
    session, = (trial / "agent/harness/sessions").iterdir()
    meta = json.loads((session / ".state/meta.json").read_text())
    for key in ("usage_complete", "cost_known", "cost_usd", "input_tokens", "cached_tokens", "output_tokens"):
        assert agent["metadata"][key] == meta[key], (scenario, key)
    assert meta["usage_complete"] is complete and meta["cost_known"] is priced, meta
    saved = (meta["input_tokens"], meta["cached_tokens"], meta["output_tokens"])
    assert saved == counts
    assert math.isclose(meta["cost_usd"], subtotal / 1_000_000)
    reported = (agent["n_input_tokens"], agent["n_cache_tokens"], agent["n_output_tokens"])
    assert reported == (counts if complete else (None, None, None)), (scenario, reported)
    cost = agent["cost_usd"]
    if priced:
        assert math.isclose(cost, subtotal / 1_000_000)
    else:
        assert cost is None, (scenario, cost)
    assert agent["metadata"]["bash_calls"] == 1
    assert agent["metadata"]["context_window"] is None
    transcript = (session / "transcript.json").read_text()
    status = {"turncap": "stopped_max_turns", "costcap": "stopped_max_cost"}.get(scenario, "done")
    assert agent["metadata"]["status"] == meta["status"] == status, (scenario, meta["status"])
    assert meta["model_calls"] == (2 if status == "done" else 1)
    assert ("Task completed." in transcript) == (status == "done")
    assert "do-not-replay" not in transcript
    assert (session / "log/result.md").read_text().startswith(f"# {status}\n")
    events = (trial / "agent/harness/events.jsonl").read_text().splitlines()
    assert json.loads(events[-1])["status"] == status
    assert f"you are {user})" in (session / "task.md").read_text()
    config = json.loads((session / "config.json").read_text())
    assert config["parallel_tool_calls"] is config["keep_reasoning_items"] is False

    # Encode none as zero and every known amount as its successor.
    stop = ["done", "stopped_max_turns", "stopped_max_cost"].index(meta["status"])
    row = [index, stop, meta["model_calls"], *saved, round(meta["cost_usd"] * 1_000_000),
           int(meta["usage_complete"]), int(meta["cost_known"])]
    row.extend(0 if v is None else v + 1 for v in reported)
    row.append(0 if cost is None else round(cost * 1_000_000) + 1)
    assert all(type(value) is int and value >= 0 for value in row)
    print(f"Verified {scenario} task, transcript, tool call, tokens {reported} and cost {cost}")
    return row


def write_rows(path, rows):
    assert len(rows) == len(cases)
    path.write_text(json.dumps(rows, separators=(",", ":")) + "\n")


def docker_trials(base):
    trial = base.with_name(base.name + "-bench")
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

    rows = []
    for index, (scenario, *_) in enumerate(cases):
        trial = base.with_name(f"{base.name}-{scenario}")
        result = json.loads((trial / "result.json").read_text())
        assert result["exception_info"] is None, trial
        assert result["verifier_result"]["rewards"]["reward"] == 1.0
        rows.append(verify_trial(index, trial, result["agent_result"], "runner"))
    write_rows(base.with_suffix(".json"), rows)


if __name__ == "__main__":
    docker_trials(Path(sys.argv[1]))
