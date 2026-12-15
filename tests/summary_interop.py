"""Compare print-mode summaries and prices from actual Responses streams."""

import json
import os
import subprocess
import sys

import pytest
import fakes
from fakes import FakeResponses, say


@pytest.mark.parametrize("model,counts,flat,cost", [
    ("gpt-6.1-sol", (100_000, 80_000, 15_000, 2_000), False, 0.0755),
    ("gpt-6-astra", (300_000, 200_000, 0, 1_000), False, 2.475),
    ("gpt-6-astra", (10_000, 6_000, 3_000, 100), True, 0.051),
])
def test_summary_titles_and_cache_prices(tmp_path, isolated_home, monkeypatch, model, counts, flat, cost):
    normal = fakes.stream_events
    inp, cached, written, out = counts

    def stream(resp):
        resp["usage"] = {
            # A gateway quote must not overwrite the model or session rates.
            "input_tokens": inp, "output_tokens": out, "cost_usd": 1.23,
            "input_tokens_details": {"cached_tokens": cached, "cache_write_tokens": written},
        }
        for event in normal(resp):
            if event["type"] == "response.output_item.done" and event["item"]["type"] == "reasoning":
                for summary in ["**Clarifying the task**\n\nFirst paragraph.", "Checking tests.\nSecond paragraph."]:
                    yield {"type": "response.reasoning_summary_part.added"}
                    for i in range(0, len(summary), 7):
                        yield {"type": "response.reasoning_summary_text.delta", "delta": summary[i:i + 7]}
                    yield {"type": "response.reasoning_summary_part.done"}
            yield event

    monkeypatch.setattr(fakes, "stream_events", stream)
    srv = FakeResponses([[say("complete")], [say("complete")]])
    work = tmp_path / "project"
    work.mkdir()
    try:
        for program, cmd in [("freehand", [sys.executable, "-m", "freehand"]),
                             ("coder", [os.environ["CODER_BIN"], "--allow-bash"])]:
            home = isolated_home if program == "freehand" else tmp_path / program
            home.mkdir()
            config = {"api_base": srv.url, "model": model, "session_titles": "off"}
            (home / "config.json").write_text(json.dumps(config))
            env = dict(os.environ, CODER_HOME=str(home), OPENAI_API_KEY="sk-test")
            if flat:
                # Freehand only accepts custom rates in a session's runtime config.
                # Seed both clients identically, then let each perform the first paid request.
                seed = """
import os
from pathlib import Path
from freehand import session
from freehand.runtime import auth
auth.home = lambda: Path(os.environ["CODER_HOME"])
session.create(Path.cwd(), interactive=False, overrides={
    "pricing_per_token": {"input": 1e-5, "cached_input": 1e-6, "output": 5e-5}
})
"""
                subprocess.run([sys.executable, "-c", seed], env=env, cwd=work, check=True, timeout=10)
                seeded, = (home / "sessions").iterdir()
                cmd.extend(["--resume", seeded.name])
            result = subprocess.run([*cmd, "-p", "test"], cwd=work, text=True, capture_output=True,
                                    env=env, timeout=15)
            assert result.returncode == 0, (program, result.stderr)
            assert result.stdout == "complete\n"
            assert "◇ Clarified the task" in result.stderr and "◇ Checked tests." in result.stderr, result.stderr
            assert "paragraph." not in result.stderr
            saved, = (home / "sessions").iterdir()
            meta = json.loads((saved / ".state/meta.json").read_text())
            assert meta["cache_write_tokens"] == written
            assert meta["cost_known"] and meta["cost_usd"] == pytest.approx(cost), (program, meta["cost_usd"])
        assert len(srv.requests) == 2 and all(request["stream"] for request in srv.requests)
    finally:
        srv.close()
