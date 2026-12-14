"""Exercise a native editor client in isolated projects with a loopback model."""

import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

import fakes
from mcp_interop import WORKER
import pytest


@pytest.mark.parametrize("agent", ["coder", "freehand"])
def test_neovim(agent, tmp_path):
    work = tmp_path / "project"
    work.mkdir()
    home = tmp_path / "state"
    home.mkdir()
    worker = tmp_path / "counter.py"
    worker.write_text(WORKER)
    cli = [os.environ["CODER_BIN"]] if agent == "coder" else [sys.executable, "-m", "freehand"]
    command = cli + (["acp", "--allow-bash"] if agent == "coder" else ["acp"])
    mcp = shlex.join([*cli, "mcp", "call", "counter", "increment", '{"delta":7}'])
    srv = fakes.FakeResponses([
        [fakes.call("bash", 1, command="printf 'written by agent\\n' > note.txt && " + mcp)],
        [fakes.say("Saved note.")],
        [fakes.call("bash", 2, command="printf ready-to-stop; sleep 20; touch should-not-exist")],
        [fakes.say("Resumed.")],
    ])
    (home / "config.json").write_text(json.dumps({"model": "local", "auth": "none",
        "api_base": srv.url, "session_titles": "off"}))
    env = dict(os.environ, CODER_HOME=str(home), FREEHAND_HOME=str(home), HOME=str(tmp_path),
               AGENT_COMMAND=json.dumps(command), PYTHON=sys.executable,
               COUNTER=str(worker))

    try:
        result = subprocess.run([os.environ["NVIM_BIN"], "--headless", "-u", "NONE", "-i", "NONE",
                                 "-n", "-l", str(Path(__file__).with_suffix(".lua").resolve())],
                                cwd=work, env=env, text=True, capture_output=True, timeout=40)
        if result.returncode:
            for path in home.glob("sessions/*/.state/meta.json"):
                meta = json.loads(path.read_text())
                print({k: v for k, v in meta.items() if "status" in k or "finish" in k})
            pytest.fail(result.stderr[-1400:])
        assert len(srv.requests) == 4
        assert "from-neovim" in json.dumps(srv.requests[1]["input"])
        assert "Saved note." in json.dumps(srv.requests[3]["input"])
        assert not (work / "should-not-exist").exists()
    finally:
        srv.close()
