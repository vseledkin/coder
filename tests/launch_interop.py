"""Compare implicit print continuations on the actual command lines."""

import json
import os
import subprocess
import sys

import pytest
from fakes import FakeResponses, say


@pytest.mark.parametrize("flag", ["-c", "--resume"])
def test_print_continuation(tmp_path, flag):
    srv = FakeResponses([[say("first answer")], [say("second answer")]] * 2)
    try:
        for name, command in [("freehand", [sys.executable, "-m", "freehand"]),
                              ("coder", [os.environ["CODER_BIN"], "--allow-bash"])]:
            home = tmp_path / name
            home.mkdir()
            (home / "config.json").write_text(json.dumps({"api_base": srv.url, "session_titles": "off"}))
            env = dict(os.environ, FREEHAND_HOME=str(home), CODER_HOME=str(home), OPENAI_API_KEY="sk-test")

            def run(*args, stdin=""):
                return subprocess.run([*command, *args], cwd=tmp_path, text=True, capture_output=True,
                                      input=stdin, env=env, timeout=15)

            first = run(flag, "-p", "first")
            assert first.returncode == 0 and first.stdout == "first answer\n", (name, first)
            assert "No earlier session in this directory" in first.stderr
            saved, = (home / "sessions").iterdir()
            second = run(flag, "--api-key-env", "UNSET", "--provider", "anthropic",
                         "--api-base", "http://127.0.0.1:1", "-p", " - ", stdin="second question\n")
            assert second.returncode == 0 and second.stdout == "second answer\n", (name, second)
            assert "Ignored for a resumed session: --provider, --api-base, --api-key-env." in second.stderr
            request = json.dumps(srv.requests[-1]["input"])
            assert "first answer" in request and "second question" in request, (name, request)

            def snapshot():
                return {path: path.read_bytes() for path in saved.rglob("*.json")}

            before = snapshot()
            assert saved / "transcript.json" in before
            assert run("--resume", "missing-prefix", "-p", "fail").returncode == 2
            assert run(flag, "-p", " - ", stdin="  \n").returncode == 2
            assert snapshot() == before
            assert list((home / "sessions").iterdir()) == [saved]
        assert len(srv.requests) == 4
    finally:
        srv.close()
