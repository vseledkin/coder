"""Compare implicit print continuations on the actual command lines."""

import json
import os
import subprocess
import sys

import pytest
from fakes import FakeResponses, say


@pytest.mark.parametrize("flag", ["-c", "--resume"])
def test_print_continuation(tmp_path, isolated_home, flag):
    srv = FakeResponses([[say("first answer")], [say("second answer")]] * 2)
    try:
        for name, command in [("freehand", [sys.executable, "-m", "freehand"]),
                              ("coder", [os.environ["CODER_BIN"], "--allow-bash"])]:
            home = isolated_home if name == "freehand" else tmp_path / name
            home.mkdir()
            (home / "config.json").write_text(json.dumps({"api_base": srv.url, "session_titles": "off"}))
            env = dict(os.environ, CODER_HOME=str(home), OPENAI_API_KEY="sk-test")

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


@pytest.mark.parametrize("flags,expected", [
    (["--model", "gpt-6-astra"], ("gpt-6-astra", "high")),
    (["--effort", "low"], ("gpt-6.3-astra", "low")),
    (["--model", "gpt-6-astra", "--effort", "low"], ("gpt-6-astra", "low")),
])
def test_resumed_flags_apply_to_one_run(tmp_path, isolated_home, flags, expected):
    defaults = ("gpt-6.3-astra", "high")
    srv = FakeResponses([[say("done")] for _ in range(6)])
    try:
        for name, command in [("freehand", [sys.executable, "-m", "freehand"]),
                              ("coder", [os.environ["CODER_BIN"], "--allow-bash"])]:
            home = isolated_home if name == "freehand" else tmp_path / name
            home.mkdir()
            cfg = {"api_base": srv.url, "model": defaults[0], "reasoning_effort": defaults[1],
                   "session_titles": "off"}
            (home / "config.json").write_text(json.dumps(cfg))
            env = dict(os.environ, CODER_HOME=str(home), OPENAI_API_KEY="sk-test")
            routes = []
            for args in [[], ["-c", *flags], ["--resume"]]:
                task = f"step {len(routes)}"
                result = subprocess.run([*command, *args, "-p", task], cwd=tmp_path, env=env, text=True,
                                        capture_output=True, timeout=15)
                assert result.returncode == 0 and result.stdout == "done\n", (name, result)
                req = srv.requests[-1]
                routes.append((req["model"], req["reasoning"]["effort"]))
            assert routes == [defaults, expected, defaults], (name, routes)
            assert "step 1" in json.dumps(srv.requests[-1]["input"])
            saved, = (home / "sessions").iterdir()
            for folder in [home, saved]:
                config = json.loads((folder / "config.json").read_text())
                assert (config["model"], config["reasoning_effort"]) == defaults, (name, folder)
        assert len(srv.requests) == 6
    finally:
        srv.close()


@pytest.mark.parametrize("trusted", [False, True])
def test_skills_without_an_instruction_file(tmp_path, isolated_home, trusted):
    work = tmp_path / "work"
    skill = work / ".agents" / "skills" / "internal"
    skill.mkdir(parents=True)
    (skill / "SKILL.md").write_text("---\nname: internal\ndescription: private fixture\n---\n")
    srv = FakeResponses([[say("done")], [say("done")]])
    try:
        for name, command in [("freehand", [sys.executable, "-m", "freehand"]),
                              ("coder", [os.environ["CODER_BIN"], "--allow-bash"])]:
            home = isolated_home if name == "freehand" else tmp_path / name
            home.mkdir()
            cfg = {"api_base": srv.url, "session_titles": "off",
                   "projects": {str(work.resolve()): "trusted" if trusted else "untrusted"}}
            (home / "config.json").write_text(json.dumps(cfg))
            env = dict(os.environ, CODER_HOME=str(home), OPENAI_API_KEY="sk-test")
            listing = subprocess.run([*command, "skills"], cwd=work, env=env, capture_output=True,
                                     check=True, text=True, timeout=15)
            assert ("private fixture" in listing.stdout) == trusted
            assert ("own skills are left out" in listing.stdout) != trusted
            run = subprocess.run([*command, "-p", "hello"], cwd=work, env=env, capture_output=True,
                                 check=True, text=True, timeout=15)
            assert ("project skills are left out" in run.stderr) != trusted
            assert ("private fixture" in json.dumps(srv.requests[-1]["input"])) == trusted
        assert len(srv.requests) == 2
    finally:
        srv.close()


@pytest.mark.parametrize("scenario", ["quoted", "resume", "budget"])
def test_retry_preferences_apply_at_creation(tmp_path, isolated_home, scenario):
    from http.server import BaseHTTPRequestHandler
    from test_runtime import serve
    from fakes import send_json

    class Script(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers["Content-Length"]))
            hits.append(self.path)
            if len(hits) == (2 if scenario == "resume" else 1):
                send_json(self, 503, {"error": {"message": "busy"}})
            else:
                send_json(self, 200, {"status": "completed", "output": [say("done")]})

    server, url = serve(Script)
    try:
        for name, command in [("freehand", [sys.executable, "-m", "freehand"]),
                              ("coder", [os.environ["CODER_BIN"], "--allow-bash"])]:
            home = isolated_home if name == "freehand" else tmp_path / name
            home.mkdir()
            cfg = home / "config.json"
            env = dict(os.environ, CODER_HOME=str(home), OPENAI_API_KEY="fixture")
            hits = []

            def run(*flags):
                return subprocess.run([*command, *flags, "--json", "-p", "hello"], cwd=tmp_path,
                                      env=env, text=True, capture_output=True, timeout=12)

            settings = {"api_base": url, "session_titles": "off", "stream": False}
            if scenario == "resume":
                cfg.write_text(json.dumps(settings))
                assert run().returncode == 0
                settings.update(request_max_retries=0)
            elif scenario == "quoted":
                settings.update(request_max_retries=" 0 ")
            else:
                settings.update(retry_budget_s=" 0.0 ")
            cfg.write_text(json.dumps(settings))
            result = run("-c") if scenario == "resume" else run()
            assert result.returncode == (0 if scenario == "resume" else 1), (name, result)
            assert len(hits) == (3 if scenario == "resume" else 1), (name, hits)
    finally:
        server.shutdown()
        server.server_close()
