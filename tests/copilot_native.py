"""Drive both runners through the reference adapter and native SDK on loopback."""

import json
import os
from pathlib import Path
import subprocess
import sys


def serve():
    # The launcher runs in isolated mode with only the copied reference package.
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
    import copilot
    from freehand import copilot_bridge

    endpoint = os.environ["FIXTURE_ENDPOINT"]
    assert endpoint.startswith("http://127.0.0.1:")
    original = copilot_bridge.options

    def options():
        params = original()
        params["github"] = {"capi": {"enabled": False}, "fetch_managed_settings": False}
        params["inference"] = {"default_provider": "offline", "providers": [
            {"name": "offline", "type": "openai", "base_url": endpoint + "/v1", "wire_api": "completions"}]}
        params["working_directory"] = os.environ["HOME"]
        return params

    class OfflineClient(copilot.CopilotClient):
        def __init__(self, **kwargs):
            super().__init__(**kwargs, github={"use_logged_in_user": False})

        async def list_models(self):
            return []

    async def status(client):
        return {"authenticated": True, "login": "fixture"}

    # Simulate a managed setting arriving between inference and tool handoff.
    # The real adapter must recheck the policy before it releases the call.
    if os.environ.get("FIXTURE_MANAGED"):
        check_policy = copilot_bridge.check_policy
        checks = []

        def changed_policy(snapshot):
            checks.append(True)
            if len(checks) == 2:
                Path(os.environ["HOME"], "policy-change").touch()
                snapshot = {"failClosed": False, "managedKeys": ["somePolicy"]}
            check_policy(snapshot)

        copilot_bridge.check_policy = changed_policy

    copilot.CopilotClient = OfflineClient
    copilot_bridge.status = status
    copilot_bridge.options = options
    with Path(os.environ["HOME"], "started").open("a") as log:
        print(os.getpid(), file=log)
    copilot_bridge.main()


if __name__ == "__main__":
    serve()
else:
    import pytest
    import fakes
    from fake_providers import FakeChat

    @pytest.mark.parametrize("runner", ["freehand", "coder"])
    @pytest.mark.parametrize("managed", [False, True])
    def test_native_copilot_turns(tmp_path, isolated_home, runner, managed, monkeypatch):
        h = fakes.make_session(tmp_path, "https://api.githubcopilot.com", provider="copilot",
                               model="offline-model", max_turns=3, request_max_retries=0,
                               stream_max_retries=0, stream_idle_timeout_ms=30000)
        (h / "prompt.md").write_text("Follow the task exactly.")
        launcher = tmp_path / "adapter"
        launcher.write_text(f'#!/bin/sh\nexec "{sys.executable}" -I -u "{__file__}" 2>> "$HOME/adapter.log"\n')
        launcher.chmod(0o700)
        srv = FakeChat([{"content": "Writing.", "tool_calls": [
            ("bash", {"command": "printf hello > hello.txt && printf observed"})]},
            {"content": "Completed."}])
        try:
            monkeypatch.setenv("HOME", str(tmp_path))
            monkeypatch.setenv("CODER_HOME", str(isolated_home))
            for prefix in ("CODER", "FREEHAND"):
                monkeypatch.setenv(prefix + "_COPILOT_PYTHON", str(launcher))
            monkeypatch.setenv("COPILOT_CLI_EXTRACT_DIR", os.environ["FREEHAND_TEST_COPILOT_RUNTIME"])
            monkeypatch.setenv("FIXTURE_ENDPOINT", srv.url)
            if managed:
                monkeypatch.setenv("FIXTURE_MANAGED", "1")
            isolated_home.mkdir(exist_ok=True)
            (isolated_home / "copilot-status.json").write_text(json.dumps({"authenticated": True}))
            if runner == "freehand":
                done = fakes.run_runner(h, timeout=60)
            else:
                done = subprocess.run([os.environ["CODER_BIN"], "run-session", "--json", "--allow-bash", str(h)],
                                      text=True, capture_output=True, timeout=60)
            if managed:
                assert (tmp_path / "policy-change").exists()
                assert done.returncode != 0
                assert len(srv.requests) == 1
                assert not (tmp_path / "work/hello.txt").exists()
                assert not any(item.get("tool_calls") for item in fakes.transcript(h))
                return
            if done.returncode:
                logs = [p.read_text()[-1200:] for p in [h / "log/stderr.log", tmp_path / "adapter.log"] if p.exists()]
                pytest.fail(str([done.stderr, done.stdout[-500:], logs]))
            assert (tmp_path / "work/hello.txt").read_text() == "hello"
            assert len((tmp_path / "started").read_text().splitlines()) == 1
            assert len(srv.requests) == 2
            first, second = srv.requests
            assert first["messages"][0] == {"role": "system", "content": "Follow the task exactly."}
            assert "hello.txt" in first["messages"][1]["content"]
            assert [tool["function"]["name"] for tool in first["tools"]] == ["bash"]
            assert [m["role"] for m in second["messages"]] == ["system", "user", "assistant", "tool", "user"]
            assert second["messages"][-1]["content"].startswith("[harness] turn 1 | context 1,000 tokens")
            assert second["messages"][2]["tool_calls"][0]["id"] == "call_0_0"
            assert second["messages"][3]["tool_call_id"] == "call_0_0"
            assert "observed" in second["messages"][3]["content"]
            assert [item["content"] for item in fakes.transcript(h) if item["role"] == "assistant"] == ["Writing.", "Completed."]
            meta = fakes.meta(h)
            assert meta["auth"] == "copilot"
            assert (meta["model_calls"], meta["bash_calls"], meta["cached_tokens"]) == (2, 1, 1600)
        finally:
            srv.close()
