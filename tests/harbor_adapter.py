"""Exercise Harbor setup and the native task runner with a local loopback provider."""

import asyncio
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
from types import SimpleNamespace
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from coder_harbor import AgentContext, CoderAgent


class LocalEnvironment:
    """Run the same shell commands in a fresh tree with an isolated home."""

    def __init__(self, root):
        self.root = root

    async def exec(self, command, *, cwd=None, env=None):
        result = await asyncio.to_thread(
            subprocess.run, ["/bin/sh", "-c", command], cwd=cwd or self.root,
            env={"PATH": "/usr/bin:/bin", "HOME": str(self.root), **(env or {})},
            capture_output=True, text=True, timeout=12,
        )
        return SimpleNamespace(return_code=result.returncode, stdout=result.stdout, stderr=result.stderr)

    async def upload_file(self, source, destination):
        assert Path(destination).resolve().is_relative_to(self.root)
        shutil.copyfile(source, destination)
        # The uploaded files may be owned by another user in a real container.
        Path(destination).chmod(0o444)

    async def download_dir(self, source, destination):
        shutil.copytree(source, destination)


class Provider(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        self.server.calls.append((self.path, self.headers.get("Authorization"), body))
        if self.server.failure:
            self.send_error(400, "fixture error")
            return
        item = {"type": "function_call", "name": "bash", "call_id": "one",
                "arguments": json.dumps({"command": "printf done > answer.txt"})}
        if len(self.server.calls) > 1:
            item = {"type": "message", "role": "assistant",
                    "content": [{"type": "output_text", "text": "Done"}]}
        payload = json.dumps({"status": "completed", "output": [item],
                              "usage": {"input_tokens": 100, "output_tokens": 20}}).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)


class HarborAdapter(unittest.TestCase):
    def test_protocol_options(self):
        with tempfile.TemporaryDirectory() as tmp:
            for protocol, provider in [
                ("openai_chat_completions", "openai-chat"),
                ("anthropic_messages", "anthropic"),
                ("openai_responses", "openai-responses"),
            ]:
                agent = CoderAgent(Path(tmp), model_api_format=protocol, model_name="openai/example")
                self.assertEqual(agent._config()["provider"], provider)
                self.assertEqual(agent._config()["model"], "example")
            with self.assertRaises(ValueError):
                CoderAgent(Path(tmp), provider="openai-chat", model_api_format="anthropic_messages")
            with self.assertRaises(ValueError):
                CoderAgent(Path(tmp), model_api_format="unknown")

    def test_staged_task_and_stops(self):
        with HTTPServer(("127.0.0.1", 0), Provider) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                for status, options in [
                    ("done", {}),
                    ("stopped_max_turns", {"max_turns": "1"}),
                    ("stopped_max_cost", {"max_cost_usd": "0.001"}),
                    ("error", {}),
                ]:
                    with self.subTest(status=status), tempfile.TemporaryDirectory() as tmp:
                        server.calls = []
                        server.failure = status == "error"
                        asyncio.run(self.trial(Path(tmp).resolve(), server, status, options))
            finally:
                server.shutdown()
                thread.join()

    async def trial(self, root, server, status, options):
        workspace = root / "task files"
        workspace.mkdir()
        (root / "blocked").write_text("not a directory")
        agent = CoderAgent(
            root / "agent", binary=os.environ.get("CODER_TEST_BINARY", ROOT / "target/release/coder"),
            session_root="blocked" if server.failure else "trial's state", workdir=workspace.name,
            model_name="namespace/model", skip_model_parsing=True, model_api_format="openai_responses",
            base_url=f"http://127.0.0.1:{server.server_port}/tag/v1",
            model_api_key_name="FIXTURE_KEY", extra_env={"FIXTURE_KEY": "loopback"},
            request_max_retries=0, **options,
        )
        env = LocalEnvironment(root)
        await agent.setup(env)
        self.assertEqual(Path(agent.root).parent, root / (".coder" if server.failure else "trial's state"))
        context = AgentContext()
        if server.failure:
            with self.assertRaisesRegex(RuntimeError, "Coder exited"):
                await agent.run("test task", env, context)
        else:
            await agent.run("test task", env, context)
            self.assertEqual((workspace / "answer.txt").read_text(), "done")
            self.assertEqual(context.n_input_tokens, 100 * len(server.calls))
            self.assertAlmostEqual(context.cost_usd, 0.002 * len(server.calls))
        self.assertEqual(len(server.calls), 2 if status == "done" else 1)
        path, auth, body = server.calls[0]
        self.assertEqual(path, "/tag/v1/responses")
        self.assertEqual(auth, "Bearer loopback")
        self.assertEqual(body["model"], "namespace/model")
        self.assertFalse(body["stream"])
        self.assertNotIn("prompt_cache_key", body)
        self.assertEqual(context.metadata["status"], status)
        logs = root / "agent/harness"
        task = logs / "sessions/harbor"
        self.assertEqual((task / "task.md").read_text(), body["input"][0]["content"][0]["text"])
        self.assertIn(str(workspace), (task / "task.md").read_text())
        self.assertIn("{transcript_path}", (task / "prompt.md").read_text())
        self.assertIn(f"{agent.root}/home/sessions/harbor/transcript.json", body["instructions"])
        self.assertNotIn("loopback", (task / "config.json").read_text())
        self.assertTrue((task / "transcript.json").is_file())
        self.assertTrue((task / "log/harness.log").is_file())
        self.assertTrue((task / "log/result.md").is_file())
        self.assertTrue((logs / "stderr.log").is_file())
        events = (logs / "events.jsonl").read_text().splitlines()
        self.assertEqual(json.loads(events[-1])["status"], status)


if __name__ == "__main__":
    unittest.main()
