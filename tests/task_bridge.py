"""Exercise Coder in place of the standalone Python runner in upstream tests."""

import json
import os
import subprocess
import sys
import threading
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

import fakes
import pytest

VERSION = subprocess.check_output([os.environ["CODER_BIN"], "--version"], text=True).split()[1]
_runs = 0


@pytest.fixture(autouse=True)
def verify_execution():
    """A selected comparison must actually invoke the runner for this case."""
    before = _runs
    yield
    assert _runs > before, "this case never ran Coder"


def plan_fixture():
    # A subprocess cannot see monkeypatches to the Python token method.
    fakes.signed_in_store(Path(os.environ["FREEHAND_HOME"]), access="fixture-plan-token")


def login(*args):
    global _runs
    result = subprocess.run([os.environ["CODER_BIN"], "login", *args], stdin=subprocess.DEVNULL,
                            env=dict(os.environ, CODER_HOME=os.environ["FREEHAND_HOME"]),
                            capture_output=True, text=True, timeout=10)
    _runs += 1
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    return result.returncode


def vertex_fixture(tmp_path, monkeypatch, request, provider, tokens):
    """Exchange local workload credentials in the real Google SDK across the process boundary."""
    asked = []

    class Exchange(BaseHTTPRequestHandler):
        def do_POST(self):
            body = self.rfile.read(int(self.headers["Content-Length"]))
            if self.path != "/token" or b"cloud-platform" not in body or len(asked) >= len(tokens):
                self.send_error(400)
                return
            # The fixture rejects its first Gemini request. Observe whether
            # that request actually arrived before each token exchange.
            token = tokens[len(asked)]
            asked.append(bool(provider.requests))
            fakes.send_json(self, 200, {"access_token": token, "token_type": "Bearer", "expires_in": 3600,
                                        "issued_token_type": "urn:ietf:params:oauth:token-type:access_token"})

    server = HTTPServer(("127.0.0.1", 0), Exchange)
    request.addfinalizer(server.server_close)
    threading.Thread(target=server.serve_forever, args=(0.02,), daemon=True).start()
    request.addfinalizer(server.shutdown)
    subject, creds = tmp_path / "subject", tmp_path / "adc.json"
    subject.write_text("fixture")
    creds.write_text(json.dumps({
        "type": "external_account",
        "audience": "//iam.googleapis.com/projects/1/locations/global/workloadIdentityPools/pool/providers/test",
        "subject_token_type": "urn:ietf:params:oauth:token-type:jwt",
        "token_url": f"http://127.0.0.1:{server.server_port}/token",
        "credential_source": {"file": str(subject)}
    }))
    monkeypatch.setenv("GOOGLE_APPLICATION_CREDENTIALS", str(creds))
    return asked


def run_runner(directory, *args):
    global _runs
    result = subprocess.run(
        [os.environ["CODER_BIN"], "run-session", "--allow-bash", "--json", str(directory), *args],
        timeout=25, env=dict(os.environ, CODER_HOME=os.environ["FREEHAND_HOME"]),
        capture_output=True, text=True)
    _runs += 1
    sys.stderr.write(result.stderr)
    return result


class Agent:
    def __init__(self, directory):
        self.directory = directory
        self.observer = None

    @property
    def meta(self):
        return fakes.meta(self.directory)

    def start(self):
        # Some tests construct an existing session with Python's persistence API.
        # Inference, including the very first request, always runs in the binary.
        self.seed = fakes.load_runtime(self.directory).Agent(self.directory)
        self.seed.start()
        self.items = self.seed.items
        self.provider = self.seed.provider

    def save_transcript(self):
        self.seed.items = self.items
        self.seed.save_transcript()

    def save_meta(self):
        self.seed.save_meta()

    def run(self):
        result = run_runner(self.directory)
        if self.observer is not None:
            # Feed the upstream retry renderer every delta, including those
            # from failed attempts. Only the renderer can retract a partial reply.
            for event in map(json.loads, result.stdout.splitlines()):
                kind = event["type"]
                if kind in ("model_call", "retry", "transport_fallback"):
                    self.observer(kind, event)
                elif kind == "text":
                    self.observer("stream", {"event": "response.output_text.delta", "data": event})
        return result.returncode

    def submit(self, text):
        result = run_runner(self.directory, "--message", text)
        last = json.loads(result.stdout.splitlines()[-1])
        assert last["type"] == "result", result.stderr
        return last["status"], last["summary"]
