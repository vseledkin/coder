"""Alternate the two real CLIs against a single stateful MCP process."""
import json
import os
import stat
import subprocess
import sys
from pathlib import Path

import pytest

from freehand import mcp


WORKER = '''
import json, os, sys
count = 0
for line in sys.stdin:
    message = json.loads(line)
    if "id" not in message:
        continue
    if message["method"] == "initialize":
        result = {"protocolVersion": "2025-06-18"}
    elif message["method"] == "tools/list":
        if "params" in message:
            assert message["params"] == {"cursor":"page2"}
            result = {"tools":[{"name":"increment"}]}
        else:
            result = {"tools":[{"name":"info"}],"nextCursor":"page2"}
    elif message["method"] == "tools/call":
        count += message["params"]["arguments"]["delta"]
        info = [os.getpid(), count, os.getcwd(), os.environ["TAG"]]
        result = {"content":[{"type":"text", "text":json.dumps(info)}]}
    print(json.dumps({"jsonrpc":"2.0","id":message["id"],"result":result}), flush=True)
'''


@pytest.mark.parametrize("coder_first", [True, False])
def test_the_other_cli_keeps_the_same_worker_and_working_directory(isolated_home, tmp_path, coder_first):
    worker = tmp_path / "worker.py"
    worker.write_text(WORKER)
    cwd = tmp_path / "café-🎄"
    cwd.mkdir()
    spec = {"command": sys.executable, "args": [str(worker)], "cwd": str(cwd),
            "env": {"TAG": "é-test", "A": "x"}, "persistent": True}
    isolated_home.mkdir(mode=0o700)
    (isolated_home / "config.json").write_text(json.dumps({"mcp_servers": {"counter": spec}}))
    address = mcp._socket_path("counter", spec)
    assert address.parent == isolated_home / "mcp"
    coder = [os.environ["CODER_BIN"]]
    reference = [sys.executable, "-m", "freehand"]
    first, second = (coder, reference) if coder_first else (reference, coder)

    def run(command, *args):
        result = subprocess.run([*command, "mcp", *args], cwd=tmp_path, timeout=10,
                                env=dict(os.environ, CODER_HOME=str(isolated_home)),
                                capture_output=True, text=True)
        assert result.returncode == 0, result.stderr
        return json.loads(result.stdout)

    try:
        pid, count, folder, tag = run(first, "call", "counter", "increment", '{"delta": 2}')
        assert (count, Path(folder).resolve(), tag) == (2, cwd.resolve(), "é-test")
        assert stat.S_IMODE(address.stat().st_mode) == 0o600
        assert run(second, "tools", "counter", "--json") == [{"name": "info"}, {"name": "increment"}]
        assert run(second, "call", "counter", "increment", '{"delta": 3}') == [pid, 5, folder, tag]
        assert run(first, "call", "counter", "increment", '{"delta": 4}') == [pid, 9, folder, tag]
    finally:
        if address.exists():
            assert mcp._sock_call(address, {"op": "stop"}, timeout=2.0) == {"ok": True}
    assert not address.exists()


def test_url_takes_precedence_over_stale_stdio_settings(isolated_home, tmp_path):
    """A mixed legacy registration must use the same transport its listing describes."""
    from http.server import BaseHTTPRequestHandler, HTTPServer
    from threading import Thread

    methods = []

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
            methods.append(body["method"])
            if "id" not in body:
                self.send_response(202)
                self.end_headers()
                return
            result = ({"protocolVersion": "2025-06-18"} if body["method"] == "initialize"
                      else {"content": [{"type": "text", "text": "from HTTP"}]})
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.end_headers()
            reply = {"jsonrpc": "2.0", "id": body["id"], "result": result}
            self.wfile.write(f"data: {json.dumps(reply)}\n\n".encode())

    isolated_home.mkdir(mode=0o700)
    with HTTPServer(("127.0.0.1", 0), Handler) as server:
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        spec = {"url": f"http://127.0.0.1:{server.server_port}/mcp", "persistent": True,
                "command": "/bin/sh", "args": ["-c", "echo used > stale-command"]}
        (isolated_home / "config.json").write_text(json.dumps({"mcp_servers": {"mixed": spec}}))
        try:
            for command in ([sys.executable, "-m", "freehand"], [os.environ["CODER_BIN"]]):
                result = subprocess.run([*command, "mcp", "call", "mixed", "echo", "--timeout", "3"],
                                        cwd=tmp_path, timeout=8, capture_output=True, text=True,
                                        env=dict(os.environ, CODER_HOME=str(isolated_home)))
                assert not (tmp_path / "stale-command").exists()
                assert result.returncode == 0, result.stderr
                assert result.stdout.strip() == "from HTTP"
        finally:
            server.shutdown()
            thread.join()
    assert methods == ["initialize", "notifications/initialized", "tools/call"] * 2


def test_stdio_eof_allows_a_healthy_server_to_finish_its_work(isolated_home, tmp_path):
    """A successful one-shot call gives the process a chance to flush its state."""
    isolated_home.mkdir(mode=0o700)
    worker = tmp_path / "finish.py"
    worker.write_text(WORKER + """
import time
from pathlib import Path
time.sleep(0.03)
Path("saved").write_text(str(count))
""")
    spec = {"command": sys.executable, "args": [str(worker)], "env": {"TAG": "local"}}
    (isolated_home / "config.json").write_text(json.dumps({"mcp_servers": {"counter": spec}}))
    for step, command in enumerate(([sys.executable, "-m", "freehand"], [os.environ["CODER_BIN"]]), 1):
        result = subprocess.run([*command, "mcp", "call", "counter", "increment", json.dumps({"delta": step})],
                                cwd=tmp_path, timeout=8, capture_output=True, text=True,
                                env=dict(os.environ, CODER_HOME=str(isolated_home)))
        assert result.returncode == 0, result.stderr
        assert json.loads(result.stdout)[1] == step
        assert (tmp_path / "saved").read_text() == str(step)
