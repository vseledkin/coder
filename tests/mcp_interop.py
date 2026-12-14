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
