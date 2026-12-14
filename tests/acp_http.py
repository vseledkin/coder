"""Exercise Freehand's ACP MCP fixtures through both real editor processes."""

import json
import os
import shlex
import time

import pytest

from fakes import FakeResponses, call, say
from freehand import mcp, session
from test_acp import Peer, configure
from test_acp_mcp import http_server, remote
from test_coder import Peer as CoderPeer


@pytest.fixture(params=[Peer, CoderPeer], ids=["freehand", "coder"])
def editor(request, monkeypatch):
    monkeypatch.setenv("LITERAL", "must-not-expand")
    binary = shlex.quote(os.environ["CODER_BIN"]) if request.param is CoderPeer else session.own_command()
    provider = FakeResponses([[call("bash", 1, command=f"{binary} mcp call host echo '{{}}'")],
                              [say("continued")]])
    configure(provider)
    peer = request.param()
    try:
        peer.initialize()
        yield peer, provider
    finally:
        peer.close()
        provider.close()


def test_private_http_sessions_rebind_and_keep_headers_private(editor, tmp_path):
    peer, provider = editor
    saved = session.settings_path().read_bytes()
    with http_server("first") as (a, left, _, key1), http_server("second") as (b, right, _, key2):
        one = session.sessions_dir() / peer.new(tmp_path, [a])
        two = session.sessions_dir() / peer.new(tmp_path, [b])
        for folder, label in [(one, "first"), (two, "second"), (one, "first")]:
            with remote(folder) as client:
                assert client.tools()[0]["name"] == "echo"
                assert mcp.result_text(client.call("echo", {})) == label
        for records, label in [(left, "first"), (right, "second")]:
            assert sum(msg["method"] == "initialize" for msg, _ in records) == 1
            headers = {k.lower(): v for k, v in records[-1][1].items()}
            assert headers["mcp-session-id"] == label
            assert headers["mcp-protocol-version"] == "2025-03-26"
        peer.request("session/load", {"cwd": str(tmp_path), "sessionId": one.name, "mcpServers": [b]})
        assert mcp.result_text(remote(one).call("echo", {})) == "second"
        assert sum(msg["method"] == "initialize" for msg, _ in right) == 2
        for folder in (one, two):
            for path in folder.rglob("*"):
                if path.is_file():
                    data = path.read_bytes()
                    assert key1.encode() not in data and key2.encode() not in data
        assert session.settings_path().read_bytes() == saved and not provider.requests


def test_private_http_errors_are_redacted(editor, tmp_path):
    peer, _ = editor
    with http_server("bad", fail=True) as (spec, _, _, secret):
        directory = session.sessions_dir() / peer.new(tmp_path, [spec])
        with pytest.raises(mcp.McpError) as failure:
            remote(directory).call("echo", {})
        assert secret not in str(failure.value)
        assert secret not in json.dumps(peer.seen)


def test_private_http_cancel_and_continue(editor, tmp_path):
    peer, _ = editor
    with http_server("blocked", slow=True) as (spec, _, entered, _):
        sid = peer.new(tmp_path, [spec])
        pending = peer.prompt(sid, "call the tool")
        assert entered.wait(6)
        start = time.monotonic()
        peer.send("session/cancel", {"sessionId": sid}, notification=True)
        assert peer.response(pending)["result"]["stopReason"] == "cancelled"
        assert time.monotonic() - start < 4
        assert peer.response(peer.prompt(sid, "continue"))["result"]["stopReason"] == "end_turn"


def test_private_server_validation_is_redacted(editor, tmp_path):
    peer, provider = editor
    stdio = {"name": "host", "command": "fixture", "args": [], "env": []}
    http = {"name": "host", "type": "http", "url": "http://localhost", "headers": []}
    for servers in [
        [{**stdio, "name": "bad name"}], [stdio, stdio],
        [{**http, "type": "sse"}], [{**http, "url": "file:///private-value"}],
        [{**http, "url": "http://user:private-value@localhost"}],
        [{**stdio, "args": [7]}], [{**stdio, "env": [{"name": "x=y", "value": "private-value"}]}],
        [{**http, "headers": [{"name": "Authorization", "value": "private-value\r\nBad: value"}]}],
        [{**http, "headers": [{"name": "bad header", "value": "private-value"}]}],
    ]:
        response = peer.response(peer.send("session/new", {"cwd": str(tmp_path), "mcpServers": servers}))
        assert response["error"]["code"] == -32602
        assert "private-value" not in json.dumps(response)
    assert not provider.requests
