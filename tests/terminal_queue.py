"""Compare queued inputs through real terminal jobs and local provider requests."""
import base64
import hashlib
import json
import threading
import time
from http.server import BaseHTTPRequestHandler, HTTPServer

import pytest

from fake_ws import GUID, _frame, _read_frame
from fakes import FakeResponses, call, say, stream_events
from freehand import session
from pty_driver import Pty, environment


def start(tmp_path, isolated_home, work, url, live, limit=None):
    session.set_trust(work, True)
    session.save_setting("session_titles", "off")
    session.save_setting("api_base", url)
    args = []
    if live or limit is not None:
        overrides = {"mid_turn_steering": live}
        if limit is not None:
            overrides["max_turns"] = limit
        saved = session.create(work, interactive=True, overrides=overrides)
        args = ["--resume", saved.name]
    term = Pty(args, work, environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test"))
    try:
        term.wait_for("Ask anything", 8)
        term.send("begin\r")
        return term
    except BaseException:
        term.close()
        raise


def finish(term, after=None):
    # A differential terminal redraw can reuse spaces already on screen.
    deadline = time.monotonic() + 10
    while "Workedfor" not in "".join((term.text.partition(after)[2] if after else term.text).split()):
        assert time.monotonic() < deadline, term.text[-1200:]
        time.sleep(0.05)
    term.send("\x04")
    assert term.wait_exit(6) == 0


@pytest.mark.parametrize("scenario", ["file", "withdraw"])
def test_pending_input(tmp_path, isolated_home, scenario):
    work = tmp_path / "work"
    work.mkdir()
    holding, release = threading.Event(), threading.Event()

    def held(_):
        holding.set()
        release.wait(15)
        return [call("bash", 1, command="printf tool-result", description="Report tool result")]

    server = FakeResponses([held, [say("completed followup")]])
    try:
        term = start(tmp_path, isolated_home, work, server.url, False)
        try:
            assert holding.wait(8)
            term.send("discuss future.png\r")
            term.wait_for("↳", 6)
            if scenario == "file":
                # A file appearing after Enter must not change a submitted request.
                (work / "future.png").write_bytes(base64.b64decode(
                    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNk+A8AAQUBAScY42YAAAAASUVORK5CYII="))
            else:
                term.send("!printf shared-output\r")
                term.wait_for("at its next step", 6)
                term.send("\x1b[A\x05 amended\r")
                term.wait_for("amended", 6)
            release.set()
            finish(term)
            assert len(server.requests) == 2
            items = server.requests[1]["input"]
            users = [item["content"] for item in items if item.get("role") == "user"]
            assert not any(p["type"] == "input_image" for parts in users for p in parts)
            expected = ["discuss future.png"]
            if scenario == "withdraw":
                expected = ["I ran this command myself:\n$ printf shared-output\nshared-output\n[exit 0]",
                            "discuss future.png amended"]
            assert [parts[0]["text"] for parts in users[1:]] == expected
        finally:
            term.close()
    finally:
        release.set()
        server.close()


@pytest.mark.parametrize("limit", [1, 2])
def test_after_answer(tmp_path, isolated_home, limit):
    """A completed answer gives all waiting messages one new checkpoint and budget."""
    work = tmp_path / "work"
    work.mkdir()
    holding, release = threading.Event(), threading.Event()

    def held(_):
        holding.set()
        release.wait(15)
        return [say("originalanswer")]

    script = [held]
    if limit == 2:
        script.append([call("bash", 1, command="printf freshbudget", description="Test budget")])
    server = FakeResponses([*script, [say("completedbatch")]])
    try:
        term = start(tmp_path, isolated_home, work, server.url, False, limit)
        try:
            assert holding.wait(8), term.text[-500:]
            term.send("firstnote\rsecondnote\r")
            term.wait_for("secondnote", 6)
            release.set()
            term.wait_for("completedbatch", 8)
            finish(term, "completedbatch")
            assert len(server.requests) == len(script) + 1
            for request in server.requests[1:]:
                users = [item["content"][0]["text"] for item in request["input"] if item.get("role") == "user"]
                assert users[1:] == ["firstnote\n\nsecondnote"]
            messages, = (isolated_home / "sessions").glob("*/messages.json")
            assert [m["text"] for m in json.loads(messages.read_text())] == ["begin", "firstnote\n\nsecondnote"]
        finally:
            term.close()
    finally:
        release.set()
        server.close()


def test_multiple_live_messages(tmp_path, isolated_home):
    """The server waits for the whole batch before acknowledging any message."""
    work = tmp_path / "work"
    work.mkdir()
    commands = isolated_home / "commands"
    commands.mkdir(parents=True, exist_ok=True)
    (commands / "inspect.md").write_text("Inspect $ARGUMENTS")
    holding, done = threading.Event(), threading.Event()
    messages, errors = [], []

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_GET(self):
            self.close_connection = True
            try:
                self.connection.settimeout(6)
                key = self.headers["Sec-WebSocket-Key"] + GUID
                self.send_response(101)
                self.send_header("Upgrade", "websocket")
                self.send_header("Connection", "Upgrade")
                self.send_header("Sec-WebSocket-Accept", base64.b64encode(
                    hashlib.sha1(key.encode()).digest()).decode())
                self.end_headers()
                assert json.loads(_read_frame(self.rfile)[1])["type"] == "response.create"

                def events(name):
                    return list(stream_events({"id": name, "model": "fake", "status": "completed",
                                               "output": [say(name)], "usage": {}}))

                initial = events("initial")
                for event in initial[:-1]:
                    self.wfile.write(_frame(event))
                holding.set()
                for _ in range(3):
                    messages.append(json.loads(_read_frame(self.rfile)[1]))
                for _ in messages:
                    self.wfile.write(_frame({"type": "response.steer.accepted"}))
                self.wfile.write(_frame(initial[-1]))
                for event in events("continuation"):
                    self.wfile.write(_frame(event))
            except Exception as error:
                errors.append(repr(error))
            finally:
                done.set()

    with HTTPServer(("127.0.0.1", 0), Handler) as server:
        server.timeout = 10
        worker = threading.Thread(target=server.handle_request, daemon=True)
        worker.start()
        term = start(tmp_path, isolated_home, work, f"http://127.0.0.1:{server.server_port}", True)
        try:
            assert holding.wait(8), (errors, term.text[-800:])
            term.send("same\rsame\r/inspect this\r")
            assert done.wait(8)
            assert not errors, (errors, messages)
            assert messages == [{"type": "response.steer", "previous_response_id": "initial", "input": text}
                                for text in ["same", "same", "Inspect this"]]
            finish(term)
        finally:
            term.close()
            worker.join(8)
