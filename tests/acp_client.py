"""Run an independent, schema-validating ACP client against both stdio agents."""

import asyncio
import fcntl
import json
import os
import sys
from contextlib import asynccontextmanager

import acp
from acp.schema import ImageContentBlock, TextContentBlock
import pytest

import fakes
from freehand import session

PNG = "iVBORw0KGgo="


class Editor:
    def __init__(self):
        self.events = []

    async def session_update(self, session_id, update, **kwargs):
        self.events.append((session_id, update.model_dump(by_alias=True, exclude_none=True)))

    def updates(self, sid, kind):
        return [u for s, u in self.events if s == sid and u["sessionUpdate"] == kind]

    def messages(self, sid, kind="agent_message_chunk"):
        return "".join(u["content"].get("text", "") for u in self.updates(sid, kind))

    def tools(self, sid):
        starts = self.updates(sid, "tool_call")
        ids = [u["toolCallId"] for u in starts]
        assert len(set(ids)) == len(ids) == 2, ids
        ends = [u for u in self.updates(sid, "tool_call_update") if u["status"] != "in_progress"]
        assert [u["toolCallId"] for u in ends] == ids
        assert [u["status"] for u in ends] == ["completed", "failed"]
        for label, result in zip(("first", "second"), ends):
            assert label == result["content"][0]["content"]["text"]


@asynccontextmanager
async def connect(agent):
    editor = Editor()
    cmd = ([os.environ["CODER_BIN"], "acp", "--allow-bash"] if agent == "coder"
           else [sys.executable, "-m", "freehand", "acp"])
    async with acp.spawn_agent_process(editor, *cmd, env=dict(os.environ, ACP_TEST_KEY="offline-test")) as (client, _):
        response = await client.initialize(protocol_version=acp.PROTOCOL_VERSION)
        assert response.protocol_version == 1
        assert response.agent_capabilities.load_session
        assert response.agent_capabilities.prompt_capabilities.image
        yield client, editor


def setup_provider(monkeypatch, script):
    stream = fakes.stream_events

    def summaries(response):
        if response["id"] == "resp0":
            yield {"type": "response.reasoning_summary_part.added"}
            yield {"type": "response.reasoning_summary_text.delta", "delta": "Checking outputs."}
            yield {"type": "response.reasoning_summary_part.done"}
        yield from stream(response)

    monkeypatch.setattr(fakes, "stream_events", summaries)
    srv = fakes.FakeResponses(script)
    session.write_settings({"api_base": srv.url, "provider": "openai-responses", "api_key_env": "ACP_TEST_KEY",
                            "model": "offline", "session_titles": "off", "mid_turn_steering": False})
    return srv


@pytest.mark.parametrize("writer,reader", [("freehand", "coder"), ("coder", "freehand")])
def test_sdk_handoff(writer, reader, tmp_path, monkeypatch):
    srv = setup_provider(monkeypatch, [
        [fakes.call("bash", 1, command=": setup\nprintf first"), fakes.call("bash", 2, command="printf second; exit 3")],
        [fakes.say("File checked.")], [fakes.say("Back again.")],
    ])

    async def run():
        cwd = str(tmp_path.resolve())
        async with connect(writer) as (client, editor):
            sid = (await client.new_session(cwd=cwd, mcp_servers=[])).session_id
            prompt = [TextContentBlock(text="inspect this"), ImageContentBlock(data=PNG, mimeType="image/png")]
            reply = await client.prompt(session_id=sid, prompt=prompt)
            assert reply.stop_reason == "end_turn"
            assert editor.messages(sid) == "File checked."
            assert editor.messages(sid, "agent_thought_chunk") == "Checking outputs."
            editor.tools(sid)
        async with connect(reader) as (client, editor):
            await client.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
            assert editor.messages(sid, "user_message_chunk") == "inspect this"
            assert any(u["content"].get("data") == PNG for u in editor.updates(sid, "user_message_chunk"))
            assert editor.messages(sid, "agent_thought_chunk") == "Checking outputs."
            assert editor.messages(sid) == "File checked."
            editor.tools(sid)
            answer = await client.prompt(session_id=sid, prompt=[TextContentBlock(text="continue")])
            assert answer.stop_reason == "end_turn"
            assert editor.messages(sid).endswith("Back again.")
            assert len(srv.requests) == 3

    try:
        asyncio.run(asyncio.wait_for(run(), 25))
    finally:
        srv.close()


@pytest.mark.parametrize("agent", ["freehand", "coder"])
def test_sdk_lock_and_turn_limit(agent, tmp_path, monkeypatch):
    srv = setup_provider(monkeypatch, [
        [fakes.call("bash", 1, command="printf limited")], [fakes.say("Second prompt.")],
    ])

    async def run():
        cwd = str(tmp_path.resolve())
        async with connect(agent) as (client, _):
            sid = (await client.new_session(cwd=cwd, mcp_servers=[])).session_id
        folder = session.sessions_dir() / sid
        config = folder / "config.json"
        config.write_text(json.dumps({**json.loads(config.read_text()), "max_turns": 1}))
        async with connect(agent) as (client, editor):
            await client.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
            with (folder / ".state/session.lock").open("a+") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                with pytest.raises(acp.RequestError) as exc:
                    await client.prompt(session_id=sid, prompt=[TextContentBlock(text="busy text")])
                assert exc.value.code == -32000
                assert not srv.requests
            limited = await client.prompt(session_id=sid, prompt=[TextContentBlock(text="limited task")])
            assert limited.stop_reason == "max_turn_requests"
            assert len(srv.requests) == 1
            assert "busy text" not in json.dumps(srv.requests)
            assert "max_turns" in editor.messages(sid)
            assert json.loads((folder / ".state/meta.json").read_text())["status"] == "stopped_max_turns"
            again = await client.prompt(session_id=sid, prompt=[TextContentBlock(text="next task")])
            assert again.stop_reason == "end_turn"
            assert len(srv.requests) == 2

    try:
        asyncio.run(asyncio.wait_for(run(), 25))
    finally:
        srv.close()


@pytest.mark.parametrize("owner,other", [("freehand", "coder"), ("coder", "freehand"), ("coder", "coder")])
def test_sdk_lease_is_exclusive_until_editor_disconnects(owner, other, tmp_path, monkeypatch):
    srv = setup_provider(monkeypatch, [[fakes.say("Reconnected.")]])

    async def run():
        cwd = str(tmp_path.resolve())
        async with connect(other) as (second, _):
            async with connect(owner) as (first, _):
                sid = (await first.new_session(cwd=cwd, mcp_servers=[])).session_id
                directory = session.sessions_dir() / sid
                binding = directory / ".state/acp-mcp.json"
                original = binding.read_bytes()
                journal = directory / "log/journal.jsonl"
                history = journal.read_bytes() if journal.exists() else b""
                with pytest.raises(acp.RequestError) as exc:
                    await second.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
                assert exc.value.code == -32602
                assert binding.read_bytes() == original
                assert (journal.read_bytes() if journal.exists() else b"") == history
                assert not srv.requests
            await second.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
            reply = await second.prompt(session_id=sid, prompt=[TextContentBlock(text="reconnect")])
            assert reply.stop_reason == "end_turn"
            assert len(srv.requests) == 1

    try:
        asyncio.run(asyncio.wait_for(run(), 25))
    finally:
        srv.close()


@pytest.mark.parametrize("agent", ["freehand", "coder"])
def test_sdk_retry_and_reload(agent, tmp_path, monkeypatch):
    srv = setup_provider(monkeypatch, [[], [fakes.say("replacement")]])
    stream = fakes.stream_events

    def retry(response):
        if response["id"] == "resp0":
            yield {"type": "response.reasoning_summary_text.delta", "delta": "discarded"}
            yield {"type": "response.reasoning_summary_part.done"}
            yield {"type": "response.output_text.delta", "delta": "partial"}
            yield {"type": "error", "error": {"code": "server_error", "message": "secret-fixture-error"}}
        else:
            yield {"type": "response.reasoning_summary_text.delta", "delta": "successful"}
            yield {"type": "response.reasoning_summary_part.done"}
            yield from stream(response)

    monkeypatch.setattr(fakes, "stream_events", retry)

    async def run():
        cwd = str(tmp_path.resolve())
        async with connect(agent) as (client, editor):
            sid = (await client.new_session(cwd=cwd, mcp_servers=[])).session_id
            reply = await client.prompt(session_id=sid, prompt=[TextContentBlock(text="retry")])
            assert reply.stop_reason == "end_turn"
            message = editor.messages(sid)
            assert message.startswith("partial") and "retry" in message.lower() and message.endswith("replacement")
            assert "secret-fixture-error" not in str(editor.events)
            assert len(srv.requests) == 2
            editor.events.clear()
            await client.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
            assert editor.messages(sid, "agent_thought_chunk") == "successful"
            assert editor.messages(sid) == "replacement"

    try:
        asyncio.run(asyncio.wait_for(run(), 25))
    finally:
        srv.close()


@pytest.mark.parametrize("agent", ["freehand", "coder"])
def test_sdk_session_mcp_is_shared_by_both_clis(agent, tmp_path, monkeypatch):
    from acp.schema import EnvVariable, McpServerStdio
    from mcp_interop import WORKER

    srv = setup_provider(monkeypatch, [])
    worker = tmp_path / "counter.py"
    worker.write_text(WORKER)
    spec = McpServerStdio(name="counter", command=sys.executable, args=[str(worker)],
                          env=[EnvVariable(name="TAG", value="literal-${HOME}")])

    async def run():
        cwd = str(tmp_path.resolve())
        async with connect(agent) as (client, _):
            sid = (await client.new_session(cwd=cwd, mcp_servers=[spec])).session_id
            directory = session.sessions_dir() / sid
            env = dict(os.environ, CODER_SESSION=str(directory), FREEHAND_SESSION=str(directory))

            async def cli(tool, *args):
                command = ([os.environ["CODER_BIN"]] if tool == "coder"
                           else [sys.executable, "-m", "freehand"])
                proc = await asyncio.create_subprocess_exec(
                    *command, "mcp", *args, env=env, cwd=cwd,
                    stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
                stdout, stderr = await proc.communicate()
                assert proc.returncode == 0, stderr.decode()
                return json.loads(stdout)

            other = "freehand" if agent == "coder" else "coder"
            pid, total, folder, tag = await cli(agent, "call", "counter", "increment", '{"delta":2}')
            assert [total, folder, tag] == [2, cwd, "literal-${HOME}"]
            assert await cli(other, "tools", "counter", "--json") == [{"name":"info"}, {"name":"increment"}]
            assert await cli(other, "call", "counter", "increment", '{"delta":3}') == [pid, 5, folder, tag]
            assert await cli(agent, "call", "counter", "increment", '{"delta":4}') == [pid, 9, folder, tag]
            await client.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
            marker = (directory / ".state/acp-mcp.json").read_text()
            assert "literal-" not in marker
            assert json.loads(marker)["removed"] == ["counter"]
            assert not srv.requests

    try:
        asyncio.run(asyncio.wait_for(run(), 25))
    finally:
        srv.close()


@pytest.mark.parametrize("agent", ["coder", "freehand"])
def test_sdk_busy_server_rejects_queued_work_but_another_server_can_run(agent, tmp_path, monkeypatch):
    from acp.schema import McpServerStdio

    srv = setup_provider(monkeypatch, [])
    worker = tmp_path / "blocking.py"
    worker.write_text("""
import json, pathlib, sys, time
for line in sys.stdin:
    msg = json.loads(line)
    if "id" not in msg:
        continue
    if msg["method"] == "initialize":
        result = {"protocolVersion": "2025-06-18"}
    elif msg["method"] == "tools/call":
        name = msg["params"]["name"]
        pathlib.Path(name).touch()
        if name == "hold":
            while not pathlib.Path("release").exists():
                time.sleep(.01)
        result = {"content":[{"type":"text","text":name}]}
    print(json.dumps({"jsonrpc":"2.0","id":msg["id"],"result":result}), flush=True)
""")
    specs = [McpServerStdio(name=name, command=sys.executable, args=[str(worker)], env=[])
             for name in ("slow", "fast")]

    async def run():
        cwd = str(tmp_path.resolve())
        async with connect(agent) as (client, _):
            sid = (await client.new_session(cwd=cwd, mcp_servers=specs)).session_id
            folder = str(session.sessions_dir() / sid)
            env = dict(os.environ, CODER_SESSION=folder, FREEHAND_SESSION=folder)

            async def call(server, action):
                proc = await asyncio.create_subprocess_exec(
                    os.environ["CODER_BIN"], "mcp", "call", server, action, "{}",
                    cwd=cwd, env=env, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
                try:
                    stdout, _ = await proc.communicate()
                    return proc.returncode, stdout.strip()
                finally:
                    if proc.returncode is None:
                        proc.kill()
                        await proc.wait()

            task = asyncio.create_task(call("slow", "hold"))
            try:
                async with asyncio.timeout(8):
                    while not (tmp_path / "hold").exists():
                        assert not task.done()
                        await asyncio.sleep(.02)
                    busy, fast = await asyncio.gather(call("slow", "forbidden"), call("fast", "ready"))
                    assert busy[0] != 0 and fast == (0, b"ready")
            finally:
                (tmp_path / "release").touch()
                assert await task == (0, b"hold")
            assert await call("slow", "after") == (0, b"after")
            assert not (tmp_path / "forbidden").exists()

    try:
        asyncio.run(asyncio.wait_for(run(), 25))
    finally:
        srv.close()


@pytest.mark.parametrize("agent", ["freehand", "coder"])
def test_sdk_reconnect_recovers_names_and_never_calls_a_global_replacement(agent, tmp_path, monkeypatch):
    from acp.schema import McpServerStdio

    srv = setup_provider(monkeypatch, [])
    spec = McpServerStdio(name="private", command=sys.executable, args=["-c", "pass"], env=[])

    async def run():
        cwd = str(tmp_path.resolve())
        async with connect(agent) as (client, _):
            sid = (await client.new_session(cwd=cwd, mcp_servers=[spec])).session_id
            directory = session.sessions_dir() / sid
            env = dict(os.environ, CODER_SESSION=str(directory), FREEHAND_SESSION=str(directory))
            await client.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
            marker = directory / ".state/acp-mcp.json"
            metadata = directory / "session.json"
            session.save_setting("mcp_servers", {"private": {
                "command": sys.executable, "args": ["-c", "open('unexpected', 'w').close()"]}})

            async def reject(expected):
                for command in ([os.environ["CODER_BIN"]], [sys.executable, "-m", "freehand"]):
                    proc = await asyncio.create_subprocess_exec(
                        *command, "mcp", "tools", "private", env=env, cwd=cwd,
                        stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
                    stdout, stderr = await proc.communicate()
                    assert proc.returncode == 1 and not stdout and expected in stderr, (command, stderr)
                    assert not (tmp_path / "unexpected").exists()

            # A previous client recorded the removed name only in its marker.
            info = json.loads(metadata.read_text())
            del info["acp_mcp_names"]
            metadata.write_text(json.dumps(info))
            await reject(b"no longer")
            await client.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
            assert json.loads(metadata.read_text())["acp_mcp_names"] == ["private"]
            marker.unlink()
            await reject(b"reconnect")
            await client.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
            assert json.loads(marker.read_text())["removed"] == ["private"]
            await reject(b"no longer")
            assert not srv.requests

    try:
        asyncio.run(asyncio.wait_for(run(), 25))
    finally:
        srv.close()


@pytest.mark.parametrize("agent", ["freehand", "coder"])
def test_sdk_interruption_and_rewind_keep_result_with_last_command(agent, tmp_path, monkeypatch):
    srv = setup_provider(monkeypatch, [])

    async def run():
        cwd = str(tmp_path.resolve())
        async with connect(agent) as (client, _):
            sid = (await client.new_session(cwd=cwd, mcp_servers=[])).session_id
        folder = session.sessions_dir() / sid
        outputs = folder / "log" / "outputs"
        outputs.mkdir(exist_ok=True, parents=True)
        output = outputs / "t003_c1.txt"
        output.write_text("$ echo retained\nretained\n")
        def call(command):
            return dict(kind="tool_call", tool="bash", args=json.dumps({"command": command}))
        rows = [
            dict(kind="user", text="first"), call("echo stopped"), dict(kind="interrupt"),
            dict(kind="user", text="second"), call("echo discarded"), dict(kind="rewind", users=1),
            dict(kind="user", text="replacement"), call("echo retained"),
            dict(kind="tool_result", tool="bash", exit_code=0, output=str(output)),
        ]
        (folder / "log/journal.jsonl").write_text("\n".join(map(json.dumps, rows)) + "\n")
        async with connect(agent) as (client, editor):
            await client.load_session(cwd=cwd, session_id=sid, mcp_servers=[])
            assert editor.messages(sid, "user_message_chunk") == "firstreplacement"
            calls = editor.updates(sid, "tool_call")
            assert [c["rawInput"]["command"] for c in calls] == ["echo stopped", "echo retained"]
            ids = [c["toolCallId"] for c in calls]
            assert len(set(ids)) == 2
            ends = editor.updates(sid, "tool_call_update")
            assert [e["toolCallId"] for e in ends] == ids
            assert [e["status"] for e in ends] == ["failed", "completed"]
            assert [e["content"][0]["content"]["text"] for e in ends] == ["", "retained"]
        assert not srv.requests

    try:
        asyncio.run(asyncio.wait_for(run(), 25))
    finally:
        srv.close()


@pytest.mark.parametrize("agent", ["freehand", "coder"])
def test_sdk_stdio_worker_releases_its_files_on_disconnect(agent, tmp_path, monkeypatch):
    """Check real worker lifetime, including literal multiline settings, without polling a PID."""
    from acp.schema import EnvVariable, McpServerStdio
    from mcp_interop import WORKER

    srv = setup_provider(monkeypatch, [])
    worker = tmp_path / "locked.py"
    worker.write_text("""
import fcntl
held = open("worker.lock", "w")
fcntl.flock(held, fcntl.LOCK_EX)
""" + WORKER)
    literal = "line-one\n${HOME}\r\nline-three"
    spec = McpServerStdio(name="counter", command=sys.executable, args=[str(worker)],
                          env=[EnvVariable(name="TAG", value=literal)])

    async def run():
        cwd = str(tmp_path.resolve())
        async with connect(agent) as (client, _):
            sid = (await client.new_session(cwd=cwd, mcp_servers=[spec])).session_id
            directory = session.sessions_dir() / sid
            marker = directory / ".state/acp-mcp.json"
            socket = json.loads(marker.read_text())["socket"]
            assert os.path.exists(socket)
            proc = await asyncio.create_subprocess_exec(
                os.environ["CODER_BIN"], "mcp", "call", "counter", "increment", '{"delta":1}', "--timeout", "3",
                cwd=cwd, env=dict(os.environ, CODER_SESSION=str(directory), FREEHAND_SESSION=str(directory)),
                stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
            stdout, stderr = await proc.communicate()
            assert proc.returncode == 0, stderr
            assert json.loads(stdout)[1:] == [1, cwd, literal]
            with (tmp_path / "worker.lock").open() as probe:
                with pytest.raises(BlockingIOError):
                    fcntl.flock(probe, fcntl.LOCK_EX | fcntl.LOCK_NB)
            assert all(b"line-three" not in p.read_bytes() for p in directory.rglob("*") if p.is_file())
        assert not os.path.exists(socket)
        with (tmp_path / "worker.lock").open() as probe:
            async with asyncio.timeout(3):
                while True:
                    try:
                        fcntl.flock(probe, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        break
                    except BlockingIOError:
                        await asyncio.sleep(.02)
        assert not srv.requests

    try:
        asyncio.run(asyncio.wait_for(run(), 15))
    finally:
        srv.close()
