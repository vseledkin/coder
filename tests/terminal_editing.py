"""Feed identical editing sequences to each full-screen executable and check model input."""
import shlex
import time

import pytest

from fakes import FakeResponses, say
from freehand import session
from pty_driver import Pty, environment


@pytest.fixture
def run(tmp_path, isolated_home):
    work = tmp_path / "work"
    work.mkdir()
    srv = FakeResponses([[say("received")]])
    session.set_trust(work, True)
    session.save_setting("api_base", srv.url)
    session.save_setting("session_titles", "off")

    def check(parts, expected, *, separator=False, **env):
        term = Pty([], work, environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test", **env))
        try:
            term.wait_for("Ask anything", 8)
            for keys, marker in parts:
                term.send(keys)
                if marker:
                    term.wait_for(marker, 6)
                else:
                    time.sleep(0.35)
            term.send("\r")
            term.wait_for("Worked for", 8)
            term.send("\x04")
            assert term.wait_exit(6) == 0
            sent = srv.requests[0]["input"][0]["content"][0]["text"]
            if separator:
                sent = sent.removesuffix(" ")
            assert sent.endswith(expected)
        finally:
            term.close()

    try:
        yield check
    finally:
        srv.close()


@pytest.mark.parametrize("shortcut", ["\x07", "\x18\x05"])
def test_editor(run, tmp_path, shortcut):
    editor = tmp_path / "my editor" / "nano"
    editor.parent.mkdir()
    editor.write_text("""#!/bin/sh
set -eu
printf '%s\\n' "$1" "$2" > "$REPORT"
cat "$3" >> "$REPORT"
printf 'line one\\nEDITED  \\n' > "$3"
""")
    editor.chmod(0o700)
    report = tmp_path / "observed"
    run([("first\x0asecond" + shortcut, "EDITED"), ("!", None)],
        "line one\nEDITED  !", VISUAL=shlex.join([str(editor), "one argument"]), REPORT=str(report))
    assert report.read_text() == "one argument\n+2,7\nfirst\nsecond"


def test_multiline_movement(run):
    run([("first\x0asecond\x1b[A\x05!\x1b[B\x01>", None)], "first!\n>second")


@pytest.mark.parametrize("keys,expected", [
    ("left right\x1b[1;5D>\x1b[1;5C!", "left >right!"),
    ("first second\x1bb>\x1bf!", "first >second!"),
    ("first\x0asecond\x1b[1;5H>\x1b[1;5F!", ">first\nsecond!"),
    ("one two\x02!", "one tw!o"),
    ("left src/file-name\x17ok", "left ok"),
    ("left file.name\x1b\x7fnew", "left file.new"),
    ("file.name\x01\x1b[3;5~new", "new.name"),
    ("first.word\x01\x1bdother", "other.word"),
    ("red blue green\x17\x17\x19!", "red blue green!"),
    ("abdc\x14", "abcd"),
])
def test_draft_keyboard_shortcuts(run, keys, expected):
    run([(keys, None)], expected)


def test_find_keeps_the_draft_and_cursor(run):
    run([("abcd\x1b[D\x06needle\x06", None), ("\x03!", None)], "abc!d")


def test_ctrl_c_recovers_with_up(run):
    run([("recover this\x03", "Cleared"), ("\x1b[A!", None)], "recover this!")


def test_vim_line_change(run):
    session.save_setting("editor_mode", "vim")
    run([("first\x0asecond\x1b", None), ("0ccchanged", None)], "first\nchanged")


@pytest.mark.parametrize("draft,keys,expected", [
    ("one two three four five six seven eight nine", "02d3wi", "seven eight nine"),
    ("one two three", "0wciwNEW", "one NEW three"),
    ("one two three", "0d2f i", "three"),
    ("one two three", "0dawi", "two three"),
    ("one two three", "0rZi", "Zne two three"),
    ("one two three", "0yW3pi", "oone one one ne two three"),
    ("first\x0asecond\x0athird", "ggJi", "first second\nthird"),
])
def test_vim_command_submission(run, draft, keys, expected):
    session.save_setting("editor_mode", "vim")
    run([(draft + "\x1b", None), (keys, None)], expected)


def test_copy_earlier_reply_and_pick_a_fenced_block(tmp_path, isolated_home):
    import base64
    import re

    work = tmp_path / "work"
    work.mkdir()
    session.set_trust(work, True)
    session.save_setting("session_titles", "off")
    earlier = "Two samples\n\n~~~python\nprint('earlier')\n~~~\n\n" + "```sh\necho 橙  \n```"
    srv = FakeResponses([[say(earlier)], [say("second answer")]])
    session.save_setting("api_base", srv.url)
    # Force remote clipboard transport inside the PTY. Leave the host clipboard alone.
    env = environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test", SSH_CONNECTION="fixture")
    term = Pty([], work, env)
    try:
        term.wait_for("Ask anything", 8)
        term.send("one\r")
        term.wait_for("Worked for", 8)
        term.send("two\r")
        term.wait_for("second answer", 8)
        # Copy indexes completed replies. Streaming text can precede the receipt.
        deadline = time.monotonic() + 8
        while "Worked for" not in term.text.partition("second answer")[2]:
            assert time.monotonic() < deadline, term.text[-2000:]
            time.sleep(0.05)
        term.send("/copy 2\r")
        term.wait_for("Copied the model's reply 2 from the end", 6)
        term.send("/copy code 2\r")
        term.wait_for("Copy which code block?", 6)
        term.send("\x1b[B\r")
        term.wait_for("Copied the model's code block from the reply 2 from the end", 6)
        term.send("/copy 9\r")
        term.wait_for("There are 2 replies to copy from.", 6)
        copied = [base64.b64decode(item).decode() for item in re.findall(r"\x1b]52;c;([a-zA-Z0-9+/=]+)\x07", term.raw)]
        assert copied == [earlier, "echo 橙  "]
        assert len(srv.requests) == 2
    finally:
        term.close()
        srv.close()


def test_misspelling_offers_a_suggestion_without_running_it(run):
    run([("/qiut\r", "Did you mean /quit?"), ("\x01 ", None)], " /qiut")


@pytest.mark.parametrize("case", ["merge", "conflict"])
def test_undo_in_fullscreen_preserves_or_recovers_later_edits(tmp_path, isolated_home, case):
    from fakes import call, developer_texts

    work = tmp_path / "work"
    work.mkdir()
    path = work / "keep.txt"
    path.write_text("original\ngap\nlast\n")
    session.set_trust(work, True)
    session.save_setting("session_titles", "off")
    command = "printf 'agent\\ngap\\nlast\\n' > keep.txt && echo new > added.txt"
    srv = FakeResponses([[call("bash", 1, command=command)], [say("All done.")], [say("Understood.")]])
    session.save_setting("api_base", srv.url)
    term = Pty([], work, environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test"))
    try:
        term.wait_for("Ask anything", 8)
        term.send("change the files\r")
        term.wait_for("Worked for", 8)
        assert path.read_text() == "agent\ngap\nlast\n"
        conflict = case == "conflict"
        path.write_text("mine\ngap\nlast\n" if conflict else "agent\ngap\nmine\n")
        term.send("/undo\r")
        term.wait_for("Yes, restore these files", 8)
        assert (work / "added.txt").is_file()
        term.send("\x1b[B\r")
        if conflict:
            term.wait_for("Yes, overwrite them", 8)
            assert path.read_text().startswith("mine")
            term.send("\x1b[B\r")
        term.wait_for("2 files restored", 8)
        assert not (work / "added.txt").exists()
        assert path.read_text() == ("original\ngap\nlast\n" if conflict else "original\ngap\nmine\n")
        if conflict:
            term.send("/undo\r")
            term.wait_for("Yes, put them back", 8)
            term.send("\x1b[B\r")
            term.wait_for("Put back 1 file", 8)
            assert path.read_text() == "mine\ngap\nlast\n"
            assert not (work / "added.txt").exists()
        term.send("what now?\r")
        term.wait_for("Understood.", 8)
        notes = developer_texts(srv.requests[-1]["input"])
        expected = "put back their own changes" if conflict else "undid the file changes"
        assert any(expected in note and "keep.txt" in note for note in notes), notes
    finally:
        term.close()
        srv.close()


def test_diff_in_fullscreen_includes_edits_after_the_turn(tmp_path, isolated_home):
    from fakes import call

    work = tmp_path / "work"
    work.mkdir()
    path = work / "story.txt"
    path.write_text("original\n")
    session.set_trust(work, True)
    session.save_setting("session_titles", "off")
    srv = FakeResponses([[call("bash", 1, command="echo agent > story.txt; echo test > another")], [say("OK")]])
    session.save_setting("api_base", srv.url)
    term = Pty([], work, environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test"))
    try:
        term.wait_for("Ask anything", 8)
        term.send("edit story\r")
        term.wait_for("Worked for", 8)
        assert path.read_text() == "agent\n"
        path.write_text("later\n")
        term.send("/diff all story.txt\r")
        term.wait_for("1 file changed since your last message", 8)
        term.wait_for("+later", 8)
        assert "-original" in term.text and "diff --git" not in term.text
        assert path.read_text() == "later\n"
        assert len(srv.requests) == 2
    finally:
        term.close()
        srv.close()


@pytest.mark.parametrize("mode", ["titles", "full", "off"])
def test_provider_summary_steps(tmp_path, isolated_home, monkeypatch, mode):
    """Feed the same fragmented summaries to both full-screen programs."""
    import fakes

    normal = fakes.stream_events

    def stream(resp):
        for event in normal(resp):
            if event["type"] == "response.output_item.done" and event["item"]["type"] == "reasoning":
                for title in ["**Reading and writing files**\n\nFirst paragraph.", "Checking tests.\nSecond paragraph."]:
                    yield {"type": "response.reasoning_summary_part.added"}
                    for i in range(0, len(title), 7):
                        yield {"type": "response.reasoning_summary_text.delta", "delta": title[i:i + 7]}
                    yield {"type": "response.reasoning_summary_part.done"}
            yield event

    monkeypatch.setattr(fakes, "stream_events", stream)
    work = tmp_path / "work"
    work.mkdir()
    srv = FakeResponses([[say("Summary complete")]])
    session.set_trust(work, True)
    session.save_setting("api_base", srv.url)
    session.save_setting("session_titles", "off")
    session.save_setting("show_thinking", mode)
    term = Pty([], work, environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test"))
    try:
        term.wait_for("Ask anything", 8)
        term.send("check the project\r")
        term.wait_for("Worked for", 8)
        term.send("\x04")
        assert term.wait_exit(6) == 0
        assert len(srv.requests) == 1 and srv.requests[0]["stream"]
        assert "Summary complete" in term.text
        for marker in ("Read and wrote files", "First paragraph.", "Checked tests.", "Second paragraph."):
            assert (marker in term.text) == (mode == "full"), term.text[-2000:]
    finally:
        term.close()
        srv.close()


@pytest.mark.parametrize("command", ["/fork", "/branch"])
def test_empty_fork_keeps_the_current_session(tmp_path, isolated_home, command):
    work = tmp_path / "work"
    work.mkdir()
    session.set_trust(work, True)
    session.save_setting("api_base", "http://127.0.0.1:1")
    term = Pty([], work, environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test"))
    try:
        term.wait_for("Ask anything", 8)
        original, = session.sessions_dir().iterdir()
        term.send(command + "\r")
        term.wait_for("Nothing to fork yet", 5)
        term.send("/quit\r")
        assert term.wait_exit(6) == 0
        assert list(session.sessions_dir().iterdir()) == [original]
    finally:
        term.close()


@pytest.mark.parametrize("command", ["/branch", "/new"])
def test_switch_from_a_temporary_model(tmp_path, isolated_home, command):
    import json

    work = tmp_path / "work"
    work.mkdir()
    session.set_trust(work, True)
    srv = FakeResponses([[say("source reply")], [say("destination reply")]])
    session.save_setting("api_base", srv.url)
    session.save_setting("model", "gpt-6.3-astra")
    session.save_setting("reasoning_effort", "high")
    session.save_setting("session_titles", "off")
    env = environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test")
    try:
        first = Pty([], work, env)
        try:
            first.wait_for("Ask anything", 8)
            first.send("remember the orange tree\r")
            first.wait_for("Worked for", 8)
            first.send("/quit\r")
            assert first.wait_exit(6) == 0
        finally:
            first.close()
        source, = session.sessions_dir().iterdir()
        title = "茶" * 80 + " final paragraph"
        session.set_title(source, title)
        transcript = (source / "transcript.json").read_bytes()
        config = (source / "config.json").read_bytes()
        branch = command == "/branch"
        term = Pty(["--resume", source.name, "--model", "gpt-6-astra", "--effort", "low"], work, env)
        try:
            term.wait_for("source reply", 8)
            term.send(command + "\r")
            term.wait_for("Forked into" if branch else "New session", 6)
            term.send("follow up here\r")
            term.wait_for("destination reply", 8)
            term.send("/quit\r")
            assert term.wait_exit(6) == 0
        finally:
            term.close()
        assert len(srv.requests) == 2
        target, = [d for d in session.sessions_dir().iterdir() if d != source]
        assert (source / "transcript.json").read_bytes() == transcript
        assert (source / "config.json").read_bytes() == config
        assert session.info(source)["title"] == title
        if branch:
            assert session.info(target)["title"] == title + " (branch)"
        else:
            assert title not in session.info(target)["title"]
        body = srv.requests[-1]
        assert ("remember the orange tree" in json.dumps(body["input"])) == branch
        expected = ("gpt-6.3-astra", "high") if branch else ("gpt-6-astra", "low")
        assert (body["model"], body["reasoning"]["effort"]) == expected
        saved = json.loads((target / "config.json").read_text())
        assert (saved["model"], saved["reasoning_effort"]) == expected
    finally:
        srv.close()


@pytest.mark.parametrize("command", ["/new", "/branch"])
def test_paste_numbers_restart_when_switching_sessions(tmp_path, isolated_home, command):
    work = tmp_path / "work"
    work.mkdir()
    session.set_trust(work, True)
    srv = FakeResponses([[say("seed reply")]])
    session.save_setting("api_base", srv.url)
    session.save_setting("session_titles", "off")
    term = Pty([], work, environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test"))
    try:
        term.wait_for("Ask anything", 8)
        term.send("\x1b[200~" + "a" * 1501 + "\x1b[201~")
        term.wait_for("[Pasted text #1 +1 lines]", 5)
        term.send("\r")
        term.wait_for("Worked for", 8)
        term.send(command + "\r")
        term.wait_for("New session" if command == "/new" else "Forked into", 6)
        term.send("\x1b[200~" + "b" * 1501 + "\nsecond line\x1b[201~")
        term.wait_for("[Pasted text #1 +2 lines]", 5)
        term.send("\x03")
        term.wait_for("Cleared", 5)
        term.send("/quit\r")
        assert term.wait_exit(6) == 0
        assert len(srv.requests) == 1
    finally:
        term.close()
        srv.close()


@pytest.mark.parametrize("prefix", ["!", "!!"])
def test_busy_manual_shell(tmp_path, isolated_home, prefix):
    """Keep the first response open until the shell has run and displayed its output."""
    import threading
    from fakes import call

    work = tmp_path / "work"
    work.mkdir()
    session.set_trust(work, True)
    session.save_setting("session_titles", "off")
    session.save_setting("mid_turn_steering", False)
    requested = threading.Event()
    release = threading.Event()

    def held(body):
        requested.set()
        release.wait(15)
        return [call("bash", 1, command="printf tool-result", description="Report tool result")]

    srv = FakeResponses([held, [say("finished task")]])
    session.save_setting("api_base", srv.url)
    term = Pty([], work, environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test"))
    try:
        term.wait_for("Ask anything", 8)
        term.send("start task\r")
        assert requested.wait(8)
        cmd = "printf '%s%s' shell- result | tee ran; exit 7"
        term.send(prefix + cmd + "\r")
        term.wait_for("shell-result", 5)
        assert (work / "ran").read_text() == "shell-result"
        if prefix == "!":
            term.wait_for("at its next step", 5)
        assert len(srv.requests) == 1
        release.set()
        term.wait_for("finished task", 8)
        term.wait_for("Worked for", 8)
        term.send("\x04")
        assert term.wait_exit(6) == 0
        assert len(srv.requests) == 2
        texts = [part.get("text") for item in srv.requests[1]["input"]
                 if item.get("role") == "user" for part in item["content"]]
        shared = f"I ran this command myself:\n$ {cmd}\nshell-result\n[exit 7]"
        assert texts.count(shared) == int(prefix == "!")
        if prefix == "!!":
            assert "shell-result" not in str(srv.requests)
            assert cmd not in str(srv.requests)
    finally:
        release.set()
        term.close()
        srv.close()


def test_slow_appearance_reports_keep_the_first_draft_intact(run):
    # Split the OSC header itself, the RGB terminator and a mode report.
    # The expected prefix catches stray terminal bytes in the first message.
    run([
        ("before" + "\x1b]1", None),
        ("1;rgb:ffff/ffff/ffff\x07one\x1b]11", None),
        (";rgb:0/0/0\x1b", None),
        ("\\two\x1b[?2031;2$", None),
        ("ythree\x1b[?997;", None),
        ("2nend", None),
    ], "beforeonetwothreeend")


@pytest.mark.parametrize("dropped", [False, True])
def test_image_attachment_label(tmp_path, isolated_home, dropped):
    import base64
    import re

    work = tmp_path / "work"
    work.mkdir()
    session.set_trust(work, True)
    session.save_setting("session_titles", "off")
    png = b"\x89PNG\r\n\x1a\n" + bytes(32)
    (work / "shot.png").write_bytes(png)
    srv = FakeResponses([[say("image received")]])
    session.save_setting("api_base", srv.url)
    term = Pty([], work, environment(tmp_path, isolated_home, OPENAI_API_KEY="sk-test"))
    try:
        term.wait_for("Ask anything", 8)
        name = "\x1b[200~shot.png\x1b[201~" if dropped else "shot.png"
        term.send(f"describe {name}?\r")
        term.wait_for("Worked for", 8)
        parts = srv.requests[0]["input"][-1]["content"]
        assert len(parts) == 2
        assert parts[1]["image_url"] == "data:image/png;base64," + base64.b64encode(png).decode()
        assert "40 bytes" not in parts[0]["text"]
        assert "shot.png·40bytes" in re.sub(r"\s", "", term.text)
    finally:
        term.close()
        srv.close()


@pytest.mark.parametrize("prefix", ["/quit ", "!printf ran > shellflag #"])
def test_command_prefix_in_folded_message(run, tmp_path, prefix):
    text = prefix + "x" * 1501
    run([("\x1b[200~" + text + "\x1b[201~", "[Pasted text #1 +1 lines]")],
        text, separator=True)
    assert not (tmp_path / "work" / "shellflag").exists()
