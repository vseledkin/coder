"""Compare standalone exports of the same Freehand session on disk."""

import json
import os
import shutil
import subprocess
import sys

from freehand import export, session


def test_html_recovers_clipped_history_and_keeps_the_active_branch(tmp_path):
    saved = session.create(tmp_path, interactive=True)
    (saved / "log").mkdir(exist_ok=True)
    answer = "🌲" * 4000 + " **restored reply**"
    args = {"command": "echo " + "木" * 520 + " restored-command"}
    transcript = [
        {"role": "assistant", "content": [{"type": "output_text", "text": answer}]},
        {"type": "function_call", "arguments": json.dumps(args, ensure_ascii=False)},
    ]
    (saved / "transcript.json").write_text(json.dumps({"items": transcript}))
    events = [
        {"kind": "user", "text": "<context>private-setup</context>first question"},
        {"kind": "assistant", "text": answer[:4000]},
        {"kind": "tool_call", "tool": "bash", "args": json.dumps(args)[:3000]},
        {"kind": "interrupt"},
        {"kind": "compaction", "tokens_before": 21000, "estimated_tokens_after": 1000},
        {"kind": "user", "text": "discarded question"},
        {"kind": "assistant", "text": "discarded reply"},
        {"kind": "rewind", "users": 1},
        {"kind": "user", "text": "new question"},
        {"kind": "assistant", "text": "new reply <script>unsafe()</script>\n\n|a|b|\n|-|-|\n|x|y|"},
    ]
    (saved / "log" / "journal.jsonl").write_text("\n".join(map(json.dumps, events)))
    html = subprocess.check_output(
        [os.environ["CODER_BIN"], "sessions", "export", saved.name, "--html"],
        env=dict(os.environ, CODER_HOME=os.environ["FREEHAND_HOME"]),
        text=True,
        timeout=10,
    )
    pages = [export.export_html(saved), html]
    for client, command in (("freehand", [sys.executable, "-m", "freehand"]),
                            ("coder", [os.environ["CODER_BIN"]])):
        home = tmp_path / client
        active = home / "sessions" / saved.name
        shutil.copytree(saved, active)
        env = dict(os.environ, FREEHAND_HOME=str(home), CODER_HOME=str(home))
        sessions = [*command, "sessions"]
        # With no HTML extension the option itself must select the format.
        output = home / "export.txt"
        subprocess.run([*sessions, "--html", "-o", output, "export", saved.name],
                       env=env, check=True, timeout=10)
        pages.append(output.read_text(encoding="utf-8"))

        remove = [*sessions, "--yes", "rm"]
        # A blank ID must never select even the only session in the home.
        result = subprocess.run([*remove, ""], env=env, timeout=10)
        assert result.returncode == 1 and active.is_dir()

        # An unreadable sibling still makes the shorter ID ambiguous.
        prefix = saved.name.rsplit("-", 1)[0]
        damaged = active.with_name(prefix + "-broken")
        damaged.mkdir()
        (damaged / "session.json").write_text("{")
        result = subprocess.run([*remove, prefix], env=env, timeout=10)
        assert result.returncode == 1
        assert active.is_dir() and damaged.is_dir()
        subprocess.run([*remove, saved.name], env=env, check=True, timeout=10)
        assert not active.exists() and damaged.is_dir()
        if client == "coder":
            assert (home / "trash" / saved.name / "session.json").is_file()

    for page in pages:
        for visible in ("first question", "<strong>restored reply</strong>", "restored-command",
                        "Interrupted", "Context compacted:", "21,000", "archived",
                        "new question", "new reply", "&lt;script&gt;", "<table>"):
            assert visible in page, visible
        for hidden in ("private-setup", "discarded question", "discarded reply", "<script>"):
            assert hidden not in page, hidden


def test_exports_limit_saved_command_lines_separately_from_exit_status(tmp_path):
    saved = session.create(tmp_path, interactive=True)
    log = saved / "log" / "outputs" / "t001_c1.txt"
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text("$ example\n" + "".join(f"row-{i:03d}\n" for i in range(1, 402)))
    events = [
        {"kind": "tool_call", "tool": "bash", "args": json.dumps({"command": "example"})},
        {"kind": "tool_result", "tool": "bash", "exit_code": 0, "duration_s": 0.2,
         "output": str(log),
         "result": f"ro\n…[3204 chars truncated; full output: {log}]…\n1\n[exit 0, 0.2s]"},
    ]
    (saved / "log" / "journal.jsonl").write_text("\n".join(map(json.dumps, events)))
    for reference, flags, half in [(session.export_markdown, [], 30), (export.export_html, ["--html"], 200)]:
        native = subprocess.check_output(
            [os.environ["CODER_BIN"], "sessions", "export", saved.name, *flags],
            env=dict(os.environ, CODER_HOME=os.environ["FREEHAND_HOME"]), text=True, timeout=10,
        )
        for page in (reference(saved), native):
            assert "exit 0" in page and "full output:" not in page
            for i in range(1, 402):
                assert (f"row-{i:03d}" in page) == (i <= half or i > 401 - half)


def test_trace_decimal_ties_and_edited_prefixes_rebuild_in_both_clients(tmp_path):
    from freehand.runtime import calltrace

    saved = session.create(tmp_path, interactive=True)
    trace = calltrace.Trace(calltrace.trace_dir(saved))
    shared = {"role": "user", "content": "🌲"}
    original = [shared, {"role": "assistant", "content": "old"}]
    updated = [shared, {"role": "assistant", "content": "new"}]
    bodies = [
        {"input": original, "values": [100000000000000.125, 100000000000000.625, -1000000000000000.25]},
        {"input": updated, "values": [-1e-5, 1.23456e-5, 1e-4, 1e-6, 1e16]},
    ]
    trace.request(bodies[0], "input", 1)
    trace.edit(1, "between turns", original, updated)
    trace.request(bodies[1], "input", 2)
    for command in ([sys.executable, "-m", "freehand"], [os.environ["CODER_BIN"]]):
        def run(*flags):
            return subprocess.check_output(
                [*command, "trace", saved.name, *flags],
                env=dict(os.environ, CODER_HOME=os.environ["FREEHAND_HOME"]), text=True, timeout=10,
            )

        assert "2 of 2" in run("--verify")
        for i, expected in enumerate(bodies, 1):
            assert json.loads(run("--request", str(i))) == expected
