"""Compare standalone exports of the same Freehand session on disk."""

import json
import os
import subprocess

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
    for page in (export.export_html(saved), html):
        for visible in ("first question", "<strong>restored reply</strong>", "restored-command",
                        "Interrupted", "Context compacted:", "21,000", "archived",
                        "new question", "new reply", "&lt;script&gt;", "<table>"):
            assert visible in page, visible
        for hidden in ("private-setup", "discarded question", "discarded reply", "<script>"):
            assert hidden not in page, hidden
