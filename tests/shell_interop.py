"""Compare interpreter choice and the model's bounded command output."""

import pytest

from fakes import FakeResponses, call, load_runtime, make_session, meta, say, transcript


@pytest.mark.parametrize("have_bash", [False, True])
@pytest.mark.parametrize("limit", [" 5 ", 5, "0", -1])
def test_shell_interop(tmp_path, monkeypatch, have_bash, limit):
    srv = FakeResponses([[call("bash", 1, command="printf abcdefghij")], [say("done")]])
    try:
        h = make_session(tmp_path, srv.url + "/v1", tool_output_max_chars=limit)
        tools = tmp_path / "bin"
        tools.mkdir()
        for name in (["sh", "bash"] if have_bash else ["sh"]):
            script = tools / name
            script.write_text(f'#!/bin/sh\nprintf {name} > selected\nexec /bin/{name} "$@"\n')
            script.chmod(0o700)
        monkeypatch.setenv("PATH", str(tools))
        rc = load_runtime(h).Agent(h).run()
    finally:
        srv.close()
    assert rc == 0
    assert (tmp_path / "work" / "selected").read_text() == ("bash" if have_bash else "sh")
    assert meta(h)["bash_calls"] == 1
    result, = (i["output"] for i in transcript(h) if i.get("type") == "function_call_output")
    assert "[exit 0," in result
    if int(limit) == 5:
        assert result.startswith("ab\n…[5 chars truncated; full output: ")
        assert "\nhij\n" in result
    else:
        assert result.startswith("abcdefghij\n")
