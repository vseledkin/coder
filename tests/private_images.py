"""Exercise the local URI in Freehand's rejection fixture without disclosing it."""

import json

import pytest

from fakes import FakeResponses, call, make_session, meta, say, transcript
from task_bridge import Agent
from test_image_recovery import append_image, images


@pytest.mark.parametrize("edited", [True, False], ids=["edited", "resumed"])
def test_private_image_uri_stays_local_and_a_later_inline_image_is_sent(tmp_path, edited):
    private = "file:///tmp/diagnostic-image.png"
    inline = "data:image/png;base64,iVBORw0KGgo="
    script = []
    if edited:
        # The local filename originates on disk, never inside the model's command.
        (tmp_path / "private").write_text(private)
        command = append_image(private).replace(repr(private), "Path('../private').read_text()")
        script.append([call("bash", 1, command=command)])
    script.extend([[call("bash", 2, command=append_image(inline))], [say("recovered")]])
    srv = FakeResponses(script)
    try:
        h = make_session(tmp_path, srv.url, auth="none", max_turns=8)
        agent = Agent(h)
        agent.start()
        if not edited:
            agent.items.append(agent.provider.user([
                {"type": "input_text", "text": "Keep the completed investigation."},
                {"type": "input_image", "image_url": private},
            ]))
            agent.save_transcript()
            agent.save_meta()
        assert agent.run() == 0
    finally:
        srv.close()

    assert len(srv.requests) == len(script)
    assert "diagnostic-image.png" not in json.dumps(srv.requests)
    omitted = srv.requests[-2]["input"]
    assert not images(omitted)
    assert "Keep the completed investigation." in json.dumps(omitted)
    assert "image was omitted" in json.dumps(omitted)
    assert [p["image_url"] for p in images(srv.requests[-1]["input"])] == [inline]
    assert [p["image_url"] for p in images(transcript(h))] == [private, inline]
    assert meta(h)["finish_summary"] == "recovered"
    assert meta(h)["bash_calls"] == len(script) - 1
