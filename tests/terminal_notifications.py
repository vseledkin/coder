"""Compare real terminal bells, including a live preference change during a long turn."""
import json
import re
import shutil
import time
from contextlib import ExitStack

import pty_coder
import pty_driver
from fakes import FakeResponses, say
from freehand import session


def test_long_turn_bells(tmp_path, isolated_home):
    def slow(_):
        time.sleep(30.5)
        return [say("Finished waiting")]

    def bells(term):
        # A BEL ending an OSC report is part of the protocol, not a bell.
        return re.sub(r"\x1b\][^\x1b\x07]*(?:\x07|\x1b\\)", "", term.raw).count("\x07")

    with ExitStack() as stack:
        work = tmp_path / "work"
        work.mkdir()
        session.set_trust(work, True)
        session.save_setting("session_titles", "off")
        clients = []
        for driver in (pty_driver, pty_coder):
            for mode in ("bell", "off"):
                srv = FakeResponses([slow])
                stack.callback(srv.close)
                session.save_setting("api_base", srv.url)
                home = tmp_path / f"{driver.__name__}-{mode}"
                shutil.copytree(isolated_home, home)
                term = driver.Pty([], work, driver.environment(tmp_path, home, OPENAI_API_KEY="sk-test"))
                stack.callback(term.close)
                clients.append((term, srv, mode, home))
        for term, srv, mode, home in clients:
            term.wait_for("Ask anything", 10)
            term.send("wait for the fixture\r")
            deadline = time.monotonic() + 7
            while not srv.requests and time.monotonic() < deadline:
                time.sleep(0.02)
            assert len(srv.requests) == 1 and bells(term) == 0
            if mode == "off":
                config = home / "config.json"
                config.write_text(json.dumps({**json.loads(config.read_text()), "notify": "off"}))
        for term, srv, mode, _ in clients:
            term.wait_for("Worked for", 45)
            term.send("\x04")
            assert term.wait_exit(5) == 0
            assert len(srv.requests) == 1
            assert bells(term) == int(mode == "bell"), (term.proc.args, mode, bells(term))
