"""Drive both standalone runtimes through real HTTP and stream retry decisions."""

import json
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import pytest

from fakes import load_runtime, make_session, meta, say, send_json


@pytest.mark.parametrize("event", ["json", "error", "response.failed"])
@pytest.mark.parametrize("code,advice,expected", [
    ("server_overloaded", "10", 2),
    ("server_overloaded", 0, 2),
    ("policy_capacity_unavailable", None, 1),
    ("policy_capacity_unavailable", "NaN", 1),
    ("server_overloaded", 75, 1),
    ("quota_exceeded", 0, 1),
    ("invalid_api_key", 0, 1),
])
def test_reply_retry_decisions(tmp_path, event, code, advice, expected):
    seen = []

    class Gateway(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            seen.append(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
            if len(seen) > 1:
                send_json(self, 200, {"status": "completed", "output": [say("recovered")],
                                      "usage": {"input_tokens": 10, "output_tokens": 2}})
                return
            error = {"code": code, "message": "fixture"}
            if advice is not None:
                error["retry_after_ms"] = advice
            if event == "json":
                send_json(self, 200, {"error": error})
                return
            payload = {"type": event, "error": error}
            if event == "response.failed":
                payload = {"type": event, "response": {"status": "failed", "error": error}}
            data = ("data: " + json.dumps(payload) + "\n\n").encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

    with ThreadingHTTPServer(("127.0.0.1", 0), Gateway) as server:
        worker = threading.Thread(target=server.serve_forever, args=(0.02,), daemon=True)
        worker.start()
        try:
            task = make_session(tmp_path, f"http://127.0.0.1:{server.server_port}", auth="none",
                                stream=event != "json", retry_budget_s=0.05, stream_max_retries=1,
                                request_max_retries=0)
            result = load_runtime(task).Agent(task).run()
        finally:
            server.shutdown()
            worker.join()
    assert len(seen) == expected
    assert all(request == seen[0] for request in seen)
    assert result == int(expected == 1)
    if expected == 2:
        assert meta(task)["finish_summary"] == "recovered"
