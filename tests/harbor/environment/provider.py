"""Check benchmark transport and return a deterministic two-call task."""

from http.server import BaseHTTPRequestHandler, HTTPServer
import json


class Fixture(BaseHTTPRequestHandler):
    workdir = "/app"
    user = "runner"

    def do_POST(self):
        data = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        scenario = self.path.split("/")[1]
        assert scenario in ("bench", "partial", "quoted", "zero", "unpriced", "turncap", "costcap")
        assert self.path == f"/{scenario}/v1/responses"
        assert data["stream"] is False and "prompt_cache_key" not in data
        assert "session_id" not in self.headers and "authorization" not in self.headers
        assert data["model"] == ("unpriced-local" if scenario == "unpriced" else "gpt-6-astra")
        assert data["reasoning"]["effort"] == "high"
        task = data["input"][0]["content"][0]["text"]
        assert task == (f"<environment>\ncwd: {self.workdir} (the task's container; you are {self.user})\n"
                        "</environment>\n\nCreate answer.txt in the working directory with the single word done.\n")
        assert data["parallel_tool_calls"] is False
        if len(data["input"]) == 1:
            item = {"type": "function_call", "name": "bash", "call_id": "check",
                    "arguments": json.dumps({"command": "printf done > answer.txt && cat answer.txt"})}
        else:
            result = next(v for v in data["input"] if v["type"] == "function_call_output")
            assert result["call_id"] == "check" and "done" in result["output"]
            item = {"type": "message", "role": "assistant",
                    "content": [{"type": "output_text", "text": "Task completed."}]}
        reasoning = {"type": "reasoning", "encrypted_content": "do-not-replay", "summary": []}
        assert all(v.get("type") != "reasoning" for v in data["input"])
        response = {"status": "completed", "output": [reasoning, item]}
        if scenario == "zero":
            response["usage"] = {"input_tokens": 0, "output_tokens": 0}
        elif len(data["input"]) == 1 or scenario in ("bench", "unpriced"):
            response["usage"] = {"input_tokens": 100, "input_tokens_details": {"cached_tokens": 10},
                                 "output_tokens": 20}
        elif scenario == "quoted":
            response["usage"] = {"cost_usd": 0.005}
        # In the partial trial the final response carries no accounting data.
        payload = json.dumps(response).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)


if __name__ == "__main__":
    HTTPServer(("127.0.0.1", 8042), Fixture).serve_forever()
