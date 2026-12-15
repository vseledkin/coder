"""Exercise interactive Windows image references with a local Linux converter."""

import base64
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

PNG = b"\x89PNG\r\n\x1a\n" + b"image probe"
PATHS = [
    r"C:\Users\me\Pictures\shot.png",
    "C:/Users/me/Pictures/shot.png",
    r"d:\Pictures\shot.PNG",
    r"Z:\Pictures\shot.png",
    r"\\wsl$\Ubuntu\home\me\shot.png",
    r"\\wsl.localhost\Ubuntu\home\me\shot.png",
    r"\\server\share\shot.png",
    "//server/share/shot.png",
    r"C:\Pictures\$draft\(old)\shot.png",
]
SPACED = r"C:\Pictures\more screenshots\shot.png"
MISSING = r"C:\Pictures\missing.png"


class Provider(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        data = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        self.server.seen.append(data["input"][-1]["content"])
        reply = {"type": "message", "role": "assistant",
                 "content": [{"type": "output_text", "text": "ok"}]}
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.end_headers()
        self.wfile.write(json.dumps({"status": "completed", "output": [reply]}).encode())


def check(folder, server):
    binary = Path(os.environ["CODER_BIN"]).resolve(strict=True)
    base = f"http://127.0.0.1:{server.server_port}"
    (folder / "config.json").write_text(json.dumps({
        "api_base": base, "model": "custom", "stream": False, "status_line": False,
    }))
    (folder / "test.png").write_bytes(PNG)
    # A failed Windows conversion must never attach a different local file.
    (folder / "C:Picturesmissing.png").write_bytes(PNG)
    converter = folder / "wslpath"
    converter.write_text(r'''#!/bin/sh
test "$1" = "-a" && test "$2" = "-u" && test "$#" = 3 || exit 1
printf '%s\n' "$3" >> seen
case "$3" in
    *missing.png) exit 1 ;;
esac
printf '%s\n' "$HOME/test.png"
''')
    converter.chmod(0o700)
    cases = [(q + p + q, p) for q in ["", "'", '"'] for p in PATHS]
    cases += [(q + SPACED + q, SPACED) for q in ["'", '"']]
    cases.append((MISSING, MISSING))
    prompts = "".join(f"explain {name} please\n" for name, _ in cases)
    subprocess.run(
        [binary, "--allow-bash"], cwd=folder,
        env={"HOME": str(folder), "CODER_HOME": str(folder), "PATH": f"{folder}:/usr/bin:/bin"},
        text=True, input=prompts + "/quit\n", capture_output=True, timeout=45, check=True,
    )
    assert len(server.seen) == len(cases), len(server.seen)
    for parts, (name, raw) in zip(server.seen, cases):
        assert parts[0]["text"].endswith(f"explain {name} please")
        if raw == MISSING:
            assert len(parts) == 1, parts
        else:
            assert len(parts) == 2, (name, parts)
            assert parts[1]["image_url"] == "data:image/png;base64," + base64.b64encode(PNG).decode()
    assert (folder / "seen").read_text().splitlines() == [p for _, p in cases]
    print(f"Verified {len(cases)} Linux image requests with simulated wslpath.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp, ThreadingHTTPServer(("127.0.0.1", 0), Provider) as srv:
        srv.seen = []
        thread = threading.Thread(target=srv.serve_forever, daemon=True)
        thread.start()
        try:
            check(Path(tmp), srv)
        finally:
            srv.shutdown()
            thread.join()
