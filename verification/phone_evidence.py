"""Observe v2 over real local pipes. Emit only numeric, fixture-local labels."""

import http.client
import json
import os
import select
import signal
import socket
import subprocess
import sys
import tempfile
import uuid
from contextlib import ExitStack, contextmanager
from pathlib import Path


def require(condition, label):
    if not condition:
        raise SystemExit(f"Phone v2: {label}")


def string(obj, key):
    value = obj[key]
    require(isinstance(value, str), f"invalid {key}")
    return value


def token(obj, key):
    value = string(obj, key)
    require(value, f"empty {key}")
    return value


def route(obj):
    return token(obj, "workspace"), token(obj, "session")


def summary(obj):
    return (*route(obj), token(obj, "path"), string(obj, "title"))


@contextmanager
def host(binary, cwd, home, ledger, provider=None):
    env = {"HOME": str(home), "CODER_HOME": str(ledger), "PATH": "/usr/bin:/bin"}
    args = [binary]
    if provider is not None:
        address, port = provider.getsockname()
        require(address == "127.0.0.1" and port > 0, "nonlocal provider")
        base = f"http://127.0.0.1:{port}"
        env.update(CODER_AUTH_BASE=base, NO_PROXY="*")
        args.extend(["--provider", "openai-responses", "--api-base", base,
                     "--auth", "none", "--model", "phone-fixture"])
    with subprocess.Popen(
        [*args, "serve", "--stdio"], cwd=cwd, env=env, start_new_session=True,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
    ) as proc:
        try:
            yield Client(proc, provider, home)
            if provider is not None:
                # Crash the isolated host and its worker while HTTP is held open.
                require(proc.poll() is None, "premature host exit")
                os.killpg(proc.pid, signal.SIGKILL)
                require(proc.wait() == -signal.SIGKILL and not proc.stdout.read(1),
                        "unexpected output at restart")
                return
            proc.stdin.close()
            require(not proc.stdout.read(1), "unsolicited output")
            require(proc.wait() == 0, "unsuccessful shutdown")
        finally:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)


class Client:
    def __init__(self, proc, provider, home):
        self.proc = proc
        self.provider = provider
        self.home = home

    def read(self):
        line = self.proc.stdout.readline(65538)
        require(line.endswith(b"\n") and len(line) <= 65537, "stdio framing")
        return json.loads(line.decode("utf-8"))

    def request(self, kind, body, expected, *, request_id=None, scope=None):
        require(kind != "turn.send" or self.provider is not None, "unisolated turn")
        ident = request_id or str(uuid.uuid4()).upper()
        frame = {"v": 2, "type": kind, "id": ident, "body": body}
        if scope:
            frame.update(workspace=scope[0], session=scope[1])
        self.proc.stdin.write(json.dumps(frame).encode() + b"\n")
        self.proc.stdin.flush()
        reply = self.read()
        require(type(reply["v"]) is int and reply["v"] == 2 and reply["id"] == ident
                and isinstance(reply["body"], dict), f"{kind} envelope")
        if scope:
            require(route(reply) == scope, f"{kind} route")
        result = reply["body"]
        if reply["type"] == "error":
            token(result, "code")
            string(result, "message")
            return None
        if kind == "turn.send":
            return reply
        require(reply["type"] == expected, f"{kind} response type")
        if expected == "session.created":
            require(route(reply) == route(result), "creation route")
        return result

    def hello(self, paths):
        body = self.request("hello", {}, "hello")
        require(body is not None and Path(token(body, "home")).is_absolute(), "hello home")
        if self.provider is not None:
            require(body["home"] == str(self.home) and body.get("bash") is False,
                    "ambiguous host isolation")
        caps = body["capabilities"]
        require(isinstance(caps, list) and all(isinstance(c, str) for c in caps), "capabilities")
        require("directory.create" in caps, "missing folder capability")
        return [0, paths.get(token(body, "launch"), 0)]

    def pages(self, kind, expected, *, scope=None, **params):
        offset = 0
        for _ in range(16):  # even one row per page suffices for this tiny fixture
            body = self.request(kind, dict(params, offset=offset), expected, scope=scope)
            if body is None:
                require(not offset, f"{kind} page error")
                yield None
                return
            require(isinstance(body["entries"], list), f"{kind} entries")
            yield body
            next_offset = body["next"]
            if next_offset is None:
                return
            require(type(next_offset) is int and next_offset > offset, f"{kind} offset")
            offset = next_offset
        raise SystemExit("Phone v2: pagination did not terminate")

    def picker(self, root, paths):
        entries = []
        for page in self.pages("directory.list", "directory", path=str(root), hidden=False):
            require(page is not None and page["path"] == str(root)
                    and page["parent"] == str(root.parent), "directory listing")
            token(page, "handle")
            for item in page["entries"]:
                path = token(item, "path")
                require(path == str(root / token(item, "name")) and Path(path).parent == root,
                        "directory child")
                entries.append(paths.get(path, 0))
        return [1, len(entries), *sorted(entries)]

    def resolve(self, path):
        body = self.request("directory.resolve", {"path": str(path)}, "directory")
        require(body is not None and body["path"] == str(path)
                and body.get("parent") in (None, str(path.parent)), "directory resolution")
        return token(body, "handle")

    def attach(self, workspace, session, saved):
        scope = (saved[workspace - 1][0], saved[session - 1][1])
        row = [3, workspace, session]
        count = 0
        for page in self.pages("session.attach", "session.attached", scope=scope):
            if page is None:
                return row + [0]
            count += len(page["entries"])
        return row + [1, count]

    def inventory(self, saved):
        entries = []
        for page in self.pages("session.list", "sessions"):
            require(page is not None, "session list")
            entries.extend(map(summary, page["entries"]))
        return [4, len(entries), *(entries.count(s) for s in saved)]


def hold_request(listener, stack, texts):
    conn, peer = listener.accept()
    stack.enter_context(conn)
    require(peer[0] == "127.0.0.1", "unexpected provider peer")
    with conn.makefile("rb") as stream:
        require(stream.readline(4096) == b"POST /responses HTTP/1.1\r\n", "provider request")
        headers = http.client.parse_headers(stream)
        size = int(headers["Content-Length"])
        require(0 < size <= 8_388_608 and "Authorization" not in headers
                and "X-Api-Key" not in headers, "provider isolation")
        body = json.loads(stream.read(size))
    labels = [n for n, text in texts.items() if text in json.dumps(body["input"])]
    require(body["model"] == "phone-fixture" and len(labels) == 1, "provider input")
    conn.sendall(b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\n\r\n")
    return [9, *labels]


def jobs(binary, cwd, home, ledger, paths, saved):
    rows = []
    scopes = {n: saved[n - 1][:2] for n in (1, 3)}
    require(scopes[1][0] == scopes[3][0] and scopes[1] != scopes[3], "shared workspace")
    ids = {n: str(uuid.uuid4()).upper() for n in (1, 2, 3)}
    texts = {n * 11: f"phone-fixture-{uuid.uuid4()}" for n in ids}
    states = {"accepted": 1, "progress": 2, "stopped": 3, "interrupted": 4}
    seen = {}

    def snapshot(frame, session, job=None):
        seq, body = frame["seq"], frame["body"]
        number = next(n for n, ident in ids.items() if ident == frame["id"])
        require(type(frame["v"]) is int and frame["v"] == 2 and route(frame) == scopes[session]
                and (job is None or number == job) and type(seq) is int and seq > 0,
                "job envelope")
        token(body, "activity")
        text = string(body, "text")
        label = next(n for n, t in texts.items() if t == text)
        old = seen.get(number)
        require(not old or seq > old["seq"] or old == frame, "changed or stale snapshot")
        seen[number] = frame
        rows.append([5, 1, session, number, states[frame["type"]], seq, label,
                     len(string(body, "answer"))])

    def send(session, job, text):
        reply = client.request("turn.send", {"text": texts[text]}, None,
                               request_id=ids[job], scope=scopes[session])
        if reply is None:
            rows.append([6, 1])
        else:
            snapshot(reply, session, job)

    def cancel(session):
        body = client.request("turn.cancel", {"job": ids[2]}, "cancel.requested",
                              scope=scopes[session])
        if body is None:
            rows.append([6, 2])
        else:
            require(body["job"] == ids[2], "cancel target")
            rows.append([7, 2])
            snapshot(client.read(), session, 2)

    def histories():
        for session, scope in scopes.items():
            entries = [item for page in client.pages("session.attach", "session.attached",
                                                    scope=scope) for item in page["entries"]]
            rows.append([8, 1, session, len(entries)])
            for item in entries:
                snapshot(item, session)

    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener, ExitStack() as stack:
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        for epoch in range(3):
            with host(binary, cwd, home, ledger, listener) as client:
                require(client.hello(paths) == [0, paths[str(cwd)]], "restart launch")
                if epoch == 0:
                    send(1, 1, 11)
                    snapshot(client.read(), 1, 1)
                    rows.append(hold_request(listener, stack, texts))
                    send(1, 1, 11)
                    send(3, 2, 22)
                    send(3, 2, 22)
                    send(3, 2, 33)
                    send(1, 2, 22)
                    cancel(1)
                    cancel(3)
                    send(3, 3, 33)
                elif epoch == 1:
                    snapshot(client.read(), 3, 3)
                    rows.append(hold_request(listener, stack, texts))
                histories()
                if epoch == 1:
                    send(1, 1, 11)
                    send(3, 3, 33)
            require(not select.select([listener], [], [], 0)[0], "extra provider execution")
    return rows


def create_folders(client, root, stale):
    parent = root / "new-folders"
    parent.mkdir()
    (parent / "file").write_bytes(b"keep")
    (parent / "link").symlink_to(root / "missing")
    handle = client.resolve(parent)
    row = [10]

    def attempt(name, **extra):
        body = dict(handle=handle, name=name, hidden=False)
        body.update(extra)
        result = client.request("directory.create", body, "directory")
        row.append(int(result is not None))
        if result is not None:
            child = parent / name
            require(result["path"] == str(child) and result["parent"] == str(parent)
                    and token(result, "handle") != handle and result["entries"] == []
                    and result["next"] is None and child.is_dir() and not child.is_symlink()
                    and not child.stat().st_mode & 0o077, "unexpected new directory")

    attempt("New folder ✓")
    attempt("New folder ✓")
    attempt("file")
    attempt("link")
    attempt("stale", handle=stale)
    for name in ("", ".", "..", "../escape", "dir/sub", " x", "x ", "a\n", "a\0b",
                 "x\u202ey", "x" * 256):
        attempt(name)
    attempt("bad-flag", hidden=1)
    attempt("unexpected-path", path=str(root))
    attempt("unknown-handle", handle=str(uuid.uuid4()))
    attempt("x" * 255)
    require(set(p.name for p in parent.iterdir()) == {"New folder ✓", "file", "link", "x" * 255}
            and (parent / "file").read_bytes() == b"keep" and (parent / "link").is_symlink()
            and not any((root / name).exists() for name in ("escape", "missing", "retired/stale",
                                                             "picker/replace/stale")),
            "unsafe folder mutation")
    return row


def observe(binary, root):
    home, ledger, other = root / "home", root / "ledger", root / "other"
    start, restart = root / "launch", root / "restart"
    picker = root / "picker"
    folders = [picker / name for name in ("first", "second", "replace")]
    for path in (home, ledger, other, start, restart, picker, *folders):
        path.mkdir(mode=0o700)
    (picker / "file").touch()
    (folders[1] / "nested").mkdir()
    paths = {str(p): i for i, p in enumerate(folders, 1)}
    paths.update({str(start): 10, str(restart): 20})
    rows, saved = [], []
    ids = {i: str(uuid.uuid4()).upper() for i in range(1, 5)}
    workspaces, sessions = {}, {}
    with host(binary, start, home, ledger) as client:
        rows.append(client.hello(paths))
        rows.append(client.picker(picker, paths))
        handles = {i: client.resolve(p) for i, p in enumerate(folders, 1)}

        def create(request, folder):
            body = client.request("session.create", {"handle": handles[folder]},
                                  "session.created", request_id=ids[request])
            row = [2, request, folder]
            if body is None:
                rows.append(row + [0])
                return None
            item = summary(body)
            workspace, session, path, _ = item
            rows.append(row + [1, paths.get(path, 0),
                               workspaces.setdefault(workspace, len(workspaces) + 1),
                               sessions.setdefault(session, len(sessions) + 1)])
            return item

        saved.append(create(1, 1))
        require(create(1, 1) == saved[0], "changed retry response")
        create(1, 2)
        saved.append(create(2, 2))
        saved.append(create(3, 1))
        require(all(saved), "missing fresh session")
        # Keep the old inode alive so replacement cannot reuse its identity.
        folders[2].rename(root / "retired")
        folders[2].mkdir()
        create(4, 3)
        creations = create_folders(client, root, handles[3])
        rows.append(client.attach(1, 1, saved))
        rows.append(client.attach(2, 1, saved))
        rows.append(client.inventory(saved))
    with host(binary, restart, home, ledger) as client:
        rows.append(client.hello(paths))
        rows.append(client.inventory(saved))
        rows.append(client.attach(2, 2, saved))
        rows.append(client.attach(1, 3, saved))
    with host(binary, restart, home, other) as client:
        rows.append(client.hello(paths))
        rows.append(client.inventory(saved))
    return rows + [creations] + jobs(binary, restart, home, ledger, paths, saved)


def timeout(*_):
    raise SystemExit("Phone v2: stdio timeout")


if __name__ == "__main__":
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(60)
    try:
        with tempfile.TemporaryDirectory(prefix="phone-v2-") as tmp:
            rows = observe(Path(sys.argv[1]).resolve(), Path(tmp).resolve())
        print(json.dumps(rows, separators=(",", ":")))
    except Exception:
        raise SystemExit("Phone v2: invalid reply or local process failure") from None
