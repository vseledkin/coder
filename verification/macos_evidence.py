"""Observe single-Mac release steps. Never invoke real Apple, Git or Keychain tools."""

import contextlib
import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import macos_release as mac

TEAM = "TESTONLY00"
ID = "00000000-0000-4000-8000-000000000001"
MACH = bytes.fromhex("cffaedfe0c0000010000000002000000")
SIGNED = MACH + b"test signature"


def observe(operation, fault):
    sign = operation == "sign"
    calls = []
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        source = root / "coder"
        original = MACH if sign else SIGNED
        source.write_bytes(original)
        if fault == "link":
            source.rename(root / "original")
            source.symlink_to(root / "original")
        elif fault == "wrong-arch":
            source.write_bytes(b"\x7fELF" + original)
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        if fault == "digest":
            digest = "0" * 64
        env = {"HOME": str(root), "APPLE_TEAM_ID": TEAM, "NOTARY_PROFILE": "fixture",
               "SIGNED_COPY": str(source), "SIGNED_SHA256": digest,
               "UNSIGNED_BINARY": str(source), "UNSIGNED_SHA256": digest}
        if fault == "ci":
            env["CI"] = "true"

        def tool(cmd, **kwargs):
            stdout, stderr = b"", b""
            if cmd[0] == "git":
                if cmd[1] == "status":
                    stdout = b"modified" if fault == "dirty" else b""
                elif cmd[1] == "verify-tag":
                    if fault == "tag":
                        raise subprocess.CalledProcessError(1, cmd)
                elif cmd[1] == "diff":
                    if fault == "changed-source":
                        raise subprocess.CalledProcessError(1, cmd)
                else:
                    raise AssertionError("Unexpected git request")
            elif cmd[0] == "/usr/bin/security":
                assert sign
                stdout = f'  1) {"A" * 40} "Developer ID Application: Fixture ({TEAM})"\n'.encode()
                if fault == "ambiguous":
                    stdout *= 2
            elif cmd[0] == "/usr/bin/codesign":
                binary = Path(cmd[-1])
                if cmd[1] == "--force":
                    assert sign and binary != source and not binary.samefile(source)
                    assert binary.read_bytes() == MACH and binary.parent.stat().st_mode & 0o077 == 0
                    assert "--timestamp" in cmd and cmd[cmd.index("--options") + 1] == "runtime"
                    assert cmd[cmd.index("--identifier") + 1] == "com.vseledkin.coder"
                    calls.append("sign")
                    binary.write_bytes(SIGNED)
                elif cmd[1] == "--verify":
                    assert "--strict" in cmd and TEAM in cmd[-2] and "com.vseledkin.coder" in cmd[-2]
                    online = "--check-notarization" in cmd
                    assert online == (" and notarized" in cmd[-2]) == ("wait" in calls)
                    if online:
                        calls.append("online")
                    if fault == "bad-signature" or (online and fault == "offline"):
                        raise subprocess.CalledProcessError(1, cmd)
                else:
                    assert cmd[1] == "-dv"
                    stderr = b"(runtime)" if fault == "timestamp" else b"(runtime)\nTimestamp=test"
            elif cmd[:2] == ["/usr/bin/xcrun", "notarytool"]:
                assert not sign and cmd[cmd.index("--keychain-profile") + 1] == "fixture"
                calls.append(cmd[2])
                if cmd[2] == "submit":
                    assert "--no-wait" in cmd
                    with zipfile.ZipFile(cmd[3]) as z:
                        assert z.namelist() == ["coder"] and z.read("coder") == SIGNED
                    stdout = json.dumps({"id": ID}).encode()
                else:
                    assert cmd[2:4] == ["wait", ID]
                    if fault == "changed":
                        source.write_bytes(b"replaced")
                    status = {"invalid": "Invalid", "pending": "In Progress"}.get(fault, "Accepted")
                    stdout = json.dumps({"id": ID[:-1] + "2" if fault == "receipt" else ID,
                                         "status": status}).encode()
            else:
                raise AssertionError("Unexpected external command")
            return subprocess.CompletedProcess(cmd, 0, stdout, stderr)

        with (
            patch.dict(os.environ, env, clear=True), patch.object(sys, "platform", "darwin"),
            patch.object(mac.platform, "machine", return_value="arm64"),
            patch.object(sys.stdin, "isatty", return_value=True), patch.object(sys, "argv", ["tool", operation]),
            patch("builtins.input", return_value="NO" if fault == "denied" else "SIGN" if sign else "SUBMIT"),
            patch.object(subprocess, "run", tool), contextlib.redirect_stdout(io.StringIO()),
        ):
            try:
                mac.main()
            except (mac.InvalidArchive, subprocess.CalledProcessError):
                success = False
            else:
                success = True
        if sign:
            copies = list(root.glob("coder-signed-*/coder"))
            assert len(copies) == int(success)
            if success:
                assert copies[0].read_bytes() == SIGNED and source.read_bytes() == original
        elif success:
            assert calls == ["submit", "wait", "online"] and source.read_bytes() == original
            assert len(list(root.glob("notary-*.json"))) == 2
        assert calls.count("submit") <= 1 and calls.count("sign") <= 1
        return [int(bool(calls)), int(success)]


if __name__ == "__main__":
    rows = [observe("sign", fault) for fault in (
        "ok", "ci", "dirty", "tag", "changed-source", "link", "wrong-arch", "digest", "ambiguous", "denied",
        "bad-signature", "timestamp",
    )]
    rows += [observe("notarize", fault) for fault in (
        "ok", "ci", "link", "digest", "bad-signature", "denied", "invalid", "pending", "receipt",
        "offline", "changed",
    )]
    print(json.dumps(rows, separators=(",", ":")))
