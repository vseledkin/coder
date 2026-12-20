"""Observe single-Mac release steps. Never invoke real Apple, Git or Keychain tools."""

import contextlib
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import tomllib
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
    calls = []
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        base = root / "private release"
        version = tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
        work = base / f"v{version}-arm64"
        work.mkdir(parents=True)
        source = root / "coder"
        source.write_bytes(b"\x7fELF" + MACH if fault == "wrong-arch" else MACH)
        build = {"binary": str(source), "sha256": mac.gate.digest(source),
                 "tag_object": "a" * 40, "commit": "b" * 40}
        if fault == "link":
            source.rename(root / "original")
            source.symlink_to(root / "original")
        if fault == "digest":
            build["sha256"] = "0" * 64
        mac.save(base / "macos.json", {"team": TEAM, "profile": "fixture"})
        mac.save(work / "build.json", build)
        checkout = Path.cwd()
        if operation == "release":
            checkout = root / "source"
            independent = checkout / "target/dist/licenses-aarch64-apple-darwin.txt"
            independent.parent.mkdir(parents=True)
            for name in ("Cargo.toml", "deny.toml", *mac.dist.NOTICES):
                shutil.copyfile(name, checkout / name)
            notices = b"Coder: licenses and notices for aarch64-apple-darwin\nfixture\n"
            independent.write_bytes(notices)
            (work / "DEPENDENCY_LICENSES.txt").write_bytes(b"different" if fault == "licenses" else notices)
        signed = work / "signed"
        if operation == "notarize" and fault != "missing-copy":
            signed.mkdir()
            (signed / "coder").write_bytes(SIGNED)
            mac.save(signed / "record.json", {"build": build, "sha256": hashlib.sha256(SIGNED).hexdigest()})
            if fault == "uncertain":
                mac.save(signed / "upload-started.json", {})
        env = {"HOME": str(root), "CODER_RELEASE_DIR": str(base)}
        argv = ["tool", operation]
        if fault == "no-dir":
            del env["CODER_RELEASE_DIR"]
        if fault == "parameter":
            env["CODER_RELEASE_DIR"] = str(root / "unused")
            argv += ["--release-dir", str(base)]
        if fault == "insecure":
            base.chmod(0o755)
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
                elif cmd[1] == "rev-parse":
                    stdout = b"b" * 40 if cmd[2].endswith("^{commit}") else b"a" * 40
                    if fault == "wrong-tag":
                        stdout = b"c" * 40
                elif cmd[1] == "diff":
                    if fault == "changed-source":
                        raise subprocess.CalledProcessError(1, cmd)
                else:
                    raise AssertionError("Unexpected git request")
            elif cmd[0] == "/usr/bin/security":
                assert operation != "notarize"
                stdout = f'  1) {"A" * 40} "Developer ID Application: Fixture ({TEAM})"\n'.encode()
                if fault == "ambiguous":
                    stdout *= 2
            elif cmd[0] == "/usr/bin/codesign":
                binary = Path(cmd[-1])
                if cmd[1] == "--force":
                    assert operation in ("sign", "sign-and-notarize", "release") and binary != source and not binary.samefile(source)
                    assert binary.read_bytes() == MACH and binary.parent.stat().st_mode & 0o077 == 0
                    assert "--timestamp" in cmd and cmd[cmd.index("--options") + 1] == "runtime"
                    assert cmd[cmd.index("--identifier") + 1] == "com.vseledkin.coder"
                    calls.append("sign")
                    binary.write_bytes(SIGNED)
                elif cmd[1] == "--verify":
                    assert "--strict" in cmd and TEAM in cmd[-2] and "com.vseledkin.coder" in cmd[-2]
                    online = "--check-notarization" in cmd
                    assert online == (" and notarized" in cmd[-2])
                    if online:
                        calls.append("online")
                    if fault == "bad-signature" or (online and fault == "offline"):
                        raise subprocess.CalledProcessError(1, cmd)
                else:
                    assert cmd[1] == "-dv"
                    stderr = b"(runtime)" if fault == "timestamp" else b"(runtime)\nTimestamp=test"
            elif cmd[:2] == ["/usr/bin/xcrun", "notarytool"]:
                assert operation in ("notarize", "sign-and-notarize", "release")
                assert cmd[cmd.index("--keychain-profile") + 1] == "fixture"
                calls.append(cmd[2])
                if cmd[2] == "submit":
                    assert "--no-wait" in cmd
                    with zipfile.ZipFile(cmd[3]) as z:
                        assert z.namelist() == ["coder"] and z.read("coder") == SIGNED
                    stdout = json.dumps({"id": ID}).encode()
                else:
                    assert cmd[2:4] == ["wait", ID]
                    if fault == "changed":
                        (signed / "coder").write_bytes(b"replaced")
                    if fault == "interrupted" and calls.count("wait") == 1:
                        raise subprocess.TimeoutExpired(cmd, 1)
                    status = {"invalid": "Invalid", "pending": "In Progress"}.get(fault, "Accepted")
                    stdout = json.dumps({"id": ID[:-1] + "2" if fault == "receipt" else ID,
                                         "status": status}).encode()
            else:
                raise AssertionError("Unexpected external command")
            return subprocess.CompletedProcess(cmd, 0, stdout, stderr)

        with (
            contextlib.chdir(checkout), patch.dict(os.environ, env, clear=True), patch.object(sys, "platform", "darwin"),
            patch.object(mac.platform, "machine", return_value="arm64"),
            patch.object(sys, "argv", argv),
            patch("builtins.input", side_effect=AssertionError("Unexpected prompt")),
            patch.object(subprocess, "run", tool), contextlib.redirect_stdout(io.StringIO()),
        ):
            try:
                if fault == "interrupted":
                    try:
                        mac.main()
                    except subprocess.TimeoutExpired:
                        pass
                    else:
                        raise AssertionError("Expected an interrupted wait")
                mac.main()
                if fault in ("repeat", "tamper"):
                    if operation == "release":
                        sidecar = next((work / "assets").glob("*.sha256"))
                        if fault == "tamper":
                            sidecar.write_text("changed")
                        first = sidecar.read_bytes()
                    mac.main()
                    if operation == "release":
                        assert sidecar.read_bytes() == first
            except (mac.InvalidArchive, subprocess.CalledProcessError):
                success = False
            else:
                success = True
        if operation == "sign":
            assert signed.is_dir() == success and "submit" not in calls
        if success and operation != "macos-preflight":
            assert (signed / "coder").read_bytes() == SIGNED and source.read_bytes() == MACH
            if operation != "sign":
                assert calls[-1] == "online" and (signed / "result.json").is_file()
        assert calls.count("submit") <= 1 and calls.count("sign") <= 1
        if operation == "release":
            assets = work / "assets"
            if success:
                assert len(list(assets.iterdir())) == 2
                with contextlib.chdir(checkout):
                    mac.gate.verify(next(assets.glob("*.tar.gz")), "aarch64-apple-darwin",
                                    signed / "coder", independent)
            elif fault == "tamper":
                assert sidecar.read_text() == "changed"
            else:
                assert not assets.exists()
            return [calls.count("sign"), calls.count("submit"), int(success)]
        if operation in ("macos-preflight", "sign-and-notarize"):
            return [calls.count(k) for k in ("sign", "submit", "wait", "online")] + [int(success)]
        return [int(bool(calls)), int(success)]


if __name__ == "__main__":
    os.umask(0o077)
    rows = [observe("sign", fault) for fault in (
        "ok", "ci", "dirty", "tag", "changed-source", "link", "wrong-arch", "digest", "ambiguous", "no-dir",
        "bad-signature", "timestamp",
    )]
    rows += [observe("notarize", fault) for fault in (
        "ok", "ci", "link", "digest", "bad-signature", "missing-copy", "invalid", "pending", "receipt",
        "offline", "changed",
    )]
    rows += [observe("notarize", "uncertain"), observe("macos-preflight", "parameter")]
    rows += [observe("sign-and-notarize", fault) for fault in (
        "ok", "insecure", "wrong-tag", "bad-signature", "interrupted", "repeat",
    )]
    rows += [observe("release", fault) for fault in (
        "ok", "licenses", "bad-signature", "invalid", "offline", "changed", "repeat", "tamper",
    )]
    print(json.dumps(rows, separators=(",", ":")))
