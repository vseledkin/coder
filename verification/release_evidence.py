"""Exercise the real archive and approval checks. No network or maintainer keys.

GitHub, Apple and Git trust decisions are simulated here, never in the gate.
A disposable key exercises actual OpenSSH signing and verification.
"""

import argparse
import contextlib
import hashlib
import io
import json
import plistlib
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import dist
import release_gate as gate

SHA = "a" * 40
TAG = "v" + tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
TARGETS = (
    "x86_64-unknown-linux-gnu",
    "aarch64-unknown-linux-gnu",
    "aarch64-apple-darwin",
)


def package(root, target):
    arch = target.startswith("aarch64")
    if target.endswith("darwin"):
        cpu = 0x0100000C if arch else 0x01000007
        data = b"\xcf\xfa\xed\xfe" + cpu.to_bytes(4, "little") + bytes(4) + b"\x02\0\0\0"
    else:
        data = b"\x7fELF\x02\x01" + bytes(10) + b"\x03\0" + (183 if arch else 62).to_bytes(2, "little")
    report = f"Coder: licenses and notices for {target}\nfixture\n"
    (root / f"licenses-{target}.txt").write_text(report)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        stage = Path(tmp)
        (stage / "coder").write_bytes(data)
        info = Path("scripts/voice-info.plist").read_bytes() if target.endswith("darwin") else b""
        (stage / "coder-voice").write_bytes(data + b"voice" + info)
        (stage / "DEPENDENCY_LICENSES.txt").write_text(report)
        with contextlib.redirect_stdout(io.StringIO()):
            dist.archive(target, root / "assets", stage, stage / "coder", stage / "coder-voice")


def change(archive, fault):
    buf = io.BytesIO()
    with tarfile.open(archive, "r:gz") as src, tarfile.open(fileobj=buf, mode="w:gz") as out:
        for entry in src:
            data = src.extractfile(entry).read()
            if entry.name.endswith("/coder"):
                if fault == "private":
                    data += b"/Users/tester/project"
                elif fault == "extra":
                    out.addfile(entry, io.BytesIO(data))
                elif fault == "replace":
                    data += b"different"
                entry.size = len(data)
            if entry.name.endswith("/coder-voice"):
                if fault == "voice-missing":
                    continue
                if fault == "voice-arch":
                    # Change only the Mach-O CPU field, leaving the microphone purpose intact.
                    data = data[:4] + (0x01000007).to_bytes(4, "little") + data[8:]
                if fault == "purpose":
                    data = data.replace(b"NSMicrophoneUsageDescription", b"XSMicrophoneUsageDescription")
                if fault == "voice-mode":
                    entry.mode = 0o644
                if fault == "voice-private":
                    data += b"/Users/tester/project"
                    entry.size = len(data)
            out.addfile(entry, io.BytesIO(data))
    archive.write_bytes(buf.getvalue())
    archive.with_name(archive.name + ".sha256").write_text(f"{gate.digest(archive)}  {archive.name}\n")


def observe(args, fault):
    assets = sorted(args.assets.iterdir())
    if fault in ("extra", "private", "replace"):
        change(assets[0], fault)
    if fault.startswith("voice-") or fault == "purpose":
        change(assets[0], fault)
    if fault == "intel":
        extra = args.assets / f"coder-{TAG[1:]}-x86_64-apple-darwin.tar.gz"
        extra.write_bytes(assets[0].read_bytes())
    if fault == "checksum":
        assets[1].write_text("not a checksum")
    draft = {
        "draft": fault != "published",
        "tag_name": TAG,
        "prerelease": False,
        "name": TAG,
        "body": "revised" if fault == "notes" else "reviewed",
        "target_commitish": SHA,
        "assets": [
            {
                "id": i,
                "name": p.name,
                "size": p.stat().st_size,
                "state": "uploaded",
                "digest": "sha256:" + hashlib.sha256(p.read_bytes()).hexdigest(),
            }
            for i, p in enumerate(assets)
        ],
    }
    if fault == "missing":
        draft["assets"].pop()

    def api(path):
        if path == "collaborators?per_page=100":
            people = [{"login": "vseledkin", "role_name": "admin"}]
            if fault in ("team", "team-reviewed"):
                people.append({"login": "second", "role_name": "write"})
            return [] if fault == "unknown" else people
        if path.startswith("rulesets?"):
            return [{"id": 1, "target": "tag", "enforcement": "active"}]
        ids = {"licenses.yml": 1, "verification.yml": 2, "release-build.yml": 3}
        if path.startswith("actions/runs/"):
            names = {
                "1": ["licenses"],
                "2": ["Lean model without Rust", "Rust conformance and mutation checks"],
                "3": ["Package x86_64-unknown-linux-gnu", "Package aarch64-unknown-linux-gnu", "attest"],
            }[path.split("/")[2]]
            return {
                "total_count": len(names),
                "jobs": [
                    {
                        "name": n,
                        "head_sha": SHA,
                        "conclusion": "skipped" if fault == "skipped" and n == "attest" else "success",
                    }
                    for n in names
                ],
            }
        if path.startswith("actions/workflows/"):
            name = path.split("/")[2]
            branch = TAG if name == "release-build.yml" else "master"
            result = "cancelled" if fault == "cancel" else "success"
            run = {
                "id": ids[name],
                "run_number": 1,
                "event": "push",
                "status": "completed",
                "conclusion": result,
                "path": ".github/workflows/" + name,
                "head_branch": branch,
                "head_sha": SHA,
            }
            return {"total_count": 1, "workflow_runs": [run]}
        return {
            "immutable-releases": {"enabled": fault != "mutable"},
            "actions/permissions": {"sha_pinning_required": True},
            "actions/permissions/workflow": {
                "default_workflow_permissions": "read",
                "can_approve_pull_request_reviews": False,
            },
            "rules/branches/master?per_page=100": [
                {"type": "non_fast_forward"},
                {"type": "deletion"},
                {
                    "type": "pull_request" if fault != "no-pr" else "other",
                    "parameters": {
                        "required_approving_review_count": int(fault == "team-reviewed"),
                        "required_review_thread_resolution": fault != "unresolved",
                        "dismiss_stale_reviews_on_push": True,
                    },
                },
                {
                    "type": "required_status_checks",
                    "parameters": {
                        "strict_required_status_checks_policy": fault != "relaxed",
                        "required_status_checks": [
                            {"context": "licenses", "integration_id": 0 if fault == "wrong-app" else 15368},
                            {"context": "Lean model without Rust", "integration_id": 15368},
                            {"context": "Rust conformance and mutation checks", "integration_id": 15368},
                        ],
                    },
                },
            ],
            "branches/master": {"protected": True, "commit": {"sha": SHA}},
            "rulesets/1": {
                "bypass_actors": [],
                "conditions": {"ref_name": {"include": ["refs/tags/v*"], "exclude": []}},
                "rules": [{"type": t} for t in ["creation", "update", "deletion"]],
            },
            f"git/ref/tags/{TAG}": {"object": {"sha": "object", "type": "tag"}},
            "git/tags/object": {
                "tag": TAG,
                "object": {"sha": SHA, "type": "commit"},
                "verification": {"verified": fault != "unsigned"},
            },
            "releases/1": draft,
        }[path]

    def platform(*cmd, data=None):
        if cmd[:2] == ("git", "rev-parse"):
            return b"object" if cmd[2] == f"refs/tags/{TAG}" else SHA.encode()
        if cmd[:2] == ("gh", "api"):
            return assets[int(cmd[-1].split("/")[-1])].read_bytes()
        if cmd[0] == "/usr/bin/codesign" and cmd[-1].name == "coder-voice":
            if "--entitlements" in cmd:
                if "--xml" not in cmd:
                    return b"[Dict]\n"
                return plistlib.dumps({"com.apple.security.device.audio-input": fault != "audio"})
            if fault == "helper-signature":
                raise subprocess.CalledProcessError(1, cmd)
        if (
            fault == "mac"
            and cmd[0] == "/usr/bin/codesign"
            or fault == "linux"
            and cmd[:2] == ("gh", "attestation")
        ):
            raise subprocess.CalledProcessError(1, cmd)
        return b""

    with (
        patch.object(gate, "api", api),
        patch.object(gate, "run", platform),
        patch.object(
            subprocess, "run", return_value=argparse.Namespace(stderr=b"(runtime)\nTimestamp=test")
        ),
    ):
        return gate.check_draft(args)


def probe(root):
    args = argparse.Namespace(commit=SHA, assets=root / "assets", licenses=root, draft=1, team="TESTONLY00")
    args.assets.mkdir()
    assert set(TARGETS) == set(tomllib.loads(Path("deny.toml").read_text())["graph"]["targets"])
    for target in TARGETS:
        package(root, target)
    key = root / "fixture"
    gate.run("/usr/bin/ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key)
    signers = root / "allowed"
    signers.write_text("coder-release " + key.with_suffix(".pub").read_text())
    try:
        observe(args, "purpose")
    except gate.InvalidArchive as error:
        if "microphone usage" not in str(error):
            raise
    else:
        raise AssertionError("Accepted an altered microphone purpose string")
    package(root, "aarch64-apple-darwin")
    signature = root / "approval"
    signature.write_bytes(
        gate.run(
            "/usr/bin/ssh-keygen",
            "-Y",
            "sign",
            "-f",
            key,
            "-n",
            "coder-release-v1",
            data=observe(args, "ok"),
        )
    )
    original = {p: p.read_bytes() for p in args.assets.iterdir()}
    try:
        observe(args, "skipped")
    except gate.InvalidArchive as e:
        if "Required job missing" not in str(e):
            raise
    else:
        raise AssertionError("Accepted a workflow with skipped attestation")
    results = []
    for fault in (
        "ok",
        "mutable",
        "unsigned",
        "cancel",
        "published",
        "missing",
        "checksum",
        "extra",
        "private",
        "mac",
        "linux",
        "absent",
        "notes",
        "replace",
        "team-reviewed",
        "team",
        "unknown",
        "no-pr",
        "unresolved",
        "relaxed",
        "wrong-app",
        "voice-missing",
        "voice-arch",
        "voice-mode",
        "voice-private",
        "helper-signature",
        "audio",
        "intel",
    ):
        for path, data in original.items():
            path.write_bytes(data)
        try:
            manifest = observe(args, fault)
            if fault not in ("ok", "notes", "replace", "absent", "team-reviewed"):
                raise AssertionError(f"Pre-approval gate missed: {fault}")
            gate.check_approval(manifest, signers, root / "missing" if fault == "absent" else signature)
        except (gate.InvalidArchive, subprocess.CalledProcessError):
            results.append(0)
        else:
            results.append(1)
    return results


with tempfile.TemporaryDirectory() as tmp:
    print(json.dumps(probe(Path(tmp)), separators=(",", ":")))
