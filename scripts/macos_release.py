"""Explicit local signing and Apple submission. Never build, execute or publish the input."""

import argparse
import fcntl
import hashlib
import json
import os
import platform
import re
import stat
import subprocess
import sys
import tempfile
import tomllib
import zipfile
from pathlib import Path
from uuid import UUID

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dist
import release_gate as gate
from verify_release import RELEASE_TARGETS, InvalidArchive, check_binary, require


def private(path):
    info = path.lstat()
    require(path == path.resolve() and info.st_uid == os.getuid() and not info.st_mode & 0o077,
            "Expected a private, owner-only path without symlinks")
    return path


def read_record(path):
    require(private(path).is_file(), "Expected a regular local record")
    record = json.loads(path.read_text())
    require(isinstance(record, dict), "Invalid local release record")
    return record


def save(path, record):
    # Never replace existing evidence. A partial record blocks a retry rather than duplicating a request.
    with path.open("x") as out:
        json.dump(record, out)
        out.flush()
        os.fsync(out.fileno())


def identity(team):
    require(re.fullmatch("[A-Z0-9]{10}", team), "Expected an Apple Developer Team ID")
    listing = gate.run("/usr/bin/security", "find-identity", "-v", "-p", "codesigning")
    matches = re.findall(
        rf'^\s*\d+\) ([0-9A-Fa-f]{{40}}) "Developer ID Application: .+ \({team}\)"\s*$',
        listing.decode(), re.MULTILINE,
    )
    require(len(matches) == 1, "Expected one valid Developer ID Application identity for the team")
    return matches[0]


def candidate(source, expected, target):
    require(re.fullmatch("[0-9a-f]{64}", expected), "Invalid pinned SHA-256")
    require(private(source).is_file(), "Expected a private regular executable")
    with os.fdopen(os.open(source, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as stream:
        info = os.fstat(stream.fileno())
        require(stat.S_ISREG(info.st_mode) and 0 < info.st_size <= 256 * 1024**2, "Invalid input size")
        data = stream.read(info.st_size + 1)
    require(hashlib.sha256(data).hexdigest() == expected, "Recorded digest mismatch")
    check_binary(data, target)
    return data


def sign(work, data, build, target, team):
    signer = identity(team)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        stage = Path(tmp) / "signed"
        stage.mkdir(mode=0o700)
        binary = stage / "coder"
        binary.write_bytes(data)
        binary.chmod(0o700)
        require(gate.digest(binary) == build["sha256"], "Staged build digest mismatch")
        gate.run("/usr/bin/codesign", "--force", "--timestamp", "--options", "runtime",
                 "--identifier", "com.vseledkin.coder", "--sign", signer, binary)
        gate.check_mac_signature(binary, team, notarized=False)
        check_binary(binary.read_bytes(), target)
        require(gate.digest(private(Path(build["binary"]))) == build["sha256"], "Build changed during signing")
        save(stage / "record.json", {"build": build, "sha256": gate.digest(binary)})
        stage.rename(work / "signed")


def notarytool(action, argument, profile):
    options = ["--no-wait"] if action == "submit" else []
    result = subprocess.run(
        ["/usr/bin/xcrun", "notarytool", action, argument, "--keychain-profile", profile,
         "--output-format", "json", "--no-progress", *options],
        stdin=subprocess.DEVNULL, capture_output=True, timeout=3600, check=False,
    )
    require(result.returncode == 0, "Apple request failed. Check submission history before retrying")
    receipt = json.loads(result.stdout)
    require(isinstance(receipt, dict) and isinstance(receipt.get("id"), str), "Invalid Apple response")
    UUID(receipt["id"])
    return receipt


def notarize(binary, expected, data, team, profile):
    parent = binary.parent
    submitted = parent / "submission.json"
    finished = parent / "result.json"
    if not submitted.exists():
        pending = parent / "upload-started.json"
        require(not pending.exists() and not finished.exists(),
                "Uncertain upload state. Check Apple history before resubmitting")
        with tempfile.TemporaryDirectory(dir=parent) as tmp:
            archive = Path(tmp) / "submission.zip"
            entry = zipfile.ZipInfo("coder")
            entry.external_attr = (stat.S_IFREG | 0o755) << 16
            with zipfile.ZipFile(archive, "x") as out:
                out.writestr(entry, data, compress_type=zipfile.ZIP_DEFLATED)
            require(gate.digest(private(binary)) == expected, "Signed copy changed before submission")
            save(pending, {"sha256": expected})
            submission = notarytool("submit", archive, profile)
            save(submitted, {"sha256": expected, "id": submission["id"]})
    receipt = read_record(submitted)
    require(receipt["sha256"] == expected, "Submission belongs to a different signed copy")
    submission_id = receipt["id"]
    require(isinstance(submission_id, str) and str(UUID(submission_id)) == submission_id.lower(),
            "Invalid submission ID")
    if not finished.exists():
        print("Waiting for Apple notarization...", flush=True)
        result = notarytool("wait", submission_id, profile)
        require(result["id"] == submission_id, "Mismatched notarization receipt")
        if result.get("status") in ("Accepted", "Invalid", "Rejected"):
            save(finished, result)
    else:
        result = read_record(finished)
    require(result["id"] == submission_id and result.get("status") == "Accepted",
            "Apple has not accepted this submission")
    gate.check_mac_signature(binary, team, notarized=True)
    require(gate.digest(private(binary)) == expected, "Signed copy changed during notarization")


def release_notices(work, target):
    # Compare the approved build report to a separate `make licenses` run before signing.
    report = work / "DEPENDENCY_LICENSES.txt"
    independent = Path("target/dist") / f"licenses-{target}.txt"
    require(report.is_file() and independent.is_file(), "Missing build or independent license report")
    notices = private(report).read_bytes()
    require(notices.startswith(f"Coder: licenses and notices for {target}\n".encode())
            and not independent.is_symlink() and notices == independent.read_bytes(),
            "Release license reports do not match")
    return notices


def package(work, target, binary, expected, notices):
    assets = work / "assets"
    report = work / "DEPENDENCY_LICENSES.txt"
    version = tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
    name = f"coder-{version}-{target}.tar.gz"

    def check(directory):
        require({p.name for p in private(directory).iterdir()} == {name, name + ".sha256"},
                "Unexpected local release file set")
        archive = private(directory / name)
        private(directory / (name + ".sha256"))
        gate.verify(archive, target, binary, report)
        require(gate.digest(private(binary)) == expected and private(report).read_bytes() == notices,
                "Release inputs changed during packaging")

    if assets.exists():
        check(assets)
    else:
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            stage = Path(tmp)
            (stage / "DEPENDENCY_LICENSES.txt").write_bytes(notices)
            output = stage / "assets"
            output.mkdir(mode=0o700)
            dist.archive(target, output, stage, binary)
            check(output)
            output.rename(assets)
    print(f"Verified native package: {name} and SHA-256 sidecar. Nothing published.")


def release(operation, work, settings, tag, target):
    build = read_record(work / "build.json")
    gate.run("git", "verify-tag", tag)
    require(gate.run("git", "rev-parse", tag).decode().strip() == build["tag_object"] and
            gate.run("git", "rev-parse", tag + "^{commit}").decode().strip() == build["commit"],
            "Signed tag does not match the pinned build record")
    # The reviewed signing tools may be newer than the tagged native build.
    gate.run("git", "diff", "--quiet", tag, "HEAD", "--", "Cargo.toml", "Cargo.lock", "src")
    if operation == "release":
        gate.run("git", "diff", "--quiet", tag, "HEAD", "--", *dist.NOTICES, "deny.toml", "licenses")
        notices = release_notices(work, target)
        if os.path.lexists(work / "assets"):
            require(private(work / "assets").is_dir() and (work / "signed/result.json").is_file(),
                    "Existing assets without a notarization record")
    data = candidate(Path(build["binary"]), build["sha256"], target)
    team = settings["team"]
    if operation != "sign":
        profile = settings["profile"]
        require(isinstance(profile, str) and profile.strip() and not profile.startswith("-"),
                "Expected a Keychain profile reference")
    if operation == "macos-preflight":
        identity(team)
        print("Local tag, input, digest, native architecture and signing identity verified.")
        return
    signed = work / "signed"
    if not signed.exists():
        require(operation in ("sign", "sign-and-notarize", "release"), "No signed copy; run make sign first")
        sign(work, data, build, target, team)
    record = read_record(private(signed) / "record.json")
    require(record["build"] == build, "Signed copy belongs to a different build")
    binary = signed / "coder"
    data = candidate(binary, record["sha256"], target)
    gate.check_mac_signature(binary, team, notarized=False)
    print("Verified signed copy. SHA-256:", record["sha256"], flush=True)
    if operation in ("notarize", "sign-and-notarize", "release"):
        notarize(binary, record["sha256"], data, team, profile)
        print("Apple acceptance, online notarization and signed digest verified.")
    if operation == "release":
        package(work, target, binary, record["sha256"], notices)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("macos-preflight", "sign", "notarize", "sign-and-notarize", "release"))
    parser.add_argument("--release-dir", default=os.getenv("CODER_RELEASE_DIR"),
                        help="Private local release directory (or set CODER_RELEASE_DIR)")
    args = parser.parse_args()
    require(args.release_dir, "Set CODER_RELEASE_DIR or pass --release-dir")
    operation = args.operation
    arch = platform.machine()
    require(sys.platform == "darwin" and arch in ("arm64", "x86_64"), "Run on a native Mac")
    require("CI" not in os.environ and "GITHUB_ACTIONS" not in os.environ, "Local release operations only")
    require(not gate.run("git", "status", "--porcelain", "--untracked-files=all"), "Dirty checkout")
    version = tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
    require(re.fullmatch(r"\d+\.\d+\.\d+", version), "Expected a stable version")
    target = ("aarch64" if arch == "arm64" else arch) + "-apple-darwin"
    require(target in RELEASE_TARGETS, "macOS binary releases require Apple Silicon")
    base = Path(args.release_dir).expanduser()
    require(base.is_absolute() and not base.is_relative_to(Path.cwd()),
            "Use an absolute release directory outside the checkout")
    require(private(base).is_dir(), "Expected a private release directory")
    work = private(base / f"v{version}-{arch}")
    settings = read_record(base / "macos.json")
    # Lock the build record across signing and upload, including noninteractive retries.
    with private(work / "build.json").open("rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        release(operation, work, settings, f"refs/tags/v{version}", target)


if __name__ == "__main__":
    os.umask(0o077)
    try:
        main()
    except InvalidArchive as error:
        sys.exit(f"Release step blocked: {error}")
    except (KeyError, TypeError, KeyboardInterrupt, OSError, ValueError, subprocess.SubprocessError):
        sys.exit("Release step failed or cancelled. Check local records and Apple history before retrying.")
