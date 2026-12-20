"""Two independent, interactive macOS release operations. Never build or run the input."""

import argparse
import getpass
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
import zipfile
from pathlib import Path
from uuid import UUID

sys.path.insert(0, str(Path(__file__).resolve().parent))
import release_gate as gate
from verify_release import InvalidArchive, check_binary, require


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
    require(re.fullmatch("[0-9a-f]{64}", expected), "Supply the recorded SHA-256")
    require(source.is_file() and not source.is_symlink(), "Expected a regular executable, not a link")
    with os.fdopen(os.open(source, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as stream:
        info = os.fstat(stream.fileno())
        require(stat.S_ISREG(info.st_mode) and 0 < info.st_size <= 256 * 1024**2, "Invalid input size")
        data = stream.read(info.st_size + 1)
    require(hashlib.sha256(data).hexdigest() == expected, "Recorded digest mismatch")
    check_binary(data, target)
    return data


def sign(source, expected, target, team):
    data = candidate(source, expected, target)
    signer = identity(team)
    stage = Path(tempfile.mkdtemp(prefix="coder-signed-", dir=Path.home()))
    try:
        require(not stage.resolve().is_relative_to(Path.cwd()), "Sign outside the checkout")
        binary = stage / "coder"
        with binary.open("xb") as stream:
            stream.write(data)
        binary.chmod(0o700)
        require(input("Type SIGN to authorize Developer ID signing of this copy: ") == "SIGN",
                "Signing not authorized")
        require(not binary.is_symlink() and gate.digest(binary) == expected, "Staged build digest mismatch")
        gate.run("/usr/bin/codesign", "--force", "--timestamp", "--options", "runtime",
                 "--identifier", "com.vseledkin.coder", "--sign", signer, binary)
        gate.check_mac_signature(binary, team, notarized=False)
        check_binary(binary.read_bytes(), target)
        require(gate.digest(source) == expected, "Build input changed during signing")
        return binary
    except BaseException:
        shutil.rmtree(stage)
        raise


def notarytool(action, argument, profile):
    # Keep Apple's diagnostics and the Keychain reference out of command output.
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


def notarize(binary, expected, target, team, profile):
    require(profile and not profile.startswith("-"), "Expected a Keychain profile name")
    parent = binary.parent.resolve()
    require(not parent.is_relative_to(Path.cwd()) and parent.stat().st_uid == os.getuid()
            and not parent.stat().st_mode & 0o077, "Use a private signed-copy directory outside the checkout")
    data = candidate(binary, expected, target)
    gate.check_mac_signature(binary, team, notarized=False)
    require(input("Type SUBMIT to upload the signed executable to Apple: ") == "SUBMIT",
            "Submission not authorized")
    require(gate.digest(binary) == expected, "Signed copy changed before submission")
    # Archive the checked bytes only, not the directory or a second read of the input.
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        archive = Path(tmp) / "submission.zip"
        entry = zipfile.ZipInfo("coder")
        entry.external_attr = (stat.S_IFREG | 0o755) << 16
        with zipfile.ZipFile(archive, "x") as out:
            out.writestr(entry, data, compress_type=zipfile.ZIP_DEFLATED)
        submission = notarytool("submit", archive, profile)
    # Preserve the ID even if waiting is interrupted. Never automatically resubmit.
    receipt = parent / f"notary-{submission['id']}.json"
    with receipt.open("x") as out:
        json.dump({"sha256": expected, "submission": submission}, out)
    result = notarytool("wait", submission["id"], profile)
    require(result["id"] == submission["id"], "Mismatched notarization receipt")
    with receipt.with_suffix(".result.json").open("x") as out:
        json.dump(result, out)
    require(result.get("status") == "Accepted", "Apple did not accept the submission")
    gate.check_mac_signature(binary, team, notarized=True)
    require(not binary.is_symlink() and gate.digest(binary) == expected, "Signed copy changed during notarization")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("sign", "notarize"))
    operation = parser.parse_args().operation
    require(sys.platform == "darwin" and platform.machine() in ("arm64", "x86_64"), "Run on a native Mac")
    require("CI" not in os.environ and "GITHUB_ACTIONS" not in os.environ and sys.stdin.isatty(),
            "Use an interactive local terminal outside CI")
    require(not gate.run("git", "status", "--porcelain", "--untracked-files=all"), "Dirty checkout")
    version = tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
    tag = f"refs/tags/v{version}"
    gate.run("git", "verify-tag", tag)
    # The reviewed signing tools may be newer than the tagged native build.
    gate.run("git", "diff", "--quiet", tag, "HEAD", "--", "Cargo.toml", "Cargo.lock", "src")
    target = ("aarch64" if platform.machine() == "arm64" else "x86_64") + "-apple-darwin"
    print(f"Coder {version} ({target}). This command does not publish a release.")
    team = os.environ.get("APPLE_TEAM_ID") or getpass.getpass("Apple Developer Team ID: ")
    if operation == "sign":
        source = Path(os.environ.get("UNSIGNED_BINARY", f"target/{target}/release/coder")).expanduser()
        expected = os.environ.get("UNSIGNED_SHA256") or input("SHA-256 from the approved build record: ")
        binary = sign(source, expected, target, team)
        print(f"Verified signed copy: ~/{binary.parent.name}/coder")
        print(f"Signed SHA-256: {gate.digest(binary)}")
    else:
        binary = Path(os.environ.get("SIGNED_COPY") or input("Path to signed copy: ")).expanduser()
        expected = os.environ.get("SIGNED_SHA256") or input("Signed SHA-256 from make sign: ")
        profile = os.environ.get("NOTARY_PROFILE") or getpass.getpass("Notary Keychain profile name: ")
        notarize(binary, expected, target, team, profile)
        print("Apple accepted the submission. Online notarization and signed SHA-256 verified.")


if __name__ == "__main__":
    os.umask(0o077)
    try:
        main()
    except InvalidArchive as error:
        sys.exit(f"Release step blocked: {error}")
    except (EOFError, KeyboardInterrupt, OSError, ValueError, subprocess.SubprocessError):
        sys.exit("Release step failed or cancelled. Check local evidence and Apple history before retrying.")
