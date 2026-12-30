"""Read-only preflight for a single Coder draft. Never upload, sign or publish."""

import argparse
import hashlib
import json
import plistlib
import re
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from pathlib import Path

from verify_release import InvalidArchive, require, verify

REPO = "vseledkin/coder"
TARGETS = (
    "aarch64-apple-darwin",
    "aarch64-unknown-linux-gnu",
    "x86_64-unknown-linux-gnu",
)
WORKFLOW = ".github/workflows/release-build.yml"


def run(*cmd, data=None):
    return subprocess.run(cmd, input=data, check=True, capture_output=True, timeout=120).stdout


def api(path):
    return json.loads(
        run("gh", "api", "--hostname", "github.com", "--method", "GET", f"repos/{REPO}/{path}")
    )


def check_protection():
    require(api("immutable-releases")["enabled"] is True, "Immutable releases are off")
    require(api("branches/master")["protected"] is True, "Unprotected master")
    require(api("actions/permissions")["sha_pinning_required"] is True, "Actions SHA pinning disabled")
    permissions = api("actions/permissions/workflow")
    require(
        permissions["default_workflow_permissions"] == "read"
        and permissions["can_approve_pull_request_reviews"] is False,
        "Unsafe Actions permissions",
    )
    rules = api("rules/branches/master?per_page=100")
    require({"deletion", "non_fast_forward"} <= {r["type"] for r in rules}, "Unsafe branch updates")
    reviews = [
        r["parameters"]["required_approving_review_count"]
        for r in rules
        if r["type"] == "pull_request"
        and r["parameters"]["required_review_thread_resolution"] is True
        and r["parameters"]["dismiss_stale_reviews_on_push"] is True
    ]
    require(reviews, "Require pull requests and resolved discussions")
    if max(reviews) == 0:
        # A missing/empty collaborator listing is not evidence of solo maintenance.
        people = api("collaborators?per_page=100")
        require(
            [(u["login"], u["role_name"]) for u in people] == [(REPO.split("/")[0], "admin")],
            "Restore independent PR approval before adding collaborators",
        )
    else:
        require(max(reviews) >= 1, "Invalid approval count")
    checks = {
        c["context"]
        for r in rules
        if r["type"] == "required_status_checks"
        and r["parameters"]["strict_required_status_checks_policy"] is True
        for c in r["parameters"]["required_status_checks"]
        if c.get("integration_id") == 15368  # GitHub Actions
    }
    require(
        {"licenses", "Lean model without Rust", "Rust conformance and mutation checks"} <= checks,
        "Required strict GitHub Actions CI rules missing",
    )
    # Deliberately accept only simple, unconditional rules. More complex rules
    # need review before expanding this policy. Inspect bypass actors manually.
    protected = set()
    for summary in api("rulesets?per_page=100&includes_parents=false"):
        if summary["target"] != "tag" or summary["enforcement"] != "active":
            continue
        ruleset = api(f"rulesets/{summary['id']}")
        conditions = ruleset["conditions"]
        refs = conditions["ref_name"]
        if (
            set(conditions) == {"ref_name"}
            and not refs["exclude"]
            and set(refs["include"]) & {"~ALL", "refs/tags/v*"}
        ):
            for rule in ruleset["rules"]:
                if rule["type"] == "creation" or ruleset["bypass_actors"] == []:
                    protected.add(rule["type"])
    require({"creation", "deletion", "update"} <= protected, "Missing release tag protections")


def check_revision(tag, sha):
    require(re.fullmatch("[0-9a-f]{40}", sha), "Specify the approved full commit SHA")
    require(not run("git", "status", "--porcelain", "--untracked-files=all"), "Dirty checkout")
    for ref in ("HEAD", f"refs/tags/{tag}^{{commit}}"):
        require(run("git", "rev-parse", ref).decode().strip() == sha, "Checkout or tag mismatch")
    require(api("branches/master")["commit"]["sha"] == sha, "Not the current master tip")
    obj = api(f"git/ref/tags/{tag}")["object"]
    require(
        obj["type"] == "tag" and obj["sha"] == run("git", "rev-parse", f"refs/tags/{tag}").decode().strip(),
        "Expected the same annotated tag locally and remotely",
    )
    signed = api(f"git/tags/{obj['sha']}")
    require(
        signed["tag"] == tag
        and signed["object"]["type"] == "commit"
        and signed["object"]["sha"] == sha
        and signed["verification"]["verified"] is True,
        "Tag must be verified and point directly to the approved commit",
    )
    run("git", "verify-tag", f"refs/tags/{tag}")
    for workflow, branch, required in [
        ("verification.yml", "master", {"Lean model without Rust", "Rust conformance and mutation checks"}),
        ("licenses.yml", "master", {"licenses"}),
        (
            "release-build.yml",
            tag,
            {"Package aarch64-unknown-linux-gnu", "Package x86_64-unknown-linux-gnu", "attest"},
        ),
    ]:
        runs = api(f"actions/workflows/{workflow}/runs?event=push&head_sha={sha}&per_page=100")
        require(runs["total_count"] == len(runs["workflow_runs"]), "Incomplete workflow evidence")
        candidates = [r for r in runs["workflow_runs"] if r["head_branch"] == branch]
        latest = max(candidates, key=lambda r: r["run_number"], default=None)
        require(
            latest
            and latest["head_sha"] == sha
            and latest["event"] == "push"
            and latest["path"] == ".github/workflows/" + workflow
            and latest["status"] == "completed"
            and latest["conclusion"] == "success",
            f"No current successful {workflow} push on {branch}",
        )
        jobs = api(f"actions/runs/{latest['id']}/jobs?filter=latest&per_page=100")
        passed = {j["name"] for j in jobs["jobs"] if j["conclusion"] == "success" and j["head_sha"] == sha}
        require(
            jobs["total_count"] == len(jobs["jobs"]) and required <= passed,
            f"Required job missing, skipped or unsuccessful in {workflow}",
        )
    return obj["sha"]


def validate_assets(draft, tag, expected):
    require(
        draft["draft"] is True and draft["prerelease"] is False and draft["tag_name"] == tag,
        "Expected an unpublished stable draft for the selected tag",
    )
    assets = draft["assets"]
    require(
        len(assets) == len(expected) and {a["name"] for a in assets} == set(expected),
        "Incomplete, extra or duplicate assets",
    )
    for asset in assets:
        require(
            asset["state"] == "uploaded"
            and asset["size"] > 0
            and asset["digest"] == "sha256:" + expected[asset["name"]],
            "Draft asset digest mismatch",
        )


def check_platform(archive, binary, target, tag, sha, team):
    if target.endswith("apple-darwin"):
        require(re.fullmatch("[A-Z0-9]{10}", team), "Expected a local Apple Team ID")
        requirement = (
            "anchor apple generic and certificate leaf[field.1.2.840.113635.100.6.1.13] exists "
            f'and certificate leaf[subject.OU] = "{team}" and identifier "com.vseledkin.{binary.name}" '
            "and notarized"
        )
        run(
            "/usr/bin/codesign", "--verify", "--strict", "--check-notarization", "-R=" + requirement, binary
        )
        if binary.name == "coder-voice":
            raw = run("/usr/bin/codesign", "-d", "--entitlements", "-", "--xml", binary)
            try:
                rights = plistlib.loads(raw)
            except (plistlib.InvalidFileException, ValueError) as error:
                raise InvalidArchive("Unreadable voice entitlements") from error
            require(isinstance(rights, dict) and list(rights) == ["com.apple.security.device.audio-input"]
                    and rights["com.apple.security.device.audio-input"] is True,
                    "Unexpected voice entitlements")
        details = subprocess.run(
            ["/usr/bin/codesign", "-dv", "--verbose=4", binary], check=True, capture_output=True, timeout=30
        ).stderr
        require(
            b"(runtime)" in details and b"\nTimestamp=" in details,
            "Missing hardened runtime or trusted timestamp",
        )
    else:
        run(
            "gh",
            "attestation",
            "verify",
            archive,
            "--repo",
            REPO,
            "--signer-workflow",
            f"{REPO}/{WORKFLOW}",
            "--source-ref",
            f"refs/tags/{tag}",
            "--source-digest",
            sha,
            "--deny-self-hosted-runners",
        )


def digest(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def check_draft(args):
    version = tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
    require(re.fullmatch(r"\d+\.\d+\.\d+", version), "Only stable versions are supported")
    require(tomllib.loads(Path("voice/Cargo.toml").read_text())["package"]["version"] == version,
            "CLI and voice versions must match")
    tag = "v" + version
    check_protection()
    obj = check_revision(tag, args.commit)
    names = {f"coder-{version}-{target}.tar.gz": target for target in TARGETS}
    files = set(names) | {name + ".sha256" for name in names}
    require({p.name for p in args.assets.iterdir()} == files, "Stage exactly three archives and sidecars")
    require(all(p.is_file() and not p.is_symlink() for p in args.assets.iterdir()), "Nonregular asset")
    expected = {name: digest(args.assets / name) for name in sorted(files)}
    endpoint = f"releases/{args.draft}"
    draft = api(endpoint)
    validate_assets(draft, tag, expected)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for asset in draft["assets"]:
            name = asset["name"]
            require(asset["size"] == (args.assets / name).stat().st_size, "Asset size mismatch")
            data = run(
                "gh",
                "api",
                "--hostname",
                "github.com",
                "--method",
                "GET",
                "-H",
                "Accept: application/octet-stream",
                f"repos/{REPO}/releases/assets/{asset['id']}",
            )
            require(hashlib.sha256(data).hexdigest() == expected[name], "Downloaded bytes changed")
            (root / name).write_bytes(data)
        for name, target in names.items():
            archive = root / name
            # Never execute downloaded code or extract member-controlled paths.
            binaries = (root / "coder", root / "coder-voice")
            with tarfile.open(archive, "r:gz") as tar:
                for binary in binaries:
                    try:
                        member = tar.getmember(name.removesuffix(".tar.gz") + "/" + binary.name)
                    except KeyError as error:
                        raise InvalidArchive("Missing executable") from error
                    require(
                        member.isreg() and not member.issparse() and 0 < member.size <= 256 * 1024**2,
                        "Unexpected executable entry",
                    )
                    with tar.extractfile(member) as src:
                        binary.write_bytes(src.read())
                    binary.chmod(0o700)
            verify(archive, target, *binaries, args.licenses / f"licenses-{target}.txt")
            # A Linux attestation covers the whole archive. Apple signs each executable.
            for binary in binaries if target.endswith("apple-darwin") else binaries[:1]:
                check_platform(archive, binary, target, tag, args.commit, args.team)
    current = api(endpoint)
    validate_assets(current, tag, expected)
    require(
        all(current[k] == draft[k] for k in ("name", "body", "target_commitish"))
        and {a["id"] for a in current["assets"]} == {a["id"] for a in draft["assets"]},
        "Draft changed during verification",
    )
    evidence = {
        "repository": REPO,
        "tag": tag,
        "tag_object": obj,
        "commit": args.commit,
        "assets": expected,
        "draft": args.draft,
        "target": draft["target_commitish"],
        "title": draft["name"],
        "notes": draft["body"],
    }
    return (json.dumps(evidence, sort_keys=True, indent=2) + "\n").encode()


def check_approval(manifest, signers, signature):
    require(not signers.resolve().is_relative_to(Path.cwd()), "Use an external trusted signer list")
    run(
        "/usr/bin/ssh-keygen",
        "-Y",
        "verify",
        "-f",
        signers.resolve(),
        "-I",
        "coder-release",
        "-n",
        "coder-release-v1",
        "-s",
        signature.resolve(),
        data=manifest,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["review", "check"])
    parser.add_argument("--commit", required=True)
    parser.add_argument("--draft", type=int, required=True)
    parser.add_argument("--assets", type=Path, required=True)
    parser.add_argument("--licenses", type=Path, required=True)
    parser.add_argument("--team", required=True)
    parser.add_argument("--signers", type=Path)
    parser.add_argument("--signature", type=Path)
    args = parser.parse_args()
    if args.mode == "check" and not (args.signers and args.signature):
        parser.error("check requires --signers and --signature")
    try:
        manifest = check_draft(args)
        if args.mode == "review":
            sys.stdout.buffer.write(manifest)
            print("Review only. Approval not checked.", file=sys.stderr)
        else:
            check_approval(manifest, args.signers, args.signature)
            print("Verified approval for this snapshot only. Nothing published.")
    except InvalidArchive as error:
        parser.exit(1, f"Release blocked: {error}\n")
    except (
        KeyError,
        TypeError,
        ValueError,
        OSError,
        EOFError,
        subprocess.SubprocessError,
        tarfile.TarError,
    ):
        parser.exit(1, "Release blocked: evidence unavailable, malformed or unverifiable.\n")
