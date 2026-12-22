"""Audit the locked dependency graph and package a native Coder release."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import tarfile
import tempfile
import tomllib
from collections import defaultdict
from pathlib import Path

from verify_release import verify

CARGO = os.environ.get("CARGO", "cargo")
NOTICES = ("LICENSE", "LICENSE-Freehand", "LICENSE-models.dev", "LICENSE-pi-mono",
           "THIRD_PARTY_NOTICES.md")


def crate_id(package):
    return f"{package['name']} v{package['version']}"


def license_text(license, package):
    # cargo-about can synthesize SPDX templates for composite or missing files.
    # Use the actual upstream notices instead of <year>/<owner> placeholders.
    name = package["name"]
    root = Path(package["manifest_path"]).parent
    if not license["source_path"]:
        if name in ("aws-lc-sys", "aws-lc-rs"):
            return (root / "LICENSE").read_text()
        if name == "chrono":
            return (root / "LICENSE.txt").read_text()
        if name.startswith("objc2") and license["id"] == "MIT":
            return Path("licenses/objc2-MIT.txt").read_text()
        if license["id"] != "Apache-2.0":
            raise SystemExit(f"Review missing license text for {crate_id(package)}: {license['id']}")
    return license["text"]


def report(target, config, output):
    graph = subprocess.check_output([CARGO, "tree", "--locked", "--target", target,
                                     "--edges", "normal", "--prefix", "none", "--format", "{p}"], text=True)
    expected = {" ".join(line.split()[:2]) for line in graph.splitlines()}
    data = json.loads(subprocess.check_output([
        CARGO, "about", "generate", "--locked", "--fail", "--target", target,
        "--config", config, "--format", "json"]))
    texts = defaultdict(set)
    for license in data["licenses"]:
        for user in license["used_by"]:
            package = user["crate"]
            if package["source"] is None:
                # Our own license and upstream notices ship as separate files.
                continue
            text = license_text(license, package).strip()
            if not text or "<year>" in text:
                raise SystemExit(f"Incomplete license for {crate_id(package)}")
            texts[text].add(crate_id(package))
    # Only the audited first-party packages ship under the root MIT license.
    own = {Path(path).resolve() for path in (
        "Cargo.toml", "crates/sigil-lang/Cargo.toml", "crates/sigil-runtime/Cargo.toml")}
    for crate in data["crates"]:
        package = crate["package"]
        if package["source"] is None:
            if Path(package["manifest_path"]).resolve() not in own:
                raise SystemExit(f"Review local license for {crate_id(package)}")
            expected.remove(crate_id(package))
    missing = expected - set().union(*texts.values())
    if missing:
        raise SystemExit(f"Missing licenses for {target}: {sorted(missing)}")

    # Package-level notices and attribution files may not be standalone licenses.
    for crate in data["crates"]:
        package = crate["package"]
        if package["source"] is None:
            continue
        for path in Path(package["manifest_path"]).parent.iterdir():
            notices = ("NOTICE", "COPYRIGHT", "COPYING", "THIRD_PARTY", "AUTHORS")
            if path.name.upper().startswith(notices) and path.is_file():
                texts[path.read_text().strip()].add(crate_id(package))

    lines = [f"Coder: licenses and notices for {target}"]
    for text, users in sorted(texts.items(), key=lambda item: (sorted(item[1]), item[0])):
        lines.extend(["", "=" * 72, ", ".join(sorted(users)), "", text])
    output.write_text("\n".join(lines) + "\n")
    print(f"{target}: checked {len(expected)} dependencies")


def check_stripped_macho(binary):
    # Cargo can exit successfully even if rust-objcopy failed to strip symbols.
    headers = subprocess.check_output(["otool", "-l", binary], text=True)
    if not re.search(r"^\s*nlocalsym\s+0\s*$", headers, re.MULTILINE):
        raise SystemExit("Expected a stripped Mach-O executable with no local symbols")


def build(target, target_dir):
    # Cargo passes absolute dependency filenames to rustc. Even with debug
    # information stripped, panic locations can disclose the builder's home.
    env = os.environ.copy()
    if env.get("RUSTFLAGS") or env.get("CARGO_ENCODED_RUSTFLAGS"):
        raise SystemExit("Use a clean release environment without custom Rust flags")
    roots = [(Path.home(), "/build/user"),
             (Path(env.get("CARGO_HOME", Path.home() / ".cargo")), "/build/cargo"),
             (Path.cwd(), "/build/coder")]
    flags = [f"--remap-path-prefix={root.resolve()}={label}" for root, label in roots]
    if target.endswith("-apple-darwin"):
        # Panic locations can point into the local Rust standard library.
        sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
        rust = Path(sysroot).resolve()
        flags.append(f"--remap-path-prefix={rust}=/build/rust")
        # In a clean environment without rustup's shims, rust-objcopy needs
        # the toolchain's LLVM library to strip the executable.
        env["DYLD_FALLBACK_LIBRARY_PATH"] = str(rust / "lib")
        # Apple's linker otherwise adds a debug map with absolute object and
        # archive paths, including C dependencies outside rustc's remapping.
        flags.append("-Clink-arg=-Wl,-S")
    env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join(flags)
    subprocess.run([CARGO, "build", "--locked", "--release", "--target", target, "--bin", "coder"],
                   check=True, env=env)
    binary = target_dir / target / "release" / "coder"
    if target.endswith("-apple-darwin"):
        check_stripped_macho(binary)
    return binary


def archive(target, dest, stage, binary):
    version = tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
    name = f"coder-{version}-{target}"
    output = stage / f"{name}.tar.gz"
    with tarfile.open(output, "w:gz") as tar:
        for path in [binary, *map(Path, NOTICES), stage / "DEPENDENCY_LICENSES.txt"]:
            leaf = "coder" if path == binary else path.name
            info = tar.gettarinfo(str(path), f"{name}/{leaf}")
            if not info.isfile() or not info.size:
                raise SystemExit(f"Missing or invalid release file: {path}")
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mode = 0o755 if path == binary else 0o644
            with path.open("rb") as src:
                tar.addfile(info, src)
    with output.open("rb") as src:
        digest = hashlib.file_digest(src, "sha256").hexdigest()
    checksum = stage / f"{output.name}.sha256"
    checksum.write_text(f"{digest}  {output.name}\n")
    verify(output, target, binary, stage / "DEPENDENCY_LICENSES.txt")
    print(output.replace(dest / output.name))
    print(checksum.replace(dest / checksum.name))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", action="store_true", help="build and package for the host only")
    parser.add_argument("--signed-binary", type=Path,
                        help="package an already signed macOS executable without rebuilding")
    args = parser.parse_args()
    policy = tomllib.loads(Path("deny.toml").read_text())
    targets = policy["graph"]["targets"]
    if args.signed_binary and (not args.archive or not args.signed_binary.is_file()
                               or args.signed_binary.is_symlink()):
        parser.error("--signed-binary requires --archive and a regular file")
    if args.archive:
        host = subprocess.check_output(["rustc", "--print", "host-tuple"], text=True).strip()
        if host not in targets:
            raise SystemExit(f"No release license policy for {host}")
        if args.signed_binary:
            if not host.endswith("-apple-darwin"):
                parser.error("--signed-binary is for macOS only")
            requirement = ("anchor apple generic and "
                           "certificate leaf[field.1.2.840.113635.100.6.1.13] exists")
            checked = subprocess.run(["/usr/bin/codesign", "--verify", "--strict", "-R=" + requirement,
                                      args.signed_binary.resolve()], capture_output=True, check=False)
            if checked.returncode:
                parser.error("Expected a valid Apple Developer ID Application signature")
        targets = [host]
    subprocess.run([CARGO, "deny", "--locked", "check", "licenses"], check=True)
    metadata = json.loads(subprocess.check_output([CARGO, "metadata", "--locked", "--no-deps", "--format-version=1"]))
    dest = Path(metadata["target_directory"]) / "dist"
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        stage = Path(tmp)
        config = stage / "about.toml"
        config.write_text(f'accepted = {json.dumps(policy["licenses"]["allow"])}\n'
                          'ignore-dev-dependencies = true\nignore-build-dependencies = true\n')
        for target in targets:
            output = stage / "DEPENDENCY_LICENSES.txt"
            report(target, config, output)
            if args.archive:
                binary = args.signed_binary or build(target, dest.parent)
                archive(target, dest, stage, binary)
            else:
                output.replace(dest / f"licenses-{target}.txt")


if __name__ == "__main__":
    main()
