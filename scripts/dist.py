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
        if (name.startswith("objc2") or name in ("block2", "dispatch2")) and license["id"] == "MIT":
            return Path("licenses/objc2-MIT.txt").read_text()
        if name in ("dasp_sample", "earshot") and license["id"] == "MIT":
            return Path(f"licenses/{name}-MIT.txt").read_text()
        if name == "whisper-rs-sys" and license["id"] == "Unlicense":
            return Path("licenses/whisper-rs-Unlicense.txt").read_text()
        if license["id"] != "Apache-2.0":
            raise SystemExit(f"Review missing license text for {crate_id(package)}: {license['id']}")
    return license["text"]


def report(target, config, output):
    expected, crates, licenses = set(), {}, []
    for manifest in ("Cargo.toml", "voice/Cargo.toml"):
        flags = ["--locked", "--target", target, "--manifest-path", manifest]
        if manifest == "voice/Cargo.toml" and target.endswith("-apple-darwin"):
            flags.extend(["--features", "metal"])
        graph = subprocess.check_output([CARGO, "tree", *flags, "--edges", "normal",
                                         "--prefix", "none", "--format", "{p}"], text=True)
        expected.update(" ".join(line.split()[:2]) for line in graph.splitlines())
        data = json.loads(subprocess.check_output([
            CARGO, "about", "generate", *flags, "--fail", "--config", config, "--format", "json"]))
        licenses.extend(data["licenses"])
        for crate in data["crates"]:
            package = crate["package"]
            crates[package["manifest_path"]] = package
    texts = defaultdict(set)
    for license in licenses:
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
        "Cargo.toml", "voice/Cargo.toml", "crates/scope-window/Cargo.toml",
        "crates/sigil-lang/Cargo.toml", "crates/sigil-runtime/Cargo.toml")}
    for package in crates.values():
        if package["source"] is None:
            if Path(package["manifest_path"]).resolve() not in own:
                raise SystemExit(f"Review local license for {crate_id(package)}")
            expected.remove(crate_id(package))
    missing = expected - set().union(*texts.values())
    if missing:
        raise SystemExit(f"Missing licenses for {target}: {sorted(missing)}")

    # Package-level notices and attribution files may not be standalone licenses.
    for package in crates.values():
        if package["source"] is None:
            continue
        root = Path(package["manifest_path"]).parent
        if package["name"] == "whisper-rs-sys":
            texts[(root / "whisper.cpp/LICENSE").read_text().strip()].add("whisper.cpp and ggml")
        for path in root.iterdir():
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
             (Path.cwd(), "/build/coder"), (target_dir, "/build/target")]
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
    # Keep native assertion paths private and avoid host-only CPU instructions.
    maps = " ".join(f"-ffile-prefix-map={root.resolve()}={label}" for root, label in roots)
    env.update(CFLAGS=maps, CXXFLAGS=maps, GGML_NATIVE="OFF")
    if target == "x86_64-unknown-linux-gnu":
        # ggml otherwise enables AVX2 and friends on a non-native x86 build.
        for feature in ("AVX", "AVX2", "SSE42", "BMI2", "F16C", "FMA"):
            env[f"GGML_{feature}"] = "OFF"
    common = ["--locked", "--release", "--target", target]
    subprocess.run([CARGO, "build", *common, "--bin", "coder"], check=True, env=env)
    voice = [CARGO, "rustc", *common, "-p", "coder-voice", "--bin", "coder-voice"]
    if target.endswith("-apple-darwin"):
        voice.extend(["--features", "metal", "--",
                      "-Clink-arg=-Wl,-sectcreate,__TEXT,__info_plist,scripts/voice-info.plist"])
    subprocess.run(voice, check=True, env=env)
    binaries = tuple(target_dir / target / "release" / name for name in ("coder", "coder-voice"))
    for binary in binaries:
        if target.endswith("-apple-darwin"):
            check_stripped_macho(binary)
        actual = subprocess.check_output([binary, "--version"], text=True).strip()
        if actual != f"{binary.name} {release_version()}":
            raise SystemExit(f"Unexpected version for {binary.name}")
    return binaries


def release_version():
    version = tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
    if tomllib.loads(Path("voice/Cargo.toml").read_text())["package"]["version"] != version:
        raise SystemExit("CLI and voice versions must match")
    return version


def archive(target, dest, stage, binary, voice):
    version = release_version()
    name = f"coder-{version}-{target}"
    output = stage / f"{name}.tar.gz"
    with tarfile.open(output, "w:gz") as tar:
        members = {"coder": binary, "coder-voice": voice, **{n: Path(n) for n in NOTICES},
                   "DEPENDENCY_LICENSES.txt": stage / "DEPENDENCY_LICENSES.txt"}
        for leaf, path in members.items():
            info = tar.gettarinfo(str(path), f"{name}/{leaf}")
            if not info.isfile() or not info.size:
                raise SystemExit(f"Missing or invalid release file: {path}")
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mode = 0o755 if leaf in ("coder", "coder-voice") else 0o644
            with path.open("rb") as src:
                tar.addfile(info, src)
    with output.open("rb") as src:
        digest = hashlib.file_digest(src, "sha256").hexdigest()
    checksum = stage / f"{output.name}.sha256"
    checksum.write_text(f"{digest}  {output.name}\n")
    verify(output, target, binary, voice, stage / "DEPENDENCY_LICENSES.txt")
    print(output.replace(dest / output.name))
    print(checksum.replace(dest / checksum.name))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", action="store_true", help="build and package for the host only")
    parser.add_argument("--signed-binary", type=Path,
                        help="already signed macOS coder executable")
    parser.add_argument("--signed-voice", type=Path, help="already signed macOS coder-voice executable")
    args = parser.parse_args()
    release_version()
    policy = tomllib.loads(Path("deny.toml").read_text())
    targets = policy["graph"]["targets"]
    signed = (args.signed_binary, args.signed_voice)
    if any(signed):
        if not args.archive or not all(p and p.is_file() and not p.is_symlink() for p in signed):
            parser.error("Supply both signed regular files with --archive")
        if args.signed_binary.samefile(args.signed_voice):
            parser.error("Supply distinct signed executables")
    if args.archive:
        host = subprocess.check_output(["rustc", "--print", "host-tuple"], text=True).strip()
        if host not in targets:
            raise SystemExit(f"No release license policy for {host}")
        if args.signed_binary:
            if not host.endswith("-apple-darwin"):
                parser.error("Signed inputs are for macOS only")
            for path, name in zip(signed, ("coder", "coder-voice"), strict=True):
                requirement = ("anchor apple generic and "
                               "certificate leaf[field.1.2.840.113635.100.6.1.13] exists "
                               f'and identifier "com.vseledkin.{name}"')
                checked = subprocess.run(["/usr/bin/codesign", "--verify", "--strict", "-R=" + requirement,
                                          path.resolve()], capture_output=True, check=False)
                if checked.returncode:
                    parser.error(f"Expected a valid Apple Developer ID Application signature for {name}")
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
                binaries = signed if args.signed_binary else build(target, dest.parent)
                archive(target, dest, stage, *binaries)
            else:
                output.replace(dest / f"licenses-{target}.txt")


if __name__ == "__main__":
    main()
