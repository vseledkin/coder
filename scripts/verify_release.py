"""Inspect a local candidate against trusted build outputs, without extraction.

This is a packaging check, not an authenticity check or authorization to ship.
Run from the repository root in the reviewed checkout.
"""

import argparse
import hashlib
import tarfile
import tomllib
from pathlib import Path


class InvalidArchive(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise InvalidArchive(reason)


def check_binary(data, target):
    # Check the format and CPU independently of the archive name. Execution,
    # OS compatibility, signing and provenance are separate release gates.
    if target.endswith("-apple-darwin"):
        cpu = 0x0100000C if target.startswith("aarch64-") else 0x01000007
        matches = (
            data[:4] == b"\xcf\xfa\xed\xfe"
            and int.from_bytes(data[4:8], "little") == cpu
            and int.from_bytes(data[12:16], "little") == 2
        )
    else:
        cpu = 183 if target.startswith("aarch64-") else 62
        matches = (
            data[:6] == b"\x7fELF\x02\x01"
            and int.from_bytes(data[18:20], "little") == cpu
            and int.from_bytes(data[16:18], "little") in (2, 3)
        )
    require(matches, "Executable format or architecture does not match target")
    for marker in (
        b"/Users/",
        b"/home/",
        b"/private/var/folders/",
        b"/root/.cargo/",
        str(Path.cwd()).encode(),
        str(Path.home()).encode() + b"/",
    ):
        require(marker not in data, "Executable contains a private build path")


def verify(archive, target, binary, voice, licenses):
    require(
        target in tomllib.loads(Path("deny.toml").read_text())["graph"]["targets"], "Unsupported target"
    )
    version = tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
    root = f"coder-{version}-{target}"
    require(archive.name == root + ".tar.gz", "Wrong release name or version")
    checksum = archive.with_name(archive.name + ".sha256")
    with archive.open("rb") as src:
        digest = hashlib.file_digest(src, "sha256").hexdigest()
    require(checksum.read_bytes() == f"{digest}  {archive.name}\n".encode(), "Wrong checksum or filename")

    # Keep this list independent of the packager's inclusion rules.
    files = {
        name: Path(name)
        for name in (
            "LICENSE",
            "LICENSE-Freehand",
            "LICENSE-models.dev",
            "LICENSE-pi-mono",
            "THIRD_PARTY_NOTICES.md",
        )
    }
    files["coder"] = binary
    files["coder-voice"] = voice
    files["DEPENDENCY_LICENSES.txt"] = licenses
    with tarfile.open(archive, "r:gz") as tar:
        for item in tar:
            name = item.name.removeprefix(root + "/")
            require(item.name == f"{root}/{name}" and name in files, "Unexpected or duplicate member")
            expected = files.pop(name)
            require(
                item.type in (tarfile.REGTYPE, tarfile.AREGTYPE)
                and not item.issparse()
                and item.mode == (0o755 if name in ("coder", "coder-voice") else 0o644)
                and item.uid == item.gid == 0
                and not item.uname
                and not item.gname
                and not item.linkname
                and not set(item.pax_headers) - {"mtime"},
                "Unsafe archive metadata",
            )
            require(item.size == expected.stat().st_size > 0, "Incorrect member size")
            with tar.extractfile(item) as stream:
                data = stream.read()
            require(data == expected.read_bytes(), "Member differs from trusted input")
            if name in ("coder", "coder-voice"):
                check_binary(data, target)
                if name == "coder-voice" and target.endswith("-apple-darwin"):
                    require(Path("scripts/voice-info.plist").read_bytes() in data,
                            "Missing reviewed microphone usage description")
            elif name == "DEPENDENCY_LICENSES.txt":
                require(
                    data.startswith(f"Coder: licenses and notices for {target}\n".encode()),
                    "Wrong license report target",
                )
    require(not files, "Incomplete archive")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--voice", type=Path, required=True)
    parser.add_argument("--licenses", type=Path, required=True)
    args = parser.parse_args()
    try:
        verify(args.archive, args.target, args.binary, args.voice, args.licenses)
    except (InvalidArchive, OSError, tarfile.TarError, EOFError) as error:
        parser.exit(1, f"Archive check failed: {error}\n")
    print("Archive matches local inputs; signing and provenance are separate checks.")
