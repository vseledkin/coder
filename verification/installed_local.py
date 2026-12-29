#!/usr/bin/env python3
"""Observe a locked, offline Cargo installation in a temporary prefix.

Local native CLI only. No package manager, service or release inputs. PATH
in the installed process contains no real Cargo. A private refusing stub
checks the argument vector but never invokes a builder.
"""
import contextlib
import hashlib
import json
import os
from pathlib import Path
import re
import selectors
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
import tomllib

MIB = 1024 * 1024


class Stop(Exception):
    """Only fixed, sanitized diagnostics reach stderr."""


def need(ok, message):
    if not ok:
        raise Stop(message)


def regular(path, limit):
    info = path.lstat()
    need(stat.S_ISREG(info.st_mode) and 0 < info.st_size <= limit, 'input kind or size')
    return info


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').digest()


def store(stream, dest, limit, mode):
    # Fresh private directories only. No member name ever becomes a destination.
    total = 0
    with dest.open('xb') as out:
        while chunk := stream.read(MIB):
            total += len(chunk)
            need(total <= limit, 'copy limit')
            out.write(chunk)
    need(total > 0, 'empty file')
    dest.chmod(mode)


def run(exe, args, home, path, probe):
    env = {'HOME': str(home), 'CODER_HOME': str(home / 'state'), 'PATH': path,
           'TMPDIR': str(home), 'TERM': 'dumb', 'LC_ALL': 'C', 'NO_COLOR': '1'}
    if probe:
        env.update(PATH=str(probe) + os.pathsep + path, EXPECTED_SOURCE=str(Path.cwd()),
                   EXPECTED_ROOT=str(home.parent / 'prefix'))
    deadline = time.monotonic() + 12
    with subprocess.Popen([str(exe), *args], cwd=home, env=env, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True) as child:
        try:
            output = bytearray()
            with selectors.DefaultSelector() as sel:
                sel.register(child.stdout, selectors.EVENT_READ)
                while True:
                    left = deadline - time.monotonic()
                    need(left > 0 and sel.select(left), 'CLI timeout')
                    data = os.read(child.stdout.fileno(), 8192)
                    if not data:
                        break
                    need(len(output) + len(data) <= 128 * 1024, 'CLI output cap')
                    output.extend(data)
            status = child.wait(timeout=max(0, deadline - time.monotonic()))
        except BaseException:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(child.pid, signal.SIGKILL)
            raise
    need(status >= 0, 'CLI terminated by signal')
    return status, bytes(output)


def exercise(root, version, snapshot, binary_hash, exe):
    rows = []
    home, shadow = root / 'home', root / 'other bin'
    home.mkdir()
    shadow.mkdir()
    search = str(exe.parent)
    need(os.pathsep not in str(root), 'ambiguous search path')
    original = exe.stat()

    def inspect(path):
        selected = shutil.which('coder', path=path)
        if not selected:
            return 1, 0, 0
        same = os.path.samefile(selected, exe)
        match = digest(Path(selected)) == binary_hash
        return (2 if not same else 3 if not match else 0), int(same), int(match)

    def intact(at=exe):
        private_path = str(at.parent)
        resolved = shutil.which('coder', path=private_path)
        need(resolved == str(at) and not at.is_symlink() and os.path.samestat(original, at.stat()) and
             not at.samefile(snapshot) and digest(at) == binary_hash, 'prefix selection changed')
        need(shutil.which('cargo', path=private_path) is None, 'unexpected tool in private path')
        return resolved

    def inventory(case):
        intact()
        bins = list(exe.parent.iterdir())
        need(bins == [exe], 'installed inventory')
        data = json.loads(manifest.read_bytes())['installs']
        need(list(data) == [package] and data[package]['bins'] == ['coder'], 'Cargo record mismatch')
        rows.append([case, 0, len(bins), len(data), len(data[package]['bins'])])

    manifest = exe.parent.parent / '.crates2.json'
    package = f'coder {version} (path+{Path.cwd().as_uri()})'
    saved = manifest.read_bytes()

    def admission(case, path, expected):
        outcome = inspect(path)
        need(outcome[0] == expected, 'wrong path decision')
        rows.append([case, 1, *outcome])

    inventory(0)
    admission(1, search, 0)
    # No competing command is ever launched, even when its bytes are identical.
    with snapshot.open('rb') as source:
        store(source, shadow / 'coder', 1024 * MIB, 0o755)
    admission(2, str(shadow) + os.pathsep + search, 2)
    (shadow / 'coder').unlink()
    admission(3, str(shadow), 1)

    spy = root / 'recorder'
    spy.mkdir()
    seen = home / 'invoked'
    script = spy / 'cargo'
    script.write_text('''#!/bin/sh
set -eu
[ "$#" = 6 ] && [ "$1" = install ] && [ "$2" = --locked ] && [ "$3" = --path ] &&
[ "$4" = "$EXPECTED_SOURCE" ] && [ "$5" = --root ] && [ "$6" = "$EXPECTED_ROOT" ] || exit 9
printf x >> "$HOME/invoked"
exit 1
''')
    script.chmod(0o700)

    def launch(case, args, expected, at=exe):
        resolved = intact(at)
        probe = spy if args == ['update'] else None
        status, data = run(resolved, args, home, str(at.parent), probe)
        if seen.exists():
            need(seen.read_bytes() == b'x' and expected == (1, 6), 'unexpected rebuild')
            seen.unlink()
        else:
            need(expected != (1, 6), 'missing rebuild')
        intact(at)
        marks = (data.splitlines() == [f'coder {version}'.encode()],
                 b'--allow-bash' in data and b'--no-bash' in data,
                 b'Use a task or session selection separately from a subcommand' in data,
                 b'runs from a source build. Refresh the checkout and run make install.' in data,
                 b'Source checkout missing at ' in data,
                 b'Cargo installation failed' in data)
        found = [i for i, hit in enumerate(marks, 1) if hit]
        need(len(found) == 1 and (status, found[0]) == expected, 'unexpected CLI observation')
        rows.append([case, 2, status, found[0], int((home / 'state').exists())])

    launch(4, ['--version'], (0, 1))
    launch(5, ['--help'], (0, 2))
    # This must fail before dispatch opens the home; the selected command itself is local.
    launch(6, ['--print=probe', 'update'], (2, 3))
    need(not (home / 'state').exists(), 'premature startup effect')
    launch(7, ['update'], (1, 6))
    need(manifest.read_bytes() == saved, 'rebuild changed the installation record')
    # Identical inode and bytes; only the bin component changes.
    moved = exe.parent.parent / 'alternate' / 'coder'
    moved.parent.mkdir()
    exe.rename(moved)
    try:
        launch(8, ['update'], (0, 4), moved)
    finally:
        moved.rename(exe)
    need(manifest.read_bytes() == saved, 'relocation changed the installation record')
    launch(9, ['update'], (1, 6))
    missing = root / 'absent source'
    key = f'coder {version} (path+{missing.as_uri()})'
    for case, name, expected in [(10, 'other', (0, 4)), (11, 'coder', (1, 5))]:
        record = json.dumps({'installs': {key: {'bins': [name]}}})
        manifest.write_text(record)
        need(not missing.exists(), 'unsafe update fixture')
        launch(case, ['update'], expected)
        need(manifest.read_text() == record and not missing.exists(), 'update changed fixture')
    manifest.write_bytes(saved)
    inventory(12)
    # Last case: replace only the staged file. Selected name and path still agree; bytes do not.
    altered = root / 'different'
    altered.write_bytes(b'not an executable\n')
    altered.chmod(0o755)
    altered.replace(exe)
    admission(13, search, 3)
    return rows


def observe():
    need(len(sys.argv) == 2 and sys.flags.isolated and sys.flags.no_site, 'isolated interpreter required')
    version = tomllib.loads(Path('Cargo.toml').read_text())['package']['version']
    need(re.fullmatch(r'\d+\.\d+\.\d+', version), 'version syntax')
    target = Path('target/verification/installed-build').resolve()
    with tempfile.TemporaryDirectory(dir=Path(sys.argv[1]).resolve()) as tmp:
        root = Path(tmp)
        prefix = root / 'prefix'
        env = dict(os.environ, MBX_DISABLE='1', CARGO_NET_OFFLINE='true')
        result = subprocess.run(['cargo', 'install', '--locked', '--offline', '--path', '.', '--debug',
                                 '--root', str(prefix), '--target-dir', str(target)], env=env,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=900)
        need(result.returncode == 0, 'locked offline install failed')
        exe = prefix / 'bin/coder'
        src = target / 'debug/coder'
        regular(exe, 1024 * MIB)
        regular(src, 1024 * MIB)
        checksum = digest(src)
        need(checksum == digest(exe), 'installed bytes differ')
        rows = exercise(root, version, src, checksum, exe)
        need(digest(src) == checksum, 'build input changed')
        return rows


if __name__ == '__main__':
    try:
        observations = observe()
    except Stop as exc:
        sys.exit('installed CLI: ' + str(exc))
    except (Exception, KeyboardInterrupt):
        sys.exit('installed CLI: unexpected input, process or cleanup failure')
    print(json.dumps(observations, separators=(',', ':')))
