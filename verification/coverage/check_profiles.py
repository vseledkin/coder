#!/usr/bin/env python3
"""01.2: validate reviewed rows and source anchors; no builds or writes."""
import argparse
import hashlib
import re
import sys
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

TABLE = Path(__file__).with_name('profiles.tsv')
HEADER = 'id status platform host controller provider features permission selection outcome anchors marker assumptions'.split()
# Required IDs independently of the input TSV; supports deletion and promotion controls.
# Per family: supported, explicitly rejected, unreviewed.
REQUIRED = {
    'native': ('tui plain grant pipe revoke trust print print-agent resume task task-agent task-zero goal context context-mix',
               'locked plain-tools blank conflict fork auth busy cap hook', ''),
    'sigil': ('tui plain print gateway goal task task-chat task-messages task-cap workspace terminal terminal-switch terminal-goal',
              'revision policy cli-limit route shell tools goal-mixed assertion task-google task-mismatch task-bash task-zero workspace-resume terminal-plain terminal-pipe moved', ''),
    'editor': ('native agent inactive chat sigil mcp', 'no-optin chat-mcp flag chat-bash sse replaced busy lease capacity', ''),
    'route': ('responses plan codex chat messages gateway vertex-chat vertex-claude minimal copilot websocket',
              'codex-key vertex-off vertex-base vertex-protocol vertex-list copilot-base copilot-options other changed', 'catalog'),
    'external': ('agy', 'restricted input login', 'permissions'),
    'scope': ('saved chat agent', 'trust display local flags native', 'reconnect'),
    'voice': ('composer custom restore cpu metal cuda vulkan', 'plain warmup checksum commands', 'multi'),
    'offline': ('inspect script loop compact', 'stdin invalid mixed directory command entry steering', ''),
    'bench': ('offline history rehearsal live harbor', 'planned live-guard harbor-reuse', ''),
    'install': ('checkout mac linux', 'glibc intel', 'windows'),
    'release': ('linux mac review', 'other signed-linux flags draft approval', ''),
}
STATUS = {f'{family}.{name}': status for family, groups in REQUIRED.items()
          for status, group in zip(('supported', 'rejected', 'unreviewed'), groups, strict=True)
          for name in group.split()}
ASSUMPTIONS = set('agy apple audio brew ci containers desktop editor fixture google gpu hooks models parser sdk service shell store task terminal toolchain trust'.split())
# Each digest binds all fields and every cited range in its family. Review before replacing.
PINS = {
    'bench': 'abff85d441ff345143d879da01247a010c3db3273baf434d564e130d4312b47e',
    'editor': 'd5677926c649254df8f52efe4375916e9a89643a1b8c577faa666a2e7f862dce',
    'external': '1c4154dc9f53d61c25e2702ebf41ff0129b08173cecad67ad28abcaaba063044',
    'install': 'b11b72636c0819be297473237774c23644e6a83d5298e3c45f68b0b1508491ac',
    'native': 'e2fc1bb09633dd922f7ac52faca888dd1373a0309f94f5dacea89e29ddfe4b8d',
    'offline': '33909a28de07453787305a9a2b6aeea0e461d4864f52ac8ee0da882362eaf0a5',
    'release': '08deb134b7693c5fc559e06970cbcf4dc5d330627ec94889538e30fdf1e1bcc9',
    'route': 'cff1a12b31cb7574c4e07f2876c0650379b36437708889ede4414507c7926ef8',
    'scope': '326d0ac057c37fffbfb4fd779845d8ef90c6df158cfa1b05dcb4afb0b05d685b',
    'sigil': '8a277cd63c3d57a9ee30300b693a4f2f64eb2a0546d269ea95e9fdeb1258371d',
    'voice': '253011ab99c2a8aa1a6fcf5e2102b17ac3779f105965f621b31beb8cebf0acb2',
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


@cache
def source(name):
    path = Path(name)
    require(path.resolve().is_relative_to(Path.cwd()) and not path.is_symlink() and path.is_file(),
            'missing or unsafe anchor file')
    return path.read_text(encoding='utf8').splitlines()


def excerpt(ref):
    match = re.fullmatch(r'([\w./-]+):(\d+)-(\d+)', ref)
    require(match, 'bad anchor format')
    name, start, end = match.groups()
    require(name in ('Makefile', 'Cargo.toml', 'deny.toml', 'coder_harbor.py') or
            re.fullmatch(r'(?:src|crates|voice|benchmarks|Formula|doc-for-agent|doc-for-human|scripts)/[\w/-]+\.(?:rs|md|rb|toml|py)', name),
            'unexpected anchor path')
    lines = source(name)
    first, last = int(start), int(end)
    require(1 <= first <= last <= len(lines) and last - first < 50, 'invalid anchor span')
    return '\n'.join(lines[first-1:last])


def validate(lines):
    require(lines and lines[0].split('\t') == HEADER, 'wrong schema')
    seen = set()
    groups = defaultdict(list)
    for line in lines[1:]:
        fields = line.split('\t')
        require(len(fields) == len(HEADER), 'wrong width')
        require(all(v and v.strip() == v and v not in ('-', '*', '?') for v in fields), 'empty or wildcard field')
        row = dict(zip(HEADER, fields))
        key = row['id']
        require(key in STATUS, 'unexpected ID: ' + key)
        require(key not in seen, 'duplicate ID: ' + key)
        seen.add(key)
        require(STATUS[key] == row['status'], 'wrong classification: ' + key)
        assumptions = row['assumptions'].split(',')
        require(set(assumptions) <= ASSUMPTIONS and len(set(assumptions)) == len(assumptions), 'bad assumptions: ' + key)
        if row['controller'] == 'sigil' and row['status'] == 'supported':
            if row['host'] == 'standalone':
                require(row['permission'] == 'no-shell', 'standalone grant: ' + key)
            else:
                require(row['provider'] == 'responses', 'wrong Sigil protocol: ' + key)
        refs = row['anchors'].split(';')
        require(len(set(refs)) == len(refs), 'duplicate anchor: ' + key)
        try:
            spans = [excerpt(ref) for ref in refs]
        except ValueError as error:
            raise ValueError(f'{key}: {error}') from error
        require(row['marker'] in spans[0], 'missing primary marker: ' + key)
        groups[key.split('.')[0]].append('\0'.join([line, *spans]))
    require(seen == STATUS.keys(), 'missing IDs: ' + ','.join(sorted(STATUS.keys() - seen)))
    actual = {family: hashlib.sha256('\0'.join(sorted(records)).encode()).hexdigest()
              for family, records in groups.items()}
    drift = sorted(k for k in actual.keys() | PINS.keys() if actual.get(k) != PINS.get(k))
    require(not drift, 'review drift: ' + ','.join(drift))


def probes(lines):
    cases = [
        ('native.tui', 'drop', '', 'missing IDs: native.tui'),
        ('sigil.task-bash', 'drop', '', 'missing IDs: sigil.task-bash'),
        ('voice.cuda', 'drop', '', 'missing IDs: voice.cuda'),
        ('editor.mcp', 'duplicate', '', 'duplicate ID: editor.mcp'),
        ('scope.chat', 'status', 'rejected', 'wrong classification: scope.chat'),
        ('native.context-mix', 'status', 'unreviewed', 'wrong classification: native.context-mix'),
        ('voice.cuda', 'status', 'unreviewed', 'wrong classification: voice.cuda'),
        ('voice.vulkan', 'status', 'unreviewed', 'wrong classification: voice.vulkan'),
        ('voice.multi', 'status', 'supported', 'wrong classification: voice.multi'),
        ('release.draft', 'status', 'supported', 'wrong classification: release.draft'),
        ('sigil.task-chat', 'permission', 'bash', 'standalone grant: sigil.task-chat'),
        ('sigil.workspace', 'provider', 'chat', 'wrong Sigil protocol: sigil.workspace'),
        ('route.responses', 'provider', '*', 'empty or wildcard field'),
        ('editor.busy', 'anchors', 'src/acp.rs:0-1', 'editor.busy: invalid anchor span'),
        ('external.restricted', 'marker', 'imaginary rejection', 'missing primary marker: external.restricted'),
        ('install.mac', 'assumptions', 'guaranteed', 'bad assumptions: install.mac'),
        ('bench.live', 'selection', 'no isolation needed', 'review drift: bench'),
        ('release.mac', 'platform', 'linux', 'review drift: release'),
        ('offline.script', 'outcome', '', 'empty or wildcard field'),
    ]
    for key, field, value, message in cases:
        trial = lines.copy()
        index = next(i for i, line in enumerate(lines) if line.startswith(key + '\t'))
        if field == 'drop':
            del trial[index]
        elif field == 'duplicate':
            trial.append(trial[index])
        else:
            cells = trial[index].split('\t')
            cells[HEADER.index(field)] = value
            trial[index] = '\t'.join(cells)
        try:
            validate(trial)
        except ValueError as error:
            require(str(error) == message, f'{key}: wrong rejection: {error}')
        else:
            raise ValueError(f'accepted mutation: {key} {field}')
    validate(lines)
    print(f'{len(cases)} negative controls rejected for expected reasons; original rechecked')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table', type=Path, default=TABLE)
    parser.add_argument('--probe', action='store_true')
    args = parser.parse_args()
    try:
        records = args.table.read_text(encoding='utf8').splitlines()
        validate(records)
        print(f'profiles-v1: {len(records)-1} rows; {dict(Counter(STATUS.values()))}')
        if args.probe:
            probes(records)
    except (OSError, ValueError) as error:
        sys.exit(f'profiles: {error}')
