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
    'external': ('agy allow-once', 'restricted input login deny-once cancel-once inactive duplicate-option', 'permissions'),
    'scope': ('saved chat agent alias-resume alias-gap alias-append alias-replace',
              'trust display local flags native alias-zero alias-busy alias-full agent-switch', 'reconnect'),
    'voice': ('composer custom restore cpu metal cuda vulkan serve-cpu serve-auto',
              'plain warmup checksum commands backend-option backend-null', 'multi'),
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
    'external': '3e551ab9cc7a7c3dfcda59f7795344cc168c69044637b8c61effa23367ab8e6d',
    'install': '04656358afd090046bdc3746e805d3e8406f5c18041a06ab216503413b3b0faa',
    'native': 'f37dcb70a09f5167995e8c7469c000b4d995e68568303bb69bd34d5a77593d5e',
    'offline': 'd4518a119816e3dc2cc88a5e83cf1a56dd7b7c220eb189ab5c1204321e52bc38',
    'release': '08deb134b7693c5fc559e06970cbcf4dc5d330627ec94889538e30fdf1e1bcc9',
    'route': '6123971f5bd4c1fb522f2a68eccfe00bf727cc5fa042645b6eae6979425e2d87',
    'scope': 'afe187f452d56e3652e5b6ff14e3ece62483b705add56a959605307aecd6493b',
    'sigil': 'ccd4310dba82ae2c84d6dcde42e8297afeb4745d375ade13d1a2f1525e0aa3bf',
    'voice': '0a0648155bf92d5954ca636e334a4a03543bcc79b28a5c889292c7ff410e4501',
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
        ('scope.alias-replace', 'drop', '', 'missing IDs: scope.alias-replace'),
        ('scope.alias-full', 'status', 'supported', 'wrong classification: scope.alias-full'),
        ('scope.alias-busy', 'outcome', 'Use another free slot', 'review drift: scope'),
        ('scope.alias-gap', 'marker', 'fresh.incomplete = false', 'missing primary marker: scope.alias-gap'),
        ('scope.agent-switch', 'status', 'supported', 'wrong classification: scope.agent-switch'),
        ('external.allow-once', 'duplicate', '', 'duplicate ID: external.allow-once'),
        ('external.deny-once', 'outcome', 'Always cancel', 'review drift: external'),
        ('external.duplicate-option', 'status', 'supported', 'wrong classification: external.duplicate-option'),
        ('voice.backend-option', 'status', 'supported', 'wrong classification: voice.backend-option'),
        ('voice.serve-auto', 'outcome', 'Device guaranteed', 'review drift: voice'),
        ('release.other', 'status', 'supported', 'wrong classification: release.other'),
    ]
    # Neither a positive local guard nor an absent service proves the broad profile.
    for key, classification in STATUS.items():
        if classification == 'unreviewed':
            for status in ('supported', 'rejected'):
                cases.append((key, 'status', status, 'wrong classification: ' + key))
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
