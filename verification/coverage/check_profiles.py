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
    'native': (
        'tui plain grant pipe revoke trust print print-agent resume task task-agent task-zero goal context context-mix '
        'plain-restore pipe-switch pipe-revoke tools tools-print goal-agent gateway-switch plain-manual trust-cancel',
        'locked plain-tools blank conflict fork auth busy cap hook '
        'mismatch suppress flags tools-write tools-remove tools-text goal-mixed goal-stopped manual-off busy-tools',
        ''),
    'sigil': (
        'tui plain print gateway goal task task-chat task-messages task-cap workspace terminal terminal-switch terminal-goal '
        'revoke plain-revoke pipe-revoke print-revoke tui-goal terminal-toggle terminal-off-goal scope-pipe '
        'terminal-private trust-cancel terminal-mixed',
        'revision policy cli-limit route shell tools goal-mixed assertion task-google task-mismatch task-bash task-zero '
        'workspace-resume terminal-plain terminal-pipe moved gateway-switch plain-tools terminal-reselect terminal-recheck '
        'terminal-required terminal-resume terminal-dumb workspace-required busy-tools terminal-late',
        ''),
    'editor': ('native agent inactive chat sigil mcp', 'no-optin chat-mcp flag chat-bash sse replaced busy lease capacity', ''),
    'route': (
        'responses plan codex chat messages gateway vertex-chat vertex-claude minimal copilot websocket '
        'gateway-list deploy-map deploy-shadow deploy-fallback gateway-image gateway-stream gateway-buffered gateway-image-limit',
        'codex-key vertex-off vertex-base vertex-protocol vertex-list copilot-base copilot-options other changed '
        'gateway-place gateway-hidden gateway-reuse',
        'catalog'),
    'external': (
        'agy allow-once no-id keep advertised interrupt',
        'restricted input login deny-once cancel-once inactive duplicate-option '
        'method persistent only-deny bad-title local-tools unadvertised queue-full bad-session',
        'permissions'),
    'scope': (
        'saved chat agent alias-resume alias-gap alias-append alias-replace repair reopen retap relay-restore '
        'relay-detach end-loss closed-current',
        'trust display local flags native alias-zero alias-busy alias-full agent-switch closed closed-pair tap-mismatch',
        'reconnect'),
    'voice': (
        'composer custom restore cpu metal cuda vulkan serve-cpu serve-auto multi-map split lint install-linux',
        'plain warmup checksum commands backend-option backend-null',
        'multi'),
    'offline': ('inspect script loop compact', 'stdin invalid mixed directory command entry steering', ''),
    'bench': ('offline history rehearsal live harbor', 'planned live-guard harbor-reuse', ''),
    'install': ('checkout mac linux', 'glibc intel windows', ''),
    'release': ('linux mac review', 'other signed-linux flags draft approval voice-member', ''),
}
STATUS = {f'{family}.{name}': status for family, groups in REQUIRED.items()
          for status, group in zip(('supported', 'rejected', 'unreviewed'), groups, strict=True)
          for name in group.split()}
ASSUMPTIONS = set('agy apple audio brew ci containers desktop editor fixture google gpu hooks models parser sdk service shell store task terminal toolchain trust'.split())
# Fixed review baselines: all fields and every cited range per family.
# Never refresh these from the table or checkout during validation.
PINS = {
    'bench': 'abff85d441ff345143d879da01247a010c3db3273baf434d564e130d4312b47e',
    'editor': 'd5677926c649254df8f52efe4375916e9a89643a1b8c577faa666a2e7f862dce',
    'external': '74d389ce1b5bcf799ccdfa0a518be2015020e0c4433ee2838ed210f3eb657116',
    'install': '4bdafd36aa5eae6000475aca2edfb5b74677f5fbbd7601bbe0ace71d21e7efac',
    'native': 'e4535a8ccac79398da3ce1aa02af4976be942cf189352362ebcd38da413afc03',
    'offline': 'd4518a119816e3dc2cc88a5e83cf1a56dd7b7c220eb189ab5c1204321e52bc38',
    'release': 'cebfb6aba70010338eb966983878fc7500d9b49efde2098fd2ce5fd5443b292a',
    'route': 'd8d72c205ca6a14be7a2563aa0e6d753793a5d62d52faae659e6c178e694644a',
    'scope': '7b9725cc74006bdc061e80b9806bc9246faace0d94d9dcf5adf8d631bc688177',
    'sigil': '83d643b5dbd0dd2de3cd7830910c890c64debb1c3e6b26f7dc2827ab86cb8715',
    'voice': '2ad04027bec403a336e1039256b36bfac162c1e205f020bd90d84067c54db86e',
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
        # Delegation is a boundary, not a Coder grant, even on refusal or
        # when the user explicitly approves one external request.
        external = key.startswith('external.')
        require((row['controller'] == 'external') == external and
                (row['provider'] == 'agy') == external and
                (row['permission'] == 'delegated') == external,
                'wrong delegation boundary: ' + key)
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


def expect_rejection(lines, label, message):
    try:
        validate(lines)
    except ValueError as error:
        require(str(error) == message, f'{label}: wrong rejection: {error}')
    else:
        raise ValueError(f'accepted mutation: {label}')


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
        # Required local decisions, not a count of interchangeable rows.
        ('native.pipe-switch', 'drop', '', 'missing IDs: native.pipe-switch'),
        ('sigil.terminal-mixed', 'drop', '', 'missing IDs: sigil.terminal-mixed'),
        ('route.deploy-shadow', 'drop', '', 'missing IDs: route.deploy-shadow'),
        ('external.no-id', 'drop', '', 'missing IDs: external.no-id'),
        ('scope.closed-pair', 'drop', '', 'missing IDs: scope.closed-pair'),
        ('voice.multi-map', 'drop', '', 'missing IDs: voice.multi-map'),
        ('native.tools-remove', 'status', 'supported', 'wrong classification: native.tools-remove'),
        ('native.gateway-switch', 'status', 'rejected', 'wrong classification: native.gateway-switch'),
        ('native.goal-mixed', 'status', 'supported', 'wrong classification: native.goal-mixed'),
        ('sigil.gateway-switch', 'status', 'supported', 'wrong classification: sigil.gateway-switch'),
        ('sigil.terminal-mixed', 'status', 'rejected', 'wrong classification: sigil.terminal-mixed'),
        ('sigil.terminal-late', 'status', 'supported', 'wrong classification: sigil.terminal-late'),
        ('route.gateway-hidden', 'status', 'supported', 'wrong classification: route.gateway-hidden'),
        ('route.gateway-image', 'status', 'rejected', 'wrong classification: route.gateway-image'),
        ('external.no-id', 'status', 'rejected', 'wrong classification: external.no-id'),
        ('external.persistent', 'status', 'supported', 'wrong classification: external.persistent'),
        ('external.queue-full', 'status', 'supported', 'wrong classification: external.queue-full'),
        ('scope.closed-pair', 'status', 'supported', 'wrong classification: scope.closed-pair'),
        ('scope.end-loss', 'status', 'rejected', 'wrong classification: scope.end-loss'),
        ('voice.multi-map', 'status', 'unreviewed', 'wrong classification: voice.multi-map'),
        ('install.windows', 'status', 'supported', 'wrong classification: install.windows'),
        ('install.windows', 'status', 'unreviewed', 'wrong classification: install.windows'),
        ('install.windows', 'outcome', 'Make rejects the host', 'review drift: install'),
        ('release.voice-member', 'status', 'supported', 'wrong classification: release.voice-member'),
        ('external.interrupt', 'outcome', 'Confirmed external cancellation', 'review drift: external'),
        ('route.gateway-image-limit', 'outcome', 'Retry reached the gateway', 'review drift: route'),
        ('scope.closed-current', 'outcome', 'Closed flag prevents the write', 'review drift: scope'),
        # Crossing the delegation boundary in either direction must fail before hashing.
        ('external.allow-once', 'permission', 'bash', 'wrong delegation boundary: external.allow-once'),
        ('external.advertised', 'controller', 'native', 'wrong delegation boundary: external.advertised'),
        ('external.local-tools', 'permission', 'no-shell', 'wrong delegation boundary: external.local-tools'),
        ('external.permissions', 'provider', 'responses', 'wrong delegation boundary: external.permissions'),
        ('native.grant', 'permission', 'delegated', 'wrong delegation boundary: native.grant'),
        ('sigil.terminal-goal', 'permission', 'delegated', 'wrong delegation boundary: sigil.terminal-goal'),
        # Same ID and status, different claims or source evidence.
        ('native.pipe-switch', 'outcome', 'Honor --allow-bash only at launch', 'review drift: native'),
        ('native.tools-remove', 'outcome', 'Leave local Bash on after failure', 'review drift: native'),
        ('sigil.terminal-off-goal', 'permission', 'bash-goal', 'review drift: sigil'),
        ('sigil.pipe-revoke', 'outcome', 'Erase saved grant', 'review drift: sigil'),
        ('route.deploy-shadow', 'outcome', 'Fall back to the session map', 'review drift: route'),
        ('route.gateway-stream', 'outcome', 'Retry succeeded on the wire', 'review drift: route'),
        ('external.queue-full', 'outcome', 'Permission delivered to agent', 'review drift: external'),
        ('external.only-deny', 'outcome', 'Cancel instead of selecting denial', 'review drift: external'),
        ('scope.closed-pair', 'outcome', 'Replay retained history', 'review drift: scope'),
        ('scope.repair', 'outcome', 'Desktop acknowledged all packets', 'review drift: scope'),
        ('voice.multi-map', 'outcome', 'Combined backend linked', 'review drift: voice'),
        ('voice.split', 'features', 'gpu-mix', 'review drift: voice'),
        ('native.goal-stopped', 'marker', 'Shell granted after stop', 'missing primary marker: native.goal-stopped'),
        ('sigil.terminal-mixed', 'anchors', 'src/agent/loopback.rs:797-810', 'review drift: sigil'),
        ('external.queue-full', 'anchors', 'src/antigravity/wire.rs:84-96;src/antigravity/wire.rs:0-1',
         'external.queue-full: invalid anchor span'),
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
        expect_rejection(trial, f'{key} {field}', message)

    # Change source text only, leaving the TSV and primary markers intact.
    # Exercise the shared stop guard and secondary-only decode and writer
    # ranges. Discard each mutated cache and read the originals again.
    source_cases = [
        ('src/agent.rs', 1215, 'goal.stopping(&turn.usage)', 'false', 'review drift: native,sigil'),
        ('src/agent/loopback.rs', 638, 'self.grant != ToolGrant::Goal', 'true', 'review drift: sigil'),
        ('src/antigravity/wire.rs', 45, 'sync_channel::<Vec<u8>>(8)', 'sync_channel::<Vec<u8>>(1)',
         'review drift: external'),
    ]
    for path, number, before, after, message in source_cases:
        label = f'{path}:{number}'
        cached = source(path)
        require(1 <= number <= len(cached) and before in cached[number - 1], 'stale source probe: ' + label)
        try:
            cached[number - 1] = cached[number - 1].replace(before, after)
            expect_rejection(lines, label, message)
        finally:
            source.cache_clear()
    validate(lines)
    print(f'{len(cases) + len(source_cases)} negative controls rejected for expected reasons; original rechecked')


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
