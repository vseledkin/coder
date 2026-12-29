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
        'tui plain grant pipe revoke trust print print-agent resume task task-agent task-zero goal '
        'context context-mix plain-restore pipe-switch pipe-revoke tools tools-print goal-agent '
        'gateway-switch plain-manual trust-cancel paste-tiff paste-list paste-x11 branch-saved '
        'copy-wayland copy-mac copy-ssh mcp-stdio mcp-http project-trust project-untrust',
        'locked plain-tools blank conflict fork auth busy cap hook mismatch suppress flags tools-write '
        'tools-remove tools-text goal-mixed goal-stopped manual-off busy-tools paste-command '
        'paste-format paste-read branch-empty copy-empty mcp-persist mcp-header skills-excluded',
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
        'gateway-list deploy-map deploy-shadow deploy-fallback gateway-image gateway-stream gateway-buffered gateway-image-limit '
        'gateway-post gateway-forbidden gateway-tool-image gateway-omit check-command',
        'codex-key vertex-off vertex-base vertex-protocol vertex-list copilot-base copilot-options other changed '
        'gateway-place gateway-hidden gateway-reuse '
        'gateway-missing gateway-list-place check-other check-stream sync-metadata',
        'catalog'),
    'external': (
        'agy allow-once no-id keep advertised interrupt '
        'delegated-turn permission-repeat writer-loss prompt-cancelled',
        'restricted input login deny-once cancel-once inactive duplicate-option '
        'method persistent only-deny bad-title local-tools unadvertised queue-full bad-session '
        'permission-shape',
        'permissions'),
    'scope': (
        'saved chat agent alias-resume alias-gap alias-append alias-replace repair reopen retap relay-restore '
        'relay-detach end-loss closed-current '
        'footer-rebind sidebar-rebind repair-loss repair-drain relay-end relay-expired display-empty display-mac standalone resume-args view-args',
        'trust display local flags native alias-zero alias-busy alias-full agent-switch closed closed-pair tap-mismatch '
        'footer-wait listener-path inbox-full sessions-extra resume-arity resume-range',
        'reconnect'),
    'voice': (
        'composer custom restore cpu metal cuda vulkan serve-cpu serve-auto multi-map split lint install-linux '
        'composer-auto decoder-error isolator-repair',
        'plain warmup checksum commands backend-option backend-null '
        'cpu-combined',
        'multi'),
    'offline': (
        'inspect script loop compact plan-work',
        'stdin invalid mixed directory command entry steering plan-schema plan-ticket',
        ''),
    'bench': (
        'offline history rehearsal live harbor overhead scope-pressure',
        'planned live-guard harbor-reuse overhead-parallel',
        ''),
    'install': (
        'checkout mac linux update-source update-copy update-bins',
        'glibc intel windows update-missing',
        ''),
    'release': (
        'linux mac review signed-copy',
        'other signed-linux flags draft approval voice-member local-scope signed-link signed-status',
        ''),
}
STATUS = {f'{family}.{name}': status for family, groups in REQUIRED.items()
          for status, group in zip(('supported', 'rejected', 'unreviewed'), groups, strict=True)
          for name in group.split()}
ASSUMPTIONS = set('agy apple audio brew ci containers desktop editor fixture google gpu hooks models parser sdk service shell store task terminal toolchain trust'.split())
# Fixed review baselines: all fields and every cited range per family.
# Never refresh these from the table or checkout during validation.
PINS = {
    'bench': '615b6db0947f753dd94916a96931054c0daf2c97591e6d6e22a3f5c78c139dc7',
    'editor': 'd5677926c649254df8f52efe4375916e9a89643a1b8c577faa666a2e7f862dce',
    'external': '8a475769041109e6d64127379cf6b9b4b2c65921acbbee50cb3318b9237e3200',
    'install': '3c9cdf92d905114b683f1266a5c15ec42535758e092b2c0c6f6c7117d5fdaa20',
    'native': 'be1a4cd74c696564d2bf8ac6257f4809b3b75481bacffa318e8b1ce0c9abb7fa',
    'offline': '7509b6bf041992d935b7cbe1cf20d53fdaa2aa9cc3b93924a4b5d748df5c1135',
    'release': '69dc01261dc86f6d9acf167a5685e6fcc2728d263e727905801976bbd51b4ce3',
    'route': '09fba85015ac0eb3dcd66e17c1663b2bec70f051f5c854998e89a7c8a7a31bf0',
    'scope': '63a8dd9cd5cf48f0ff6b515780e2cc8c6cc3e11a2c98e78422fc111747ee8a7c',
    'sigil': '62c8700924b9e02c17694bfa50aef9b2421bb6af343534b9f85478e70325e7d9',
    'voice': 'b839e3abb5d94e824589c654cc31cc8a98d73aa467f3d0449e7bf0f8179e372f',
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


# Each unresolved outcome has a named local operation and a distinct
# refusal. These are not positive/negative evidence for the broad claim.
RESIDUAL = {
    'route.catalog': ({'service'}, 'gateway-post', 'gateway-list-place'),
    'scope.reconnect': ({'desktop'}, 'footer-rebind', 'listener-path'),
    'voice.multi': ({'gpu', 'toolchain'}, 'multi-map', 'cpu-combined'),
    'external.permissions': ({'agy'}, 'delegated-turn', 'restricted'),
}


def residuals(rows, residual):
    require({k for k, r in rows.items() if r['status'] == 'unreviewed'} == residual.keys(),
            'wrong residual set')
    for key, (trust, positive, negative) in residual.items():
        family = key.split('.')[0]
        require(trust <= set(rows[key]['assumptions'].split(',')), 'missing residual trust: ' + key)
        for suffix, status in ((positive, 'supported'), (negative, 'rejected')):
            companion = rows.get(f'{family}.{suffix}')
            require(companion and companion['status'] == status, 'wrong residual companion: ' + key)


def validate(lines):
    # Pin the top-level declarations and dispatch, including actions without
    # reviewed profiles. A change requires review; omission is not refusal.
    surface = ('\n'.join(source('src/main.rs')[73:627]),
               '\n'.join(source('src/invocation.rs')))
    require(hashlib.sha256('\0'.join(surface).encode()).hexdigest() ==
            '0da984dde897732daf0347a39744b1712649f3d1ce71aa1430f005bb2fd5d2e1', 'review CLI surface')
    require(lines and lines[0].split('\t') == HEADER, 'wrong schema')
    seen = {}
    groups = defaultdict(list)
    for line in lines[1:]:
        fields = line.split('\t')
        require(len(fields) == len(HEADER), 'wrong width')
        require(all(v and v.strip() == v and v not in ('-', '*', '?') for v in fields), 'empty or wildcard field')
        row = dict(zip(HEADER, fields))
        key = row['id']
        require(key in STATUS, 'unexpected ID: ' + key)
        require(key not in seen, 'duplicate ID: ' + key)
        seen[key] = row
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
    require(seen.keys() == STATUS.keys(), 'missing IDs: ' + ','.join(sorted(STATUS.keys() - seen)))
    residuals(seen, RESIDUAL)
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
    rows = {r[0]: dict(zip(HEADER, r)) for r in (line.split('\t') for line in lines[1:])}
    faults = [
        ({k: v for k, v in RESIDUAL.items() if k != 'voice.multi'}, 'wrong residual set'),
        ({**RESIDUAL, 'route.catalog': RESIDUAL['scope.reconnect']}, 'missing residual trust: route.catalog'),
        ({**RESIDUAL, 'voice.multi': ({'gpu'}, 'gateway-post', 'cpu-combined')}, 'wrong residual companion: voice.multi'),
        ({**RESIDUAL, 'scope.reconnect': ({'desktop'}, 'listener-path', 'footer-rebind')}, 'wrong residual companion: scope.reconnect'),
    ]
    for broken, message in faults:
        try:
            residuals(rows, broken)
        except ValueError as error:
            require(str(error) == message, f'wrong rejection: {error}')
        else:
            raise ValueError(f'accepted broken residual map: {message}')
    cases = [
        ('install.update-copy', 'status', 'rejected', 'wrong classification: install.update-copy'),
        ('release.local-scope', 'drop', '', 'missing IDs: release.local-scope'),
        ('native.paste-read', 'outcome', 'Fall back to xclip after transfer failure', 'review drift: native'),
        ('scope.display-empty', 'outcome', 'Viewer is visible', 'review drift: scope'),
        ('offline.plan-ticket', 'outcome', 'Reject at parse time', 'review drift: offline'),
        ('route.check-command', 'permission', 'workspace', 'review drift: route'),
        ('release.signed-copy', 'outcome', 'Publication approved', 'review drift: release'),
        ('route.gateway-forbidden', 'status', 'rejected', 'wrong classification: route.gateway-forbidden'),
        ('external.prompt-cancelled', 'status', 'rejected', 'wrong classification: external.prompt-cancelled'),
        ('voice.decoder-error', 'status', 'rejected', 'wrong classification: voice.decoder-error'),
        ('scope.inbox-full', 'drop', '', 'missing IDs: scope.inbox-full'),
        ('scope.inbox-full', 'outcome', 'Delivered after ready', 'review drift: scope'),
        ('scope.repair-drain', 'outcome', 'Close stops every write', 'review drift: scope'),
        ('scope.relay-end', 'outcome', 'New grace period on End', 'review drift: scope'),
        ('external.writer-loss', 'outcome', 'Agent confirmed receipt', 'review drift: external'),
        ('voice.composer-auto', 'outcome', 'GPU build verified', 'review drift: voice'),
        ('voice.multi', 'assumptions', 'gpu', 'missing residual trust: voice.multi'),
        ('external.permissions', 'assumptions', 'terminal,shell', 'missing residual trust: external.permissions'),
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
        ('crates/coder-scope/src/main.rs', 14, 'is_none()', 'is_some()', 'review drift: scope'),
        ('benchmarks/sigil_full.rs', 93, 'scripted_batch', 'overhead_observations', 'review drift: bench'),
        ('src/images.rs', 427, 'continue;', 'break;', 'review drift: native'),
        ('src/images.rs', 389, '== 0', '!= 0', 'review drift: native'),
        ('src/console.rs', 887, 'if s.items', 'if !s.items', 'review drift: native,scope,sigil'),
        ('src/coderscope.rs', 118, ' || ', ' && ', 'review drift: scope'),
        ('src/agent/planner.rs', 245, 'Self::Stopped', 'Self::Passed', 'review drift: offline'),
        ('src/maintenance.rs', 331, 'bin ==', 'bin !=', 'review drift: install'),
        ('src/shell.rs', 341, 'args.command ==', 'args.command !=', 'review drift: route'),
        ('src/mcp.rs', 280, '&& !persistent', '&& persistent', 'review drift: native'),
        ('src/project/trust.rs', 10, 'Some(false)', 'Some(true)', 'review drift: native'),
        ('src/terminal/copy.rs', 174, 'is_some()', 'is_none()', 'review drift: native'),
        ('scripts/dist.py', 67, ' not in own', ' in own', 'review drift: release'),
        ('src/main.rs', 259, 'Doctor,', 'Doctor, AddedAction,', 'review CLI surface'),
        ('src/transport.rs', 550, '&mut first', '&mut None', 'review drift: route'),
        ('src/transport.rs', 749, 'x-api-key', 'x-bad-key', 'review drift: route'),
        ('crates/coder-scope/src/live.rs', 267, '< 4', '<= 4', 'review drift: scope'),
        ('voice/src/engine.rs', 24, '= gpu;', '= !gpu;', 'review drift: voice'),
        ('src/antigravity.rs', 269, 'end_turn', 'early_stop', 'review drift: external'),
        ('src/agent.rs', 1240, 'goal.stopping(&turn.usage)', 'false', 'review drift: native,sigil'),
        ('src/agent/loopback.rs', 640, 'self.grant != ToolGrant::Goal', 'true', 'review drift: sigil'),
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
    print(f'{len(faults) + len(cases) + len(source_cases)} negative controls rejected for expected reasons; original rechecked')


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
