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
    'bench': 'b319a4fc4171d0572ce34f85fa97173a8c721dfe68440f4adab5195d79c95fe4',
    'editor': 'd5677926c649254df8f52efe4375916e9a89643a1b8c577faa666a2e7f862dce',
    'external': '85817cae56bd3fcc544cbfcc765ec5d03eebd1ab5a670262fa43515529018e45',
    'install': '3c9cdf92d905114b683f1266a5c15ec42535758e092b2c0c6f6c7117d5fdaa20',
    'native': 'd406b2e1dcfc9d785631d445ad9c8c1e5b9854d4acda48b76686ba0e11edecc3',
    'offline': 'a72b7a2ccf5e2a0b0be3a7d185c706661af9c1b4a9cbb62cfb47d890f32d267f',
    'release': '69dc01261dc86f6d9acf167a5685e6fcc2728d263e727905801976bbd51b4ce3',
    'route': 'c7a8a2bba0afca8b6c008061b842cfd40d67f320e116fdfc513586145d54cfb3',
    'scope': '8e1382f70207a34cfa0ad25ebc69800f1be1e3b5b3dc6bbbeb30a62decb09fe9',
    'sigil': '9e9baadcab9944eabd8dc9fcedee0a4a2279290da2df901ac3553a1219ae8b13',
    'voice': '521e85085da4936966dde593c6c44505f96129d932932355d3bfbb8222e8da11',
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
    return seen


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
        ('sigil.terminal-mixed', 'anchors', 'src/agent/loopback.rs:822-835', 'review drift: sigil'),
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
        ('benchmarks/sigil_full.rs', 94, 'scripted_batch', 'overhead_observations', 'review drift: bench'),
        ('src/images.rs', 427, 'continue;', 'break;', 'review drift: native'),
        ('src/images.rs', 389, '== 0', '!= 0', 'review drift: native'),
        ('src/console.rs', 1000, 'if s.items', 'if !s.items', 'review drift: native,scope,sigil'),
        ('src/coderscope.rs', 118, ' || ', ' && ', 'review drift: scope'),
        ('src/agent/planner.rs', 245, 'Self::Stopped', 'Self::Passed', 'review drift: offline'),
        ('src/maintenance.rs', 331, 'bin ==', 'bin !=', 'review drift: install'),
        ('src/shell.rs', 341, 'args.command ==', 'args.command !=', 'review drift: route'),
        ('src/mcp.rs', 280, '&& !persistent', '&& persistent', 'review drift: native'),
        ('src/project/trust.rs', 10, 'Some(false)', 'Some(true)', 'review drift: native'),
        ('src/terminal/copy.rs', 174, 'is_some()', 'is_none()', 'review drift: native'),
        ('scripts/dist.py', 67, ' not in own', ' in own', 'review drift: release'),
        ('src/main.rs', 259, 'Doctor,', 'Doctor, AddedAction,', 'review CLI surface'),
        ('src/transport.rs', 637, '&mut first', '&mut None', 'review drift: route'),
        ('src/transport.rs', 840, 'x-api-key', 'x-bad-key', 'review drift: route'),
        ('crates/coder-scope/src/live.rs', 267, '< 4', '<= 4', 'review drift: scope'),
        ('voice/src/engine.rs', 24, '= gpu;', '= !gpu;', 'review drift: voice'),
        ('src/antigravity.rs', 269, 'end_turn', 'early_stop', 'review drift: external'),
        ('src/agent.rs', 1306, 'goal.stopping(&turn.usage)', 'false', 'review drift: native,sigil'),
        ('src/agent/loopback.rs', 665, 'self.grant != ToolGrant::Goal', 'true', 'review drift: sigil'),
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


# The three local reviews refine decisions without classifying new profiles.
# Read one copy of the guide. --table changes only the primary selection rows.
def guide_block(lines, label):
    marker = '```' + label
    require(lines.count(marker) == 1, 'expected one guide block: ' + label)
    start = lines.index(marker) + 1
    for i in range(start, len(lines)):
        if lines[i].startswith('```'):
            require(lines[i] == '```' and i > start, 'bad guide block: ' + label)
            return lines[start:i]
    raise ValueError('unterminated guide block: ' + label)


# Partial information at a reached decision point. Never assign a profile
# status from a local branch. In particular, '?' is not false or failure.
SPLIT_HEADER = 'profile cut precondition axes partition anchors'.split()
SPLIT_PINS = {
    'external.permissions': '8cebc5c6a5f1a72eabf50cb0ea554bc6d88a6b504720ada220a08f43112b7ba0',
    'route.catalog': '64df0fe43f063410bad4bfb40dae3bcf33c6033ae9950ede227d2e5331e20a56',
    'scope.reconnect': '4fa2e0079f2d1856c635b1537f2c3f52c66cd73377fd044f421b2b121ce4c208',
    'voice.multi': '07d2ce70d9bb054504a1727e8ce7014bf575c4ad15768f924caabaab6403010d',
}


def split_span(profile, ref):
    # Exactly two additional reviewed build inputs, not a path wildcard or
    # an extension of the profile table's anchor grammar.
    if profile == 'voice.multi' and ref in {'.cargo/config.toml:1-4', 'voice/native/whisper.cmake:1-48'}:
        path, span = ref.split(':')
        lines = source(path)
        require(len(lines) == int(span.split('-')[1]), 'review voice build inputs')
        return '\n'.join(lines)
    return excerpt(ref)


def split_index(lines):
    from itertools import product
    require(lines and lines[0].split('\t') == SPLIT_HEADER, 'wrong split schema')
    groups = defaultdict(list)
    index = {}
    for line in lines[1:]:
        fields = line.split('\t')
        require(len(fields) == 6 and all(fields), 'bad local split')
        profile, cut, condition, axes, partition, refs = fields
        key = (profile, cut)
        require(profile in RESIDUAL and key not in index, 'unexpected or duplicate split')
        spans = [split_span(profile, ref) for ref in refs.split(';')]
        groups[profile].append('\0'.join([line, *spans]))
        domains = {}
        for axis in axes.split():
            name, _, values = axis.partition('=')
            choices = values.split(',')
            require(name and name not in domains and len(choices) == len(set(choices)) and
                    not {'*', '?', ''}.intersection(choices), 'bad local axis')
            domains[name] = choices
        require(1 <= len(domains) <= 5 and all(len(v) <= 5 for v in domains.values()), 'bad local domain')
        table = {}
        for rule in partition.split():
            pattern, _, action = rule.partition(':')
            values = pattern.split(',')
            require(len(values) == len(domains) and action and action != 'unknown', 'bad split rule')
            options = []
            for value, choices in zip(values, domains.values(), strict=True):
                require(value == '*' or value in choices, 'bad split value')
                options.append(choices if value == '*' else [value])
            for cell in product(*options):
                require(cell not in table, 'overlapping split: ' + cut)
                table[cell] = action
        require(table.keys() == set(product(*domains.values())), 'incomplete split: ' + cut)
        index[key] = (condition, domains, table)
    require(groups.keys() == RESIDUAL.keys() == SPLIT_PINS.keys(), 'missing split profile')
    for profile, records in groups.items():
        digest = hashlib.sha256('\0'.join(sorted(records)).encode()).hexdigest()
        require(digest == SPLIT_PINS[profile], 'local split drift: ' + profile)
    return index


def resolve(index, profile, cut, *facts):
    from itertools import product
    require((profile, cut) in index, 'unknown decision point')
    _, domains, table = index[profile, cut]
    known = {}
    for fact in facts:
        name, _, value = fact.partition('=')
        require(name in domains and name not in known and (value == '?' or value in domains[name]),
                'invalid or duplicate local fact')
        known[name] = value
    # Only observed inputs constrain the decision. Unreached subguards
    # cannot matter when every completion of the facts has the same action.
    possibilities = [choices if known.get(name, '?') == '?' else [known[name]]
                     for name, choices in domains.items()]
    answers = {table[cell] for cell in product(*possibilities)}
    return next(iter(answers)) if len(answers) == 1 else 'unknown'


def split_probes(lines, index):
    checks = [
        ('voice.multi', 'all-features', 'packages=default', 'root-only'),
        ('voice.multi', 'all-features', 'packages=workspace', 'request-mcv'),
        ('voice.multi', 'all-features', 'packages=excluded', 'omit-helper'),
        ('voice.multi', 'features', 'mix=mcv', 'request-mcv'),
        ('voice.multi', 'hook', 'entry=absent', 'no-hook-decision'),
        ('voice.multi', 'hook', 'entry=first cmake=older', 'stop-minimum'),
        ('voice.multi', 'hook', 'cmake=meets', 'unknown'),
        ('voice.multi', 'source', 'whisper=checked metal=?', 'unknown'),
        ('voice.multi', 'source', 'whisper=changed', 'stop-whisper-review'),
        ('voice.multi', 'source', 'whisper=checked metal=absent', 'select-whisper-only'),
        ('voice.multi', 'allocation', 'meta=ok buffer=fail', 'fatal-buffer'),
        ('voice.multi', 'allocation', 'scratch=ok', 'unknown'),
        ('scope.reconnect', 'switch', 'link=open stack=yes', 'no-end-then-close'),
        ('scope.reconnect', 'wait', 'next=timeout closed=?', 'unknown'),
        ('scope.reconnect', 'current', 'closed=yes output=present packet=end', 'attempt-write-then-return'),
        ('scope.reconnect', 'repair', 'before=open pair=ok after=?', 'unknown'),
        ('scope.reconnect', 'repair', 'before=open pair=ok after=closed', 'withhold-replay'),
        ('scope.reconnect', 'slot', 'match=connected space=yes', 'drop-busy'),
        ('scope.reconnect', 'selection', 'result=changed', 'attenuate-drop-request-clear'),
        ('scope.reconnect', 'eligibility', 'launch=bash bound=no', 'no-prepare'),
        ('scope.reconnect', 'eligibility', 'gate=pass launch=bash bound=yes grant=denied', 'prepare-tap'),
        ('scope.reconnect', 'prepare', 'eligible=no', 'refuse-before-replace'),
        ('scope.reconnect', 'request', 'weak=gone', 'ended'),
        ('scope.reconnect', 'install', 'pair=ok eligible=no', 'refuse-after-pair'),
        ('scope.reconnect', 'pair-finish', 'result=alias-sent reaper=err', 'alias-before-reaper-error'),
        ('scope.reconnect', 'child', 'mode=restore', 'read-alias'),
        ('scope.reconnect', 'exit', 'notice=disconnected', 'keep-current'),
        ('scope.reconnect', 'forward', 'next=invalid', 'stop-invalid'),
        ('scope.reconnect', 'retry', 'due=no', 'loop'),
        ('scope.reconnect', 'relay-read', 'record=end send=ok', 'enqueue-end-stop'),
        ('scope.reconnect', 'relay-connect', 'output=none due=yes replay=write-error', 'receive-detached-after-ready'),
        ('scope.reconnect', 'relay-next', 'next=end output=failed', 'detach-check-end-age'),
        ('scope.reconnect', 'probe', 'read=other-error', 'detach'),
        ('scope.reconnect', 'admission', 'response=ok fields=zero', 'reject-zero-after-echo'),
        ('scope.reconnect', 'inbox', 'state=item', 'slot-before-poll'),
        ('scope.reconnect', 'rebind', 'lease=ok entry=owned unlink=ok setup=fail', 'clear-after-unlink'),
        ('scope.reconnect', 'fresh', 'channel=ok base=positive spawn=ok gap=ok', 'select-new-incomplete'),
        ('scope.reconnect', 'replay-read', 'packet=totals', 'unknown'),
        ('scope.reconnect', 'replay-read', 'skip=positive packet=totals', 'ignore-keep-skip'),
        ('scope.reconnect', 'replay-read', 'skip=positive packet=end', 'stop-no-end'),
        ('scope.reconnect', 'poll', 'item=gone', 'disconnect-retry'),
        ('scope.reconnect', 'display', 'paused=yes', 'defer-display'),
        ('scope.reconnect', 'retention', 'size=over front=root', 'evict-through-root-advance-base'),
        ('scope.reconnect', 'retention', 'size=fit', 'retain-same-base'),
        ('route.catalog', 'target', 'operation=infer claude=yes gemini=yes separate=no', 'select-messages-strip-v1'),
        ('route.catalog', 'deployment', 'gateway=map gateway-hit=no session-hit=yes', 'keep-model'),
        ('route.catalog', 'credential', 'key=unnamed own=no', 'select-no-credential'),
        ('route.catalog', 'credential', 'key=? own=yes', 'unknown'),
        ('route.catalog', 'transport', 'headers=?', 'unknown'),
        ('route.catalog', 'chat-options', 'stream=on latched=no first=unsupported', 'latch-strip-call-again'),
        ('route.catalog', 'chat-options', 'latched=yes first=unsupported', 'send-without-options'),
        ('route.catalog', 'chat-pin', 'pin=empty source=b', 'pin-b-attempt'),
        ('route.catalog', 'chat-pin', 'pin=a source=a', 'attempt-pinned-a'),
        ('route.catalog', 'chat-pin', 'pin=a source=b', 'refuse-changed'),
        ('route.catalog', 'chat-pin', 'pin=a source=missing', 'refuse-lost'),
        ('route.catalog', 'chat-pin', 'source=b', 'unknown'),
        ('route.catalog', 'invalid-image', 'status=400 restore=yes', 'continue-restored'),
        ('external.permissions', 'event', 'id=absent owned=yes turn=yes', 'no-reply'),
        ('external.permissions', 'options', 'shape=ok allow=valid reject=valid choice=?', 'unknown'),
        ('external.permissions', 'options', 'shape=ok allow=invalid reject=valid', 'select-reject-once'),
        ('external.permissions', 'wire', 'size=within channel=accepted', 'return-enqueued'),
        ('external.permissions', 'writer', 'write=ok flush=?', 'unknown'),
    ]
    for profile, cut, facts, action in checks:
        require(resolve(index, profile, cut, *facts.split()) == action, 'wrong split: ' + cut)
    mutations = [
        ('mc:request-mc', 'mc:request-mv', 'local split drift: voice.multi'),
        ('excluded:omit-helper', 'excluded:request-mcv', 'local split drift: voice.multi'),
        ('first,older:stop-minimum', 'first,older:defer-source-check', 'local split drift: voice.multi'),
        ('checked,absent:select-whisper-only', 'checked,absent:stop-metal-review', 'local split drift: voice.multi'),
        ('ok,ok,fail:fatal-scratch', 'ok,ok,fail:graph-allocated', 'local split drift: voice.multi'),
        ('a,b:refuse-changed', 'a,b:pin-b-attempt', 'local split drift: route.catalog'),
        ('item:slot-before-poll', 'item:poll-before-slot', 'local split drift: scope.reconnect'),
        ('positive,totals:ignore-keep-skip', 'positive,totals:decrement-only', 'local split drift: scope.reconnect'),
        ('restore,*,*:read-alias', 'restore,*,*:launch-first', 'local split drift: scope.reconnect'),
        ('gone,*:unexpected-eof', 'gone,*:finish-end', 'local split drift: scope.reconnect'),
        ('connected,*,*:drop-busy', '*,*,*:drop-busy', 'overlapping split: slot'),
        (' no,no,no:pass-placeholder-check', '', 'incomplete split: address'),
        ('accepted:return-enqueued', 'accepted:agent-honored', 'local split drift: external.permissions'),
    ]
    for before, after, message in mutations:
        text = '\n'.join(lines)
        require(text.count(before) == 1, 'stale local mutation')
        try:
            split_index(text.replace(before, after).splitlines())
        except ValueError as error:
            require(str(error) == message, 'wrong local mutation diagnostic')
        else:
            raise ValueError('accepted broken conditional split')
    print(f'local splits: {len(checks)} decision checks; {len(mutations)} mutations rejected')


# Independent review contract. The edge table supplies the premises and
# source evidence, not the required joins, carried fields or event order.
EDGE_HEADER = 'edge parent neighbor carry guard consumer conditions paths'.split()
# Parent, contextual row (not evidence of this join), fields, principal
# guard and consumer, then required labeled local paths in canonical order.
EDGE_RULES = {
    'consent': ('external.permissions', 'external.agy', 'model,revision',
                'src/console/antigravity.rs:24-68', 'src/console/antigravity.rs:70-83',
                'before:yes>stale>no-open after:yes>fresh>open>stale>no-install '
                'stable:yes>fresh>open>fresh>install>clear-bash'),
    'phase': ('external.permissions', 'external.permission-repeat', 'session,phase,id,option',
              'src/antigravity.rs:305-319', 'src/antigravity.rs:350-389',
              'drain:prepare>cancel>enqueue foreign:prompt>cancel>enqueue '
              'repeat:prompt>ask>allow>enqueue>ask>deny>enqueue missing:prompt>no-reply>extend-deadline'),
    'pressure': ('external.permissions', 'external.queue-full', 'id,decision,capacity,control',
                 'src/antigravity/wire.rs:84-96', 'src/console/antigravity.rs:178-184',
                 'seven:allow>enqueue eight:allow>full>error>clear-agent>consume-input '
                 'stop:allow>full>try-cancel>interrupted>clear-agent>consume-input '
                 'lost:allow>enqueue>dequeue>writer-error>exit-writer'),
    'discovery': ('route.catalog', 'route.gateway-list', 'base,scope,items',
              'src/agent.rs:70-94', 'src/agent.rs:95-107',
              'equal:get-shared>same>cache-ok>list changed:get-shared>different>skip-cache>list '
              'error:get-shared>same>cache-error>warn>list'),
    'deployment': ('route.catalog', 'route.gateway-post', 'model,base,accounts,deployment,header',
                   'src/config.rs:623-638', 'src/agent.rs:592-618',
                   'empty:messages>raw>api-header>post-messages absent:messages>alias>api-header>post-messages '
                   'placeholder:shared>reject-address>no-get'),
    'identity': ('route.catalog', 'route.gateway-stream', 'chat-call,credential,options,pin,recovery',
                 'src/transport.rs:632-657', 'src/transport.rs:668-691',
                 'retry:pin-a>post-a>retry-503>same-recovery>select-b>changed>no-second-post '
                 'fallback:pin-a>post-a>options-400>latch>strip>fresh-recovery>keep-pin-a>'
                 'select-b>refuse-change>no-second-post '
                 'missing:pin-a>post-a>options-400>latch>strip>fresh-recovery>keep-pin-a>'
                 'missing-name-value>changed-error>no-second-post '
                 'stable:pin-a>post-a>retry-503>same-recovery>select-a>post-a>options-400>latch>strip>'
                 'fresh-recovery>keep-pin-a>select-a>post-a>retry-503>same-recovery>select-a>post-a '
                 'later:new-chat>empty-pin>latched>strip>fresh-recovery>select-b>pin-b>post-b'),
    'image': ('route.catalog', 'route.gateway-image-limit', 'stream,options,image,status,step,credential,pin,recovery',
              'src/transport.rs:1049-1071', 'src/agent.rs:1096-1111',
              'default:pin-a>post-image-options>options-400>latch>strip>fresh-recovery>keep-pin-a>'
              'select-a>post-image>image-422>remove>save>discard>turn-limit '
              'changed:pin-a>post-image-options>options-400>latch>strip>fresh-recovery>keep-pin-a>'
              'select-b>no-second-post>propagate '
              'override:buffer>strip>pin-a>post-image>options-400>propagate'),
    'acp-open': ('editor.agent', 'route.vertex-off',
                 'controller,bash-source,bash,descriptors,opt-in,route,binding,prompt,vertex,adc',
                 'src/acp.rs:142-187', 'src/acp.rs:285-326',
                 'root:chat>parsed>grant-mismatch sub:chat>parser-conflict '
                 'bad:sigil>invalid-descriptor>invalid-32602 deny:sigil>valid>no-opt-in>invalid-32602 '
                 'opt:sigil>valid>opt-in>chat-route>invalid-32602>no-lease '
                 'off:native>valid>lease>bash-off>empty-binding>hooks>opened>parse>feature-32000>no-worker '
                 'empty:native>valid>lease>bash-on>broker>publish>hooks>opened>invalid-32602>no-preflight '
                 'on:native>valid>lease>bash-on>broker>publish>hooks>opened>parse>feature-32000>no-worker '
                 'adc:native>valid>lease>bash-on>broker>publish>hooks>opened>parse>auth-32000>no-worker'),
    'acp-refresh': ('editor.native', 'native.gateway-switch',
                    'controller,session,model,protocol,base,key-name,mode,gateway',
                    'src/acp.rs:285-301', 'src/config.rs:578-600',
                    'model:native>reload>profile>recompute-chat>match>parse>check-credentials '
                    'sigil:sigil>reload>invalid-32602>no-refresh '
                    'endpoint:native>reload>profile>base-mismatch>reopen-32000 '
                    'key:native>reload>profile>key-name-mismatch>reopen-32000'),
    'return': ('external.agy', 'native.grant', 'target,revision,consent,parked-agent,control',
               'src/console/antigravity.rs:85-116', 'src/console/antigravity.rs:117-125',
               'early:stale>consume keep:valid>keep>consume late:valid>leave>stale>consume '
               'off:valid>leave>valid>configure>clear-agent>bash-off>replay>continue '
               'on:valid>leave>valid>configure>clear-agent>bash-on>replay>continue'),
    'run-mode': ('bench.rehearsal', 'bench.live',
                 'live,auth,threshold,image,docker-socket,team-socket,login,cwd',
                 'benchmarks/trajectory/coordinator.rs:23-44', 'benchmarks/trajectory/coordinator.rs:166-202',
                 'image:offline>image-only>cli-refuse socket:offline>docker-only>cli-refuse '
                 'auth:offline>auth>cli-refuse cap:offline>threshold>cli-refuse '
                 'missing-pair:live>no-pair>cli-refuse missing-team:live>no-team>cli-refuse '
                 'missing-cap:live>no-threshold>cli-refuse zero:live>experiment-start>zero>guard-refuse>no-image-check '
                 'missing-key:live>default>key-refuse>no-image-check '
                 'model-miss:live>codex>probe>auth-refuse>no-image-check '
                 'host:offline>skip-login>host>skip-team>work>loopback>acp '
                 'team:offline>skip-login>host>notify>work>loopback>acp '
                 'pair:offline>skip-login>isolate>skip-team>shadow>loopback>acp '
                 'isolated:offline>skip-login>isolate>notify>shadow>loopback>acp '
                 'key:live>default>key-ok>isolate>notify>shadow>api-key>guard>acp '
                 'codex:live>codex>probe>model-ok>isolate>notify>shadow>codex>guard>acp'),
    'run-isolation': ('bench.rehearsal', 'bench.live-guard', 'image,client,socket,grader,team,worker,mount',
                      'benchmarks/trajectory/coordinator.rs:316-355', 'benchmarks/trajectory/coordinator.rs:166-202',
                      'root:root>unsafe colon:colon>unsafe absent:no-client>refuse '
                      'socket:client>relative-socket>refuse tag:client>socket>tag>refuse '
                      'grader:checked>grade-ro>fail>no-start starting:checked>graders-ok>start-fail>no-workers '
                      'ready:started>open>ready-fail>no-register '
                      'shell:wrapper>recheck>work-check>no-pull>no-net>bash-rw '
                      'sealed:ready>register>prompt>drop-peer>grade-ro>seal>sealed-fail>skip-worker-check'),
    'run-match': ('bench.rehearsal', 'bench.live', 'live,auth,threshold,image,task,limits',
                  'benchmarks/trajectory/coordinator.rs:46-57', 'benchmarks/trajectory/observe.rs:42-79',
                  'host:offline>absent-vs-a>reject-mix image:offline>a-vs-b>reject-mix '
                  'team:offline>same-image>different-team>match mode:same-image>offline-vs-live>reject-mix '
                  'auth:live>api-key-vs-codex>reject-mix'),
    'scope-handoff': ('scope.reconnect', 'scope.closed-pair', 'tap,closed,alias,base,output,history',
                      'src/coderscope/terminal/link.rs:246-262', 'crates/coder-scope/src/live/relay.rs:96-133',
                      'before:switch>closed>no-pair paired:open>alias>switch>child-ready>inbox>closed>no-history-write '
                      'drain:open>alias>open>write-one>switch>write-two>install '
                      'partial:open>alias>open>write-one>write-error>no-install>defer'),
    'scope-order': ('scope.reconnect', 'scope.alias-busy', 'alias,notice,closed,ready,inbox,disconnected,end',
                    'crates/coder-scope/src/lib.rs:589-600', 'crates/coder-scope/src/lib.rs:542-588',
                    'late:eof>repair>ready>enqueue>switch>write-end>draw>busy-drop>poll-disconnect '
                    'early:eof>poll-disconnect>repair>ready>enqueue>switch>write-end>draw>resume>offer-end '
                    'full:eof>repair>ready>full-drop>keep-listening'),
    'scope-restart': ('scope.reconnect', 'scope.relay-end', 'chat,alias,output,age,arrival,slot,selection',
                      'crates/coder-scope/src/live/relay.rs:36-77', 'crates/coder-scope/src/lib.rs:560-600',
                      'old-last:switch>sleep-a>attach-b>select-b>replay-a>select-a '
                      'old-first:switch>sleep-a>replay-a>select-a>attach-b>select-b '
                      'expired:switch>return-a>attach-b>select-b'),
    'scope-overlap': ('scope.reconnect', 'scope.alias-resume', 'alias,base,offset,through,cursor,skip,paused',
                      'crates/coder-scope/src/live/terminal.rs:36-61',
                      'crates/coder-scope/src/live/terminal.rs:114-155',
                      'overlap:skip-two>ignore-totals>validate-skip>validate-skip>offer-totals>offer-end '
                      'invalid:skip-two>ignore-totals>stop-invalid equal:skip-zero>reuse-paused '
                      'gap:spawn>replace-incomplete>keep-pause'),
}
# Only these joins use supported parents. EDGE_RULES fixes the exact IDs.
LOCAL_EDGES = {'acp-open', 'acp-refresh', 'return', 'run-mode', 'run-isolation', 'run-match'}
EDGE_PINS = {
    'consent': '2b66ad8bae4f78906c5552a16cd57ec50fcd9eeae5e46a0be52a83b502d8e7a3',
    'phase': '35aeb2a73b190e94fa6bcb6ae61b9352af8aa03b30d94c4f5d01caf205758ad5',
    'pressure': 'fa947369cddea0949f218e46881139208cb78bfb4bc4aaf3870898a7813bd061',
    'discovery': '60b547638457e918b3c0ba9c30dd4c27b81cb4ef5c5cafabc32f76111d5814b6',
    'deployment': 'a638672746a9e30f2b70e255a19dd413522a1d7e45d04212aad44304af043475',
    'identity': '8dd683ecd0f573af4e3e70100bb9538e6b88d1b0b03ce75e9e66139d6b495b88',
    'image': '66de9263eea7c93e18d4f1b635388598a33b5268fa9d276b003cf834ade99878',
    'acp-open': '0e5a317e58e0ce4727eaa977e3e9ecbc0743156667fdac0cd4666dfa74a3b723',
    'acp-refresh': 'ab67d3eeb6464b3b143051d17d7b24587ef68870f448274f51900065f51de69d',
    'return': 'aca984f3c7e6ed9ae3e9cad8f9eb4f48f7bfc04f2a692c0a1af86a0d43299c36',
    'run-mode': 'ae7acbc522bbd61342169c937d79d28a13ac55a8ac57930a890a23b1bc20c847',
    'run-isolation': '61619e8c44952b0523544ce9a24adf3c8da7b17e2596f5a1fd69225a5715cc8c',
    'run-match': 'f4b56b06d757dd154eb0dc149aa0abf773b8a0c13ad7f1ea41171f3a92131970',
    'scope-handoff': '20b12ec61e60d96f31913986a940022d8f39edca65c9d0216ac46cfb428cb503',
    'scope-overlap': '409256d8feb73f190d701d65e3d43be609d501cb53470ac96a3f50dde290d03d',
    'scope-order': 'a8b0ef0f89db2117ca4c81c79af19c73e80765b376a947fab2f16859f9441f1a',
    'scope-restart': 'e2204cd13d013ef48380414c19fe0d6671f34c88aeb84d6bbea6ceab4fc043e6',
}


def check_edges(lines, profiles):
    require(lines and lines[0].split('\t') == EDGE_HEADER, 'wrong edge schema')
    require(EDGE_RULES.keys() == EDGE_PINS.keys(), 'wrong edge pin set')
    seen = set()
    for line in lines[1:]:
        cells = line.split('\t')
        require(len(cells) == len(EDGE_HEADER) and all(x and x == x.strip() for x in cells), 'bad edge row')
        edge, parent, neighbor, carry, guard, consumer, _, paths = cells
        require(edge in EDGE_RULES and edge not in seen, 'unknown or duplicate edge: ' + edge)
        seen.add(edge)
        owner, local, fields, first, last, expected = EDGE_RULES[edge]
        status = profiles.get(parent, {}).get('status')
        if edge in LOCAL_EDGES:
            linked = parent not in RESIDUAL and status == 'supported'
        else:
            linked = parent in RESIDUAL and status == 'unreviewed'
        require((parent, neighbor) == (owner, local) and linked and
                profiles.get(neighbor, {}).get('status') in ('supported', 'rejected'),
                'wrong edge link: ' + edge)
        require(carry == fields, 'wrong edge fields: ' + edge)
        left, right = guard.split(';'), consumer.split(';')
        require((left[0], right[0]) == (first, last), 'wrong edge endpoints: ' + edge)
        require(paths == expected, 'wrong ordered paths: ' + edge)
        refs = left + right
        require(len(refs) == len(set(refs)), 'duplicate edge range: ' + edge)
        spans = [excerpt(ref) for ref in refs]
        digest = hashlib.sha256('\0'.join([line, *spans]).encode()).hexdigest()
        require(digest == EDGE_PINS[edge], 'edge review drift: ' + edge)
    require(seen == EDGE_RULES.keys(), 'incomplete edge inventory')


def edge_probes(lines, profiles):
    def reject(trial, message):
        try:
            check_edges(trial, profiles)
        except ValueError as error:
            require(str(error) == message, 'wrong edge diagnostic: ' + str(error))
        else:
            raise ValueError('accepted mutation: ' + message)

    by_name = {line.split('\t')[0]: i for i, line in enumerate(lines)}
    i = by_name['phase']
    reject(lines[:i] + lines[i+1:], 'incomplete edge inventory')
    reject(lines + [lines[i]], 'unknown or duplicate edge: phase')
    cases = [
        ('discovery', 'route.catalog', 'external.permissions', 'wrong edge link'),
        ('pressure', 'external.queue-full', 'external.inactive', 'wrong edge link'),
        ('phase', 'session,phase,id,option', 'session,id,option', 'wrong edge fields'),
        ('phase', 'src/antigravity.rs:305-319', 'src/antigravity.rs:305-318', 'wrong edge endpoints'),
        ('deployment', 'src/agent.rs:592-618', 'src/agent.rs:285-318', 'wrong edge endpoints'),
        ('phase', ' foreign:prompt>cancel>enqueue', '', 'wrong ordered paths'),
        ('consent', 'open>stale>no-install', 'stale>open>no-install', 'wrong ordered paths'),
        ('phase', 'ask>deny>enqueue', 'ask>allow>enqueue', 'wrong ordered paths'),
        ('pressure', 'allow>enqueue>dequeue', 'allow>delivered>dequeue', 'wrong ordered paths'),
        ('discovery', 'different>skip-cache', 'different>cache-ok', 'wrong ordered paths'),
        ('deployment', 'empty:messages>raw', 'empty:messages>alias', 'wrong ordered paths'),
        ('identity', 'changed>no-second-post', 'changed>post-b', 'wrong ordered paths'),
        ('identity', 'strip>fresh-recovery>keep-pin-a>select-b', 'strip>select-b', 'wrong ordered paths'),
        ('identity', 'options,pin,recovery', 'options,recovery', 'wrong edge fields'),
        ('identity', 'keep-pin-a>select-b>refuse-change>no-second-post', 'reset-pin>select-b>post-b',
         'wrong ordered paths'),
        ('identity', 'fresh-recovery>keep-pin-a>select-a', 'same-recovery>keep-pin-a>select-a',
         'wrong ordered paths'),
        ('image', 'select-b>no-second-post>propagate', 'select-b>post-image>image-422', 'wrong ordered paths'),
        ('image', 'discard>turn-limit', 'discard>post-text', 'wrong ordered paths'),
        ('acp-open', 'editor.agent', 'route.catalog', 'wrong edge link'),
        ('acp-open', 'parsed>grant-mismatch', 'parser-conflict', 'wrong ordered paths'),
        ('acp-open', 'invalid-32602>no-preflight', 'feature-32000', 'wrong ordered paths'),
        ('acp-open', 'valid>no-opt-in', 'no-opt-in>valid', 'wrong ordered paths'),
        ('acp-open', 'chat-route>invalid-32602>no-lease', 'chat-route>lease>invalid-32602', 'wrong ordered paths'),
        ('acp-open', 'bash-off>empty-binding', 'bash-off>broker>publish', 'wrong ordered paths'),
        ('acp-open', 'lease>bash-on>broker>publish>hooks>opened>parse>feature-32000',
         'feature-32000', 'wrong ordered paths'),
        ('acp-open', 'parse>auth-32000', 'parse>feature-32000', 'wrong ordered paths'),
        ('acp-refresh', 'recompute-chat>match', 'recompute-chat>reopen-32000', 'wrong ordered paths'),
        ('acp-refresh', 'invalid-32602>no-refresh', 'reopen-32000', 'wrong ordered paths'),
        ('acp-refresh', 'key-name-mismatch>reopen-32000', 'key-name-mismatch>parse', 'wrong ordered paths'),
        ('return', 'leave>stale>consume', 'leave>stale>clear-agent', 'wrong ordered paths'),
        ('return', 'bash-off>replay', 'bash-on>replay', 'wrong ordered paths'),
        ('run-mode', 'docker-socket,team-socket', 'socket', 'wrong edge fields'),
        ('run-mode', 'image-only>cli-refuse', 'image-only>host', 'wrong ordered paths'),
        ('run-mode', 'no-team>cli-refuse', 'no-team>skip-team', 'wrong ordered paths'),
        ('run-mode', 'experiment-start>zero>guard-refuse', 'zero>cli-refuse', 'wrong ordered paths'),
        ('run-mode', 'isolate>skip-team>shadow', 'isolate>require-team>shadow', 'wrong ordered paths'),
        ('run-mode', 'notify>shadow>loopback', 'notify>shadow>api-key', 'wrong ordered paths'),
        ('run-mode', 'probe>auth-refuse>no-image-check', 'probe>default>key-ok', 'wrong ordered paths'),
        ('run-isolation', 'socket>tag>refuse', 'socket>tag>pull', 'wrong ordered paths'),
        ('run-isolation', 'grade-ro>fail>no-start', 'grade-ro>fail>host', 'wrong ordered paths'),
        ('run-isolation', 'open>ready-fail>no-register', 'open>register>ready-fail', 'wrong ordered paths'),
        ('run-isolation', 'no-net>bash-rw', 'no-net>bash-ro', 'wrong ordered paths'),
        ('run-isolation', 'seal>sealed-fail', 'sealed-fail>seal', 'wrong ordered paths'),
        ('run-match', 'absent-vs-a>reject-mix', 'absent-vs-a>match', 'wrong ordered paths'),
        ('run-match', 'different-team>match', 'different-team>reject-mix', 'wrong ordered paths'),
        ('run-match', 'api-key-vs-codex>reject-mix', 'api-key-vs-codex>match', 'wrong ordered paths'),
        ('scope-handoff', 'alias,base,output', 'alias,output', 'wrong edge fields'),
        ('scope-handoff', 'child-ready>inbox>closed', 'closed', 'wrong ordered paths'),
        ('scope-handoff', 'inbox>closed>no-history-write', 'inbox>closed>write-one', 'wrong ordered paths'),
        ('scope-handoff', 'switch>write-two>install', 'switch>abort', 'wrong ordered paths'),
        ('scope-order', 'busy-drop>poll-disconnect', 'poll-disconnect>resume', 'wrong ordered paths'),
        ('scope-order', 'draw>resume>offer-end', 'draw>busy-drop', 'wrong ordered paths'),
        ('scope-order', 'ready>full-drop', 'ready>accept', 'wrong ordered paths'),
        ('scope-restart', 'select-b>replay-a>select-a', 'select-b>replay-a>keep-b', 'wrong ordered paths'),
        ('scope-restart', 'return-a>attach-b', 'retry-a>attach-b', 'wrong ordered paths'),
        ('scope-overlap', 'through,cursor', 'cursor', 'wrong edge fields'),
        ('scope-overlap', 'overlap:skip-two', 'overlap:skip-zero', 'wrong ordered paths'),
        ('scope-overlap', 'ignore-totals>stop-invalid', 'ignore-totals>ignore-invalid', 'wrong ordered paths'),
        ('scope-overlap', 'replace-incomplete>keep-pause', 'join-across-gap', 'wrong ordered paths'),
        ('image', 'one removable', 'no removable', 'edge review drift'),
    ]
    for edge, old, new, reason in cases:
        trial = lines.copy()
        i = by_name[edge]
        require(trial[i].count(old) == 1, 'stale edge probe: ' + edge)
        trial[i] = trial[i].replace(old, new)
        reject(trial, reason + ': ' + edge)
    changes = [('phase', 'src/antigravity.rs', 246, 'false', 'true'),
               ('image', 'src/agent.rs', 1104, '== 400', '!= 400'),
               ('acp-open', 'src/acp.rs', 155, '!p.accepts_editor_mcp()', 'p.accepts_editor_mcp()'),
               ('acp-open', 'src/sdk/google.rs', 62, 'cfg!(feature = "vertex")', 'true'),
               ('acp-refresh', 'src/config.rs', 594, 'expected.select_model(&next.model);', ''),
               ('return', 'src/console/antigravity.rs', 121, 's.record.agent', 'true'),
               ('run-mode', 'benchmarks/trajectory/coordinator.rs', 316, 'opts.image.is_some()', 'opts.live'),
               ('run-mode', 'benchmarks/trajectory/login.rs', 62, 'n > 0.', 'n >= 0.'),
               ('run-isolation', 'benchmarks/trajectory/sandbox.rs', 39, '"ro"', '"rw"'),
               ('run-isolation', 'benchmarks/trajectory/sandbox.rs', 48, '--network=none', '--network=bridge'),
               ('run-match', 'benchmarks/trajectory/observe.rs', 69, ' && profiles.len() == 1', ''),
               ('scope-handoff', 'src/coderscope/terminal/link.rs', 253, '!closed.load', 'closed.load'),
               ('scope-order', 'crates/coder-scope/src/lib.rs', 590, 'browser::Browser::incoming', '|_| None'),
               ('scope-restart', 'src/console.rs', 379, 'if launch', 'if !launch'),
               ('scope-overlap', 'crates/coder-scope/src/live/terminal.rs', 40, 'feed.source.through()', 'feed.cursor()'),
               # Only the stripped send loses the shared pin. Leave the first send intact.
               ('identity', 'src/transport.rs', 653, 'send(&body)',
                'self.request("/chat/completions", Some(&body), None)')]
    for edge, path, number, old, new in changes:
        cached = source(path)
        require(old in cached[number - 1], 'stale edge source probe: ' + edge)
        try:
            cached[number - 1] = cached[number - 1].replace(old, new)
            reject(lines, 'edge review drift: ' + edge)
        finally:
            source.cache_clear()
    check_edges(lines, profiles)
    print(f'profile edges: {2 + len(cases) + len(changes)} controls rejected; originals rechecked')


# Local partitions for standalone run-session --program selection. Axis classes
# are fixed independently of the guide, not inferred from whatever it covers.
TASK_AXES = {
    'selector': ('no yes', 'default chat messages other'),
    'launch': ('off root task both', 'absent fit high', 'inherit full other'),
    'route': ('default chat messages', 'responses chat messages copilot',
              'direct gateway', 'auto api_key none other'),
    'policy': ('inherit full', 'full other invalid'),
    'limit': ('absent fit', 'missing null zero fit high invalid'),
    'grant': ('default chat messages', 'no yes', 'no yes', 'no yes', 'no yes', 'no yes'),
}
TASK_SITES = {
    'selector': 'src/main.rs:200-215 src/main.rs:431-444 src/program.rs:29-35 src/program.rs:136-141',
    'launch': 'src/main.rs:141-152 src/main.rs:200-215 src/main.rs:431-444 src/main.rs:468-484 '
              'src/main.rs:529-538 src/program.rs:29-46 src/program.rs:136-141 src/program.rs:231-233 '
              'src/program.rs:359-374 crates/sigil-runtime/src/text.rs:16-18',
    'route': 'src/session/task.rs:66-94 src/session/task.rs:104-114 src/config.rs:17-19 '
             'src/config.rs:480-498 src/program.rs:136-163 src/program.rs:378-391',
    'policy': 'src/program.rs:378-391 src/control.rs:230-241 src/agent/context.rs:17-31 '
              'src/session/task.rs:111-142',
    'limit': 'src/session/task.rs:145-174 src/session/task.rs:189-204 src/program.rs:459-481 '
             'crates/sigil-runtime/src/text.rs:16-18',
    'grant': 'src/program.rs:395-406 src/program.rs:435-457 src/control.rs:157-161 '
             'src/control.rs:168-185 src/control.rs:196-205 src/session/task.rs:111-125 '
             'src/session/task.rs:172-190 src/agent/loopback.rs:228-241 src/agent/loopback.rs:973-1008 '
             'crates/sigil-runtime/src/text.rs:24-36',
}
TASK_PINS = {
    'selector': '855d5d672c3038dae6d092cc3c8586704d75ac61571897a6702a0251e3b480b8',
    'launch': '0933fee46031d06e2843b9b9ce818aba777cc440bdc7f066f95580671d880d20',
    'route': '4d32e33537947dc8bef1fd3c1bd259561e041320e452031c89b84b0a135540fd',
    'policy': '080a37412dc33ee2b0d6321887e53f2f5cd4761a99b070fb993dc9fb03cc2e79',
    'limit': 'ff25c5ad374619be7dc14d68d1a83edee960e5934dacf543bf22cc68bede8bde',
    'grant': '3ca17b53a0eeefbdcf98101d88f9e79535b24b125e6e61dd3dfdcc189218a4f2',
}


def task_decision(cut, cell):
    if cut == 'selector':
        graph, pin = cell
        if pin == 'other' or (graph == 'no' and pin != 'default'):
            return 'parser-refusal'
        return 'reviewed-selector' if graph == 'yes' else 'native-selector'
    if cut == 'launch':
        shell, turns, policy = cell
        if shell in ('task', 'both'):
            return 'parser-bash'
        if shell == 'root':
            return 'grant-mismatch'
        if turns == 'high':
            return 'cli-cap'
        return 'cli-policy' if policy == 'other' else 'continue'
    if cut == 'route':
        pin, provider, via, mode = cell
        if pin == 'default':
            return 'chat-authority' if provider == 'responses' else 'require-responses'
        if provider != pin:
            return 'mismatch'
        if via != 'direct':
            return 'require-direct'
        return 'task-authority' if mode in ('auto', 'api_key', 'none') else 'require-mode'
    if cut == 'policy':
        cli, saved = cell
        effective = saved if cli == 'inherit' else cli
        return {'invalid': 'invalid-policy', 'other': 'require-full', 'full': 'open-next'}[effective]
    if cut == 'limit':
        cli, saved = cell
        if cli != 'absent':
            return 'cli-value'
        return {'missing': 'default-1000', 'null': 'clamp-65536', 'high': 'clamp-65536',
                'zero': 'refuse-zero', 'fit': 'configured-value', 'invalid': 'invalid-limit'}[saved]
    require(cut == 'grant', 'unknown task cut')
    pin, task, acp, interactive, agent, shell = cell
    if pin != 'default' and (task, acp, interactive) != ('yes', 'no', 'no'):
        return 'wrong-host'
    if agent == 'yes':
        return 'record-bash'
    return 'control-bash' if shell == 'yes' else 'no-tools'


def task_index(lines):
    from itertools import product
    require(TASK_AXES.keys() == TASK_SITES.keys() == TASK_PINS.keys(), 'wrong task review set')
    index = {cut: {} for cut in TASK_AXES}
    groups = defaultdict(list)
    for line in lines:
        parts = line.split()
        require(parts and parts[0] in index, 'unknown task cut')
        cut, *rest = parts
        require(len(rest) == len(TASK_AXES[cut]) + 1, 'wrong task width: ' + cut)
        choices = []
        for selector, domain in zip(rest[:-1], TASK_AXES[cut], strict=True):
            values = domain.split() if selector == '*' else selector.split('|')
            require(set(values) <= set(domain.split()), 'bad task selector: ' + cut)
            choices.append(values)
        for cell in product(*choices):
            require(cell not in index[cut], 'overlapping task guards: ' + cut)
            index[cut][cell] = rest[-1]
        groups[cut].append(line)
    for cut, axes in TASK_AXES.items():
        cells = set(product(*(axis.split() for axis in axes)))
        require(cells == index[cut].keys(), 'missing task cells: ' + cut)
        require(all(index[cut][cell] == task_decision(cut, cell) for cell in cells),
                'wrong task outcome: ' + cut)
        spans = [excerpt(ref) for ref in TASK_SITES[cut].split()]
        payload = [cut, *axes, *groups[cut], TASK_SITES[cut], *spans]
        require(hashlib.sha256('\0'.join(payload).encode()).hexdigest() == TASK_PINS[cut],
                'task source or rule drift: ' + cut)
    return index


def task_path(index, shell='off', turns='absent', policy='inherit', pin='default',
              provider='responses', via='direct', mode='auto', context='full', limit='missing'):
    # Conditional path, not an execution: assume intervening setup succeeds,
    # a stable effective route/policy, and the normal non-agent task host.
    require(index['selector']['yes', pin] == 'reviewed-selector', 'unexpected task selector')
    start = index['launch'][shell, turns, policy]
    if start != 'continue':
        return (start,)
    authority = index['route'][pin, provider, via, mode]
    path = (authority,)
    if authority not in ('chat-authority', 'task-authority'):
        return path
    path += (index['policy'][policy, context],)
    if path[-1] != 'open-next':
        return path
    path += (index['limit'][turns, limit],)
    if path[-1] in ('invalid-limit', 'refuse-zero'):
        return path
    return path + (index['grant'][pin, 'yes', 'no', 'no', 'no', 'no'],)


def task_probes(lines, index, profiles):
    # Join one representative per reviewed standalone operation. The
    # contrasting combinations below are not new classifications or runs.
    joins = [
        ('task', {}, 'chat-authority open-next default-1000 no-tools'),
        ('task-chat', dict(pin='chat', provider='chat'), 'task-authority open-next default-1000 no-tools'),
        ('task-messages', dict(pin='messages', provider='messages', mode='none'),
         'task-authority open-next default-1000 no-tools'),
        ('task-bash', dict(shell='task'), 'parser-bash'),
        ('task-mismatch', dict(pin='messages'), 'mismatch'),
        ('assertion', dict(pin='chat', provider='chat', via='gateway', mode='api_key'), 'require-direct'),
        ('task-google', dict(pin='messages', provider='messages', mode='other'), 'require-mode'),
        ('task-zero', dict(limit='zero'), 'chat-authority open-next refuse-zero'),
        ('task-cap', dict(limit='null'), 'chat-authority open-next clamp-65536 no-tools'),
    ]
    for seed, inputs, expected in joins:
        row = profiles['sigil.' + seed]
        provider = inputs.get('provider', 'responses')
        require((row['platform'], row['host'], row['controller'], row['provider'], row['features'],
                 row['permission'], row['status']) ==
                ('mac-linux', 'standalone', 'sigil', 'anthropic' if provider == 'messages' else provider,
                 'vertex' if seed == 'task-google' else 'cli', 'bash' if seed == 'task-bash' else 'no-shell',
                 'supported' if expected.endswith('no-tools') else 'rejected'), 'wrong task link: ' + seed)
        require(task_path(index, **inputs) == tuple(expected.split()), 'wrong task join: ' + seed)
    contrasts = [
        (dict(shell='root', policy='other'), 'grant-mismatch'),
        (dict(turns='high', policy='other'), 'cli-cap'),
        (dict(policy='other', provider='chat'), 'cli-policy'),
        (dict(via='gateway', mode='api_key'), 'chat-authority open-next default-1000 no-tools'),
        (dict(pin='messages', context='invalid'), 'mismatch'),
        (dict(pin='chat', provider='chat', context='other', limit='zero'), 'task-authority require-full'),
        (dict(pin='messages', provider='messages', mode='none', policy='full', context='other',
              turns='fit', limit='zero'), 'task-authority open-next cli-value no-tools'),
    ]
    for inputs, expected in contrasts:
        require(task_path(index, **inputs) == tuple(expected.split()), 'wrong task precedence: ' + expected)

    def reject(trial, reason):
        try:
            task_index(trial)
        except ValueError as error:
            require(str(error) == reason, 'wrong task diagnostic: ' + str(error))
        else:
            raise ValueError('accepted task mutation: ' + reason)

    changes = [
        ('selector yes other parser-refusal', 'selector yes other reviewed-selector',
         'wrong task outcome: selector'),
        ('launch task|both', 'launch task', 'missing task cells: launch'),
        ('launch root', 'launch root|task', 'overlapping task guards: launch'),
        ('root * * grant-mismatch', 'root * * parser-bash', 'wrong task outcome: launch'),
        ('route default responses * * chat-authority', 'route default responses * * task-authority',
         'wrong task outcome: route'),
        ('chat chat gateway * require-direct', 'chat chat gateway * task-authority', 'wrong task outcome: route'),
        ('messages messages direct other require-mode', 'messages messages direct other task-authority',
         'wrong task outcome: route'),
        ('policy full * open-next', 'policy full * require-full', 'wrong task outcome: policy'),
        ('limit fit * cli-value', 'limit fit * configured-value', 'wrong task outcome: limit'),
        ('limit absent null|high', 'limit absent null|large', 'bad task selector: limit'),
        ('grant chat|messages yes yes * * * wrong-host', 'grant chat|messages yes yes * * * no-tools',
         'wrong task outcome: grant'),
        ('grant default * * * no yes control-bash', 'grant default * * * no yes no-tools',
         'wrong task outcome: grant'),
    ]
    text = '\n'.join(lines)
    for old, new, reason in changes:
        require(text.count(old) == 1, 'stale task mutation: ' + old)
        reject(text.replace(old, new).splitlines(), reason)
    sites = [('route', 'src/program.rs', 152, 'is_null()', 'is_object()'),
             ('grant', 'src/program.rs', 447, 'is_none()', 'is_some()'),
             ('limit', 'src/session/task.rs', 169, '> 0', '>= 0')]
    for cut, name, line, old, new in sites:
        cached = source(name)
        require(old in cached[line - 1], 'stale task source probe: ' + cut)
        try:
            cached[line - 1] = cached[line - 1].replace(old, new)
            reject(lines, 'task source or rule drift: ' + cut)
        finally:
            source.cache_clear()
    task_index(lines)
    print(f'task selectors: {sum(map(len, index.values()))} cells; {len(joins)} joins; '
          f'{len(contrasts)} contrasts; {len(changes) + len(sites)} mutations rejected')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table', type=Path, default=TABLE)
    parser.add_argument('--probe', action='store_true')
    parser.add_argument('--local', nargs='+', metavar='ARG',
                        help='profile cut [axis=value ...]; omitted values or ? are unknown')
    args = parser.parse_args()
    try:
        records = args.table.read_text(encoding='utf8').splitlines()
        reviewed = validate(records)
        guide = source(TABLE.with_name('profiles.md'))
        splits = guide_block(guide, 'profile-splits-v1')
        edges = guide_block(guide, 'profile-edges-v1')
        tasks = guide_block(guide, 'task-selectors-v1')
        decisions = split_index(splits)
        check_edges(edges, reviewed)
        selectors = task_index(tasks)
        if args.local:
            require(len(args.local) >= 2, 'expected profile and cut')
            outcome = resolve(decisions, *args.local)
            condition = decisions[tuple(args.local[:2])][0]
            print(f'If reached: {condition}')
            print(f'local={outcome}; profile=unreviewed; external=unknown')
        print(f'profiles-v1: {len(records)-1} rows; {dict(Counter(STATUS.values()))}')
        if args.probe:
            probes(records)
            split_probes(splits, decisions)
            edge_probes(edges, reviewed)
            task_probes(tasks, selectors, reviewed)
    except (OSError, ValueError) as error:
        sys.exit(f'profiles: {error}')
