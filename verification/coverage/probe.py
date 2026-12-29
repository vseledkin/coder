#!/usr/bin/env python3
"""Black-box controls: never import the implementation or edit original evidence."""
import argparse
import csv
import io
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ACCOUNT = 'src/goal.rs::Goal::account'
RUN = 'src/agent.rs::run'
GOOGLE = 'src/sdk/google.rs::Google::token'


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def verify(text):
    rows = list(csv.DictReader(io.StringIO(text), delimiter='\t', quoting=csv.QUOTE_NONE))
    check(rows and all(r['schema'] == 'coverage-v1' and r['gap'] for r in rows), 'schema / gaps')
    for row in rows:
        if row['scope'] in ('workspace', 'operations'):
            check(all(row[key] not in ('unknown', '-') for key in ('entry', 'state-owner', 'effect')),
                  'missing source context: ' + row['subject'])
    check(all(r['evidence'] == 'source-note' and not r['state-owner'].startswith('module: ') for r in rows
              if r['kind'] == 'cfg' and r['scope'] == 'workspace'), 'unattributed guard')
    check(any(r['subject'] == RUN and r['kind'] == 'function' and
              r['state-owner'] == 'Session / Control' for r in rows), 'module masked a reviewed owner')
    functions = [r for r in rows if r['kind'] == 'function']
    check(not any(r['state-owner'].startswith('module: ') or r['effect'].startswith('module scope: ')
                  for r in functions if r['scope'] == 'workspace'), 'module masked an individual review')
    notes = {name: (owner, entry, effect) for _, name, owner, entry, effect in
             (line.split('\t') for line in (HERE/'owners.tsv').read_text().splitlines() if not line.startswith('#'))}
    check({r['subject'] for r in functions if r['scope'] == 'workspace'} == notes.keys(), 'individual owner coverage')
    for row in functions:
        if row['scope'] == 'workspace':
            owner, entry, effect = notes[row['subject']]
            check(row['state-owner'] == owner and (row['evidence'] == 'replay-link' or
                  (row['entry'], row['effect']) == (entry, effect)), 'masked owner note: ' + row['subject'])
    keys = {(r['subject'], r['guard'], r['sha256']) for r in functions}
    sites = [r for r in rows if r['kind'] == 'syntax']
    check(Counter((r['subject'], r['guard'], r['sha256']) for r in sites) ==
          Counter({(r['subject'], r['guard'], r['sha256']): 1 for r in functions
                   if r['scope'] == 'workspace'}), 'site inventory')
    for suffix, required in [('agent.rs::continue_goal', ['arg:session', '.goal_waiting', 'check_cost']),
                             ('coderscope/terminal.rs::Tap::permits', ['writes=-', '.close', 'no_hooks']),
                             ('session/shared.rs::Session::refresh', ['*self', 'Self::open_locked'])]:
        check(any(r['subject'] == 'src/'+suffix and all(term in r['effect'] for term in required)
                  for r in sites), 'lost decision sites: ' + suffix)
    baseline = Path('verification/system-symbols.tsv').read_text().splitlines()
    check(len(keys) == len(baseline) and {'\t'.join(k) for k in keys} == set(baseline), 'symbol universe')
    contracts = [line.split('\t') for line in Path('verification/system-contracts.tsv').read_text().splitlines()
                 if not line.startswith('#')]
    linked = [r for r in functions if r['evidence'] == 'replay-link']
    check(Counter((r['subject'], r['guard'], r['receipt']) for r in linked) ==
          Counter((c[0], c[1], c[7]) for c in contracts), 'lost or invented links')
    check(len(functions) == len(keys) + len(linked) - len({(r['subject'], r['guard']) for r in linked}),
          'unexpected function multiplicity')
    check({r['receipt'] for r in linked if r['subject'] == ACCOUNT} ==
          {'goalRecovery', 'goalCacheEvidence', 'goalLifecycle', 'goalWindowUnknown', 'writerPair',
           'foregroundEvidence', 'successiveStops', 'goalRetryUsage', 'goalSummaryMixed', 'goalResumeParts',
           'goalForcedContext', 'manualOwnership'},
          'shared declaration')
    check(all(r['theorem'] == '-' and r['level'] == '-' and r['receipt'] == '-'
              for r in rows if r['evidence'] != 'replay-link'), 'evidence leaked to unlinked rows')
    check({r['target'] for r in rows if r['kind'] in ('bin', 'lib')} == {
        'bin:coder', 'bin:coder-scope', 'bin:coder-voice', 'lib:coder_scope', 'lib:coder_observe',
        'lib:scope_window', 'lib:sigil_lang', 'lib:sigil_runtime'}, 'Cargo targets')
    check({r['subject'] for r in rows if r['kind'] == 'feature'} == {
        'coder:default', 'coder:vertex', 'coder-voice:default', 'coder-voice:metal',
        'coder-voice:cuda', 'coder-voice:vulkan'}, 'Cargo features')
    check(len({r['guard'] for r in functions if r['subject'] == GOOGLE and r['scope'] == 'workspace'}) == 2,
          'guarded alternatives collapsed')
    check(any(r['kind'] == 'cfg' and r['subject'].startswith('src/acp.rs:') and
              r['guard'] == 'cfg!(feature = "vertex")' for r in rows), 'non-signature feature path')
    check(any(r['subject'].startswith('src/agent/tool_cut/goal.rs::') and r['guard'] == '-'
              and r['evidence'] == 'excluded' for r in functions), 'inherited test guard')
    check(any(r['subject'] == 'crates/sigil-runtime/src/tests.rs::handles' and r['kind'] == 'inline'
              and r['scope'] == 'test' and r['evidence'] == 'excluded' for r in rows),
          'inherited restricted-visibility module')
    check(any(r['subject'] == 'voice/src/spacing.rs' and r['target'] == 'bin:coder,bin:coder-voice'
              for r in rows), 'shared module lost')
    tracked = subprocess.check_output(['git', 'ls-files', '-z']).decode().split('\0')
    scripts = {p for p in tracked if p.startswith(('scripts/', '.github/workflows/')) or p.endswith(('.sh', '.py'))}
    check(scripts <= {r['subject'] for r in rows if r['kind'] == 'script'}, 'operational scripts')
    check(any(r['kind'] == 'graph' and r['subject'] == 'benchmarks/sigil/coder.sgl'
              and r['scope'] == 'workspace' for r in rows), 'reviewed graph excluded')
    check(any(r['kind'] == 'foreground' and r['subject'].endswith('::goal') and r['entry'] == '/goal'
              for r in rows), 'submission anchor missing')
    print(f'Validated {len(rows)} rows: {len(keys)} declarations, {len(linked)} replay links.')


def exercise(directory, indexes):
    for name in ('system-contracts.tsv', 'system-symbols.tsv', 'system-sites.tsv', 'rust-tests.txt', 'system-functions.txt'):
        shutil.copyfile(Path('verification')/name, directory/name)
    for name in ('contract-index.tsv', 'proof-index.tsv'):
        shutil.copyfile(indexes/name, directory/name)
    shutil.copyfile(HERE/'owners.tsv', directory/'owners.tsv')
    shutil.copyfile(HERE/'modules.tsv', directory/'modules.tsv')
    shutil.copyfile(HERE/'supplement.tsv', directory/'supplement.tsv')
    command = [sys.executable, '-B', HERE/'matrix.py', '--indexes', directory,
               '--verification', directory, '--owners', directory/'owners.tsv', '--modules', directory/'modules.tsv',
               '--supplement', directory/'supplement.tsv']

    def run(*options, error=None):
        result = subprocess.run([*command, *options], text=True, capture_output=True, timeout=20)
        if error is None:
            check(result.returncode == 0 and not result.stderr, 'positive control: ' + result.stderr)
        else:
            check(result.returncode == 1 and result.stderr == f'coverage: {error}\n' and not result.stdout,
                  f'expected only {error}, got {result.returncode}: {result.stderr}')
        return result.stdout

    matrix = run()
    verify(matrix)
    (directory/'matrix.tsv').write_text(matrix)
    compare = ['--check', directory/'matrix.tsv']
    locked = ['--summary', '--check', HERE/'pins.tsv']
    run(*compare)
    run(*locked)

    def mutate(name, file, predicate, change, expected, *options):
        path = directory/file
        before = path.read_text()
        lines = before.splitlines(keepends=True)
        ids = [i for i, line in enumerate(lines) if predicate(line)]
        check(len(ids) == 1, f'{name}: expected one mutation site, found {len(ids)}')
        index = ids[0]
        lines[index] = change(lines[index])
        edited = ''.join(lines)
        check(edited != before, name + ': no change')
        try:
            path.write_text(edited)
            run(*options, error=expected)
        finally:
            path.write_text(before)
        print('Rejected:', name)

    def drop(_):
        return ''

    def stale(line):
        fields = line.rstrip('\n').split('\t')
        fields[3] = '0' * 64
        return '\t'.join(fields) + '\n'

    index = 'contract-index.tsv'
    module = lambda line: line.startswith('src/agent.rs\t')
    mutate('missing module authority', 'modules.tsv', module, drop, 'module authority mismatch')
    mutate('duplicate module authority', 'modules.tsv', module, lambda s: s+s,
           'duplicate module authority: src/agent.rs')
    mutate('incomplete module authority', 'modules.tsv', module,
           lambda s: s.replace('agent loop', 'unknown'), 'incomplete module authority: src/agent.rs')
    mutate('redirected module owner', 'modules.tsv', module,
           lambda s: s.replace('Foreground controller', 'Observer'), 'summary drift', *locked)
    site = lambda s: s.startswith('src/agent.rs::continue_goal\t')
    mutate('lost direct sites', 'system-sites.tsv', site, drop, 'missing function footprint')
    mutate('duplicate direct sites', 'system-sites.tsv', site, lambda s: s+s,
           'duplicate footprint: src/agent.rs::continue_goal')
    mutate('wrong direct owner', 'system-sites.tsv', site,
           lambda s: s.replace('continue_goal', 'other_goal'), 'stale or orphan footprint: src/agent.rs::other_goal')
    mutate('lost cost guard call', 'system-sites.tsv', site,
           lambda s: s.replace(';check_cost', ''), 'summary drift', *locked)
    mutate('missing symbol', 'system-symbols.tsv', lambda s: s.startswith(RUN+'\t'), drop,
           'declaration multiplicity mismatch: src/agent.rs')
    mutate('duplicate symbol', 'system-symbols.tsv', lambda s: s.startswith(RUN+'\t'), lambda s: s+s,
           'duplicate declaration: ' + RUN)
    mutate('missing unlinked row', index, lambda s: '\tsrc/main.rs::main\t' in s, drop,
           'index coverage mismatch: src/main.rs::main')
    mutate('lost foreground evidence receipt', index,
           lambda s: ACCOUNT in s and 'foregroundEvidence' in s, drop,
           'index coverage mismatch: ' + ACCOUNT)
    mutate('lost writer pair receipt', index, lambda s: ACCOUNT in s and 'writerPair' in s, drop,
           'index coverage mismatch: ' + ACCOUNT)
    mutate('lost manual ownership receipt', index, lambda s: ACCOUNT in s and 'manualOwnership' in s, drop,
           'index coverage mismatch: ' + ACCOUNT)
    mutate('lost recall gate receipt', index, lambda s: 'src/agent/context.rs::Policy::pinned' in s and 'hybridOverflow' in s, drop,
           'index coverage mismatch: src/agent/context.rs::Policy::pinned')
    mutate('lost forced context receipt', index, lambda s: ACCOUNT in s and 'goalForcedContext' in s, drop,
           'index coverage mismatch: ' + ACCOUNT)
    mutate('lost usage window receipt', index, lambda s: ACCOUNT in s and 'goalWindowUnknown' in s, drop,
           'index coverage mismatch: ' + ACCOUNT)
    mutate('lost lifecycle receipt', index, lambda s: ACCOUNT in s and 'goalLifecycle' in s, drop,
           'index coverage mismatch: ' + ACCOUNT)
    mutate('lost second receipt', index, lambda s: ACCOUNT in s and 'goalCacheEvidence' in s, drop,
           'index coverage mismatch: ' + ACCOUNT)
    for receipt, theorem in [('systemGoalHistory', 'Session.engines_agree'),
                             ('foregroundDelivery', 'VisitBridge.foreground')]:
        def binding(line, name=receipt):
            return '\t'+RUN+'\t' in line and '\t'+name+'\t' in line
        mutate('stale body: ' + receipt, index, binding, stale, 'orphan or stale index: ' + RUN)
        mutate('redirected theorem: ' + receipt, index, binding,
               lambda s, name=theorem: s.replace(name, 'Recovery.durable'), 'index coverage mismatch: ' + RUN)
        mutate('duplicate receipt: ' + receipt, index, binding, lambda s: s+s, 'duplicate index row: ' + RUN)
        mutate('lost binding: ' + receipt, index, binding, drop, 'index coverage mismatch: ' + RUN)
    mutate('non-theorem', 'proof-index.tsv', lambda s: '\tCoder.System.Session.engines_agree\t' in s,
           lambda s: s.replace('\ttheorem\t', '\tpredicate\t'), 'not an indexed theorem: Coder.System.Session.engines_agree')
    mutate('invented proof level', 'proof-index.tsv', lambda s: '\tCoder.System.Session.engines_agree\t' in s,
           lambda s: 'L6 invented' + s[s.index('\t'):], 'bad theorem level: Coder.System.Session.engines_agree')
    mutate('stale guard', index, lambda s: GOOGLE in s and 'not (' in s,
           lambda s: s.replace('vertex', 'missing'), 'orphan or stale index: ' + GOOGLE)
    mutate('missing receipt owner', 'rust-tests.txt', lambda s: s.endswith(' systemGoalHistory\n'), drop,
           'wrong test owner: systemGoalHistory')
    for symbol in (RUN, 'src/session.rs::Session::checkpoint', 'src/acp.rs::serve',
                   'src/agent/context.rs::Memory::project', 'src/session.rs::Session::replace_history'):
        mutate('missing replay state owner: ' + symbol, 'owners.tsv',
               lambda s: '\t'+symbol+'\t' in s, drop, 'missing replay owner: ' + symbol)
    for symbol in ('src/agent/context.rs::Memory::load', 'crates/coder-scope/src/browser.rs::Browser::draw',
                   'src/history.rs::Record::read', 'src/usage/economics.rs::Ledger::save',
                   'src/compaction.rs::Measurement::validate', 'src/session.rs::Session::save'):
        mutate('missing individual review: ' + symbol, 'owners.tsv',
               lambda s: '\t'+symbol+'\t' in s, drop, 'missing individual source review: ' + symbol)
    # The native call sits inside ensure!, outside the lexical call visitor.
    mutate('lost macro-hidden inference', 'owners.tsv',
           lambda s: '\tvoice/src/isolation/graph.rs::Network::run\t' in s,
           drop, 'missing individual source review: voice/src/isolation/graph.rs::Network::run')
    mutate('tool environment attributed to lifecycle hook', 'owners.tsv',
           lambda s: '\tsrc/hooks.rs::environment\t' in s,
           lambda s: s.replace('Ordinary tool command environment', 'Hook child environment'),
           'summary drift', *locked)
    mutate('lost optional voice log persistence', 'owners.tsv',
           lambda s: '\tsrc/terminal/voice.rs::Helper::spawn\t' in s,
           lambda s: s.replace('attempt append or create for CODER_VOICE_LOG else discard stderr',
                               'always discard stderr'), 'summary drift', *locked)
    mutate('publication mistaken for default action', 'matrix.tsv',
           lambda s: '\tscripts/publish-voice-model.sh\t' in s,
           lambda s: s.replace('only first argument --publish requests', 'always request'),
           'matrix drift', *compare)
    mutate('candidate mistaken for installed transcript', 'owners.tsv',
           lambda s: '\tsrc/compaction.rs::Measurement::validate\t' in s,
           lambda s: s.replace('Candidate transcript', 'Replacement history'), 'summary drift', *locked)
    mutate('socket write confused with queue', 'owners.tsv',
           lambda s: '\tsrc/coderscope/terminal/link.rs::send\t' in s,
           lambda s: s.replace('Relay socket', 'Link stack and output channel'), 'summary drift', *locked)
    mutate('missing adapter masked as unknown', 'owners.tsv', lambda s: '\tsrc/acp.rs::reader\t' in s,
           drop, 'missing individual source review: src/acp.rs::reader')
    mutate('module effect substituted for an individual review', 'owners.tsv',
           lambda s: '\tsrc/acp.rs::serve\t' in s,
           lambda s: s.rsplit('\t', 1)[0] + '\tmodule scope: ACP routing\n',
           'missing individual source review: src/acp.rs::serve')
    vertex = lambda s: s.startswith('vertex\t')
    mutate('missing ACP feature consumer', 'supplement.tsv', vertex,
           lambda s: s.replace(';src/acp.rs:313-318', ''), 'guard attribution: src/acp.rs:314:34')
    mutate('two owners of one feature path', 'supplement.tsv', vertex,
           lambda s: s.replace('313-318', '313-318,314'), 'guard attribution: src/acp.rs:314:34')
    mutate('production path classified as test', 'supplement.tsv', vertex,
           lambda s: s.replace('optional', 'test'), 'non-product guard: src/acp.rs:314:34')
    mutate('drawing cells mistaken for writing the frame', 'owners.tsv',
           lambda s: 'src/terminal/output.rs::' in s and '::draw\t' in s,
           lambda s: s.replace('no physical frame write here', 'write physical frame'), 'summary drift', *locked)
    mutate('removed operational script', 'matrix.tsv', lambda s: '\tscripts/mbx-cargo\t' in s,
           drop, 'matrix drift', *compare)
    mutate('removed test exclusion', 'matrix.tsv', lambda s: '\tmodule\ttest\tsrc/receipts.rs\t' in s,
           drop, 'matrix drift', *compare)
    mutate('lost pub(crate) test namespace', 'matrix.tsv',
           lambda s: '\tinline\ttest\tcrates/sigil-runtime/src/tests.rs::handles\t' in s,
           drop, 'matrix drift', *compare)
    mutate('removed feature', 'matrix.tsv', lambda s: '\tfeature\tworkspace\tcoder:vertex\t' in s,
           drop, 'matrix drift', *compare)
    # Remove the same unlinked declaration from all five mutually checked
    # inputs. Internal joins are now consistent; the independent pins must fail.
    names = ['system-functions.txt', 'system-symbols.tsv', 'system-sites.tsv', 'owners.tsv', index]
    originals = {directory/name: (directory/name).read_text() for name in names}
    try:
        for path, original in originals.items():
            if path.name == 'system-functions.txt':
                edited = original.replace('src/main.rs app_env ', 'src/main.rs ')
            else:
                edited = ''.join(line for line in original.splitlines(keepends=True)
                                 if 'src/main.rs::app_env\t' not in line)
            check(edited != original, 'coordinated deletion fixture')
            path.write_text(edited)
        run(*locked, error='summary drift')
        print('Rejected: coordinated deletion of an unlinked function')
    finally:
        for path, original in originals.items():
            path.write_text(original)
    run(*compare)
    print('Restored positive control passed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--indexes', type=Path, default=Path('target/verification'))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(tmp), args.indexes)
