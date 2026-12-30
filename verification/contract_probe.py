"""Challenge the live proof index in isolated copies, without rebuilding Lake."""

import json
import os
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from controls import workers


def check(case):
    expected, contracts, symbols = case
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name in ['ProofIndex.lean', 'system-functions.txt', 'features.tsv', 'rust-tests.txt']:
            shutil.copyfile(name, root / name)
        (root / 'system-contracts.tsv').write_text('\n'.join(contracts) + '\n')
        (root / 'system-symbols.tsv').write_text('\n'.join(symbols) + '\n')
        result = subprocess.run(
            ['lean', '--json', '-DwarningAsError=true', 'ProofIndex.lean'], cwd=root,
            env=dict(os.environ, LEAN_NUM_THREADS='1', CODER_PROOF_INDEX=str(root / 'proof-index.tsv')),
            text=True, capture_output=True, timeout=90, check=False,
        )
        diagnostics = [json.loads(line) for line in result.stdout.splitlines() if line.startswith('{')]
        errors = [d['data'] for d in diagnostics if d.get('severity') == 'error']
        if result.returncode != 1 or errors != [expected]:
            raise RuntimeError(f'Expected only {expected!r}, got {result.returncode}: '
                               f'{result.stdout}{result.stderr}')
        return expected


def mutations():
    contracts = Path('system-contracts.tsv').read_text().splitlines()
    symbols = Path('system-symbols.tsv').read_text().splitlines()
    key = 'src/agent.rs::run'
    bound = [r for r in contracts if r.startswith(key + '\t-\t')]
    row = next(r for r in bound if '\tsystemGoalHistory\t' in r)
    trace = next(r for r in bound if '\tforegroundDelivery\t' in r)
    fields = row.split('\t')
    others = [r for r in contracts if r != row]

    lib = next(r for r in contracts if '\tmixedRuntime\t' in r)
    wrong = lib.replace('\ttests::mixed_runtime\t', '\ttests::handles::private_handles\t')
    yield (lib.split('\t')[0] + ': wrong receipt owner: mixedRuntime',
           [wrong if r == lib else r for r in contracts], symbols)

    def change(column, value):
        edited = fields.copy()
        edited[column] = value
        return '\t'.join(edited)

    yield f'Required Rust contract missing: {key}', [r for r in contracts if r not in bound], symbols
    for selected in (row, trace):
        remaining = [r for r in contracts if r != selected]
        yield f'Required Rust contract redirected: {key}', remaining, symbols
    yield f'Required Rust contract redirected: {key}', others + [change(5, 'System.Recovery.durable')], symbols
    yield f'Stale Rust contract fingerprint: {key}\t-', others + [change(2, '0' * 64)], symbols
    yield f'{key}: wrong receipt owner: {fields[7]}', others + [change(6, 'goal::ordered_goal_batch')], symbols
    yield f'{key}: not a theorem: Coder.goalBatch', others + [change(5, 'goalBatch')], symbols
    yield f'Duplicate Rust contract: {key}\t-', contracts + [row], symbols
    yield f'Orphan Rust contract: {key}_absent\t-', contracts + [change(0, key + '_absent')], symbols
    # A recovery receipt must not mask a lost or stale foreground binding.
    shared = 'src/goal.rs::Goal::account'
    second = next(r for r in contracts if r.startswith(shared + '\t-\t') and '\tgoalCacheEvidence\t' in r)
    remaining = [r for r in contracts if r != second]
    yield f'Required Rust contract redirected: {shared}', remaining, symbols
    altered = second.split('\t')
    altered[2] = '0' * 64
    yield f'Stale Rust contract fingerprint: {shared}\t-', remaining + ['\t'.join(altered)], symbols
    yield f'Duplicate Rust contract: {shared}\t-', contracts + [second], symbols
    symbol = next(s for s in symbols if s.startswith(key + '\t-\t'))
    yield f'Duplicate Rust symbol: {key}\t-', contracts, symbols + [symbol]
    yield f'Missing Rust declaration: {key}', contracts, [s for s in symbols if s != symbol]


if __name__ == '__main__':
    with ThreadPoolExecutor(workers()) as pool:
        for diagnostic in pool.map(check, mutations()):
            print('Rejected:', diagnostic)
