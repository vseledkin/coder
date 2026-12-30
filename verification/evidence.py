"""Run prebuilt, offline conformance examples. Only the parent publishes receipts."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
import time


@dataclass(frozen=True)
class Producer:
    name: str
    command: tuple
    extra: tuple[str, ...] = ()
    slots: int = 1

    def outputs(self):
        return (self.name, *self.extra)


def plan(debug: Path, stage: Path, serial: bool):
    binary = debug / 'coder'
    examples = debug / 'examples'
    sigil = {
        'loopback': 'sigilLoopback', 'recovery': 'sigilRecovery', 'tool': 'sigilTools',
        'repair': 'sigilRepair', 'projection': 'sigilProjection', 'steering': 'sigilSteered',
        'manual': 'sigilManual', 'checkpoint': 'sigilCheckpoint', 'queue': 'sigilQueue',
        'disconnect': 'sigilDisconnect', 'storage': 'sigilStorage', 'billing': 'sigilBilling',
        'replacement': 'sigilReplacement', 'progress': 'sigilProgress', 'joint': 'sigilJoint',
        'overhead': 'sigilOverhead', 'lease': 'sigilLease',
    }
    full = [examples / 'sigil_full', '--coder', binary, '--program', 'benchmarks/sigil/coder.sgl']
    registry = [examples / 'trajectory', 'tasks', 'validate']
    if not serial:
        full.append('--parallel-comparisons')
        registry.append('--parallel')
    for flag, name in sigil.items():
        full.extend([f'--{flag}-observations', stage / 'sigilFull' / f'{name}.json'])
    replay = stage / 'sigilReplay'
    # Start the long jobs first. The two calibrators keep fresh, isolated Cargo
    # trees; neither shares the target or cache of the example builds.
    return [
        Producer('sigilFull', tuple(full), tuple(sigil.values()), 4),
        Producer('task-registry', tuple(registry), slots=3),
        Producer('usageRepair', (examples / 'usage_repair', 'receipt')),
        Producer('workPlanner', (examples / 'work_planner', binary)),
        Producer('sigilReplay', (examples / 'sigil_replay', binary, replay / 'sigilGraph.json',
                                 replay / 'sigilFrames.json'), ('sigilGraph', 'sigilFrames')),
        Producer('semanticReplay', (examples / 'context_once', '--structured', '--model',
                                    'gpt-6.3-astra', '--coder', binary)),
        Producer('checkpointReplay', (examples / 'cache_replay', 'fixture')),
        Producer('adaptiveReplay', (examples / 'cache_replay', 'adaptive-fixture')),
        Producer('continuationReplay', (examples / 'cache_replay', 'continuation-fixture')),
        Producer('scopeReplay', (examples / 'scope_replay',)),
        Producer('scopeStream', (examples / 'scope_stream',)),
        Producer('scopeProducer', (examples / 'scope_producer',)),
        Producer('scopeDispatch', (examples / 'scope_live', '--receipt')),
        Producer('scopeEdges', (examples / 'scope_live', '--edges')),
    ]


def collect(root: Path, stage: Path, tasks: list[Producer], workers: int):
    # One base slot per worker; reserve every nested job's extras up front.
    costs = [task.slots for task in tasks]
    if (not costs or min(costs) < 1 or workers < 1
            or workers + sum(cost - 1 for cost in costs) > 10):
        raise ValueError('invalid evidence worker budget')
    names = [name for task in tasks for name in task.outputs()]
    if len(set(names)) != len(names) or any((root / f'{name}.json').exists() for name in names):
        raise ValueError('duplicate or stale evidence')
    stage.mkdir()

    def produce(task):
        directory = stage / task.name
        directory.mkdir()
        start = time.monotonic()
        with (directory / f'{task.name}.json').open('xb') as out:
            subprocess.run(task.command, stdout=out, check=True,
                           env=dict(os.environ, CODER_TEST_RECEIPTS=str(directory)))
        files = sorted(directory.iterdir())
        if ([f.name for f in files] != sorted(f'{name}.json' for name in task.outputs())
                or any(f.is_symlink() or not f.is_file() or not f.stat().st_size for f in files)):
            raise ValueError(f'incomplete or unexpected evidence from {task.name}')
        return files, time.monotonic() - start

    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(produce, tasks))
    # map joins in plan order. No child can write another producer's stdout,
    # and exclusive links cannot replace a previously registered test receipt.
    for task, (files, elapsed) in zip(tasks, results, strict=True):
        print(f'Evidence {task.name}: {elapsed:.2f}s')
        for path in files:
            os.link(path, root / path.name)
    return [[task.slots for task in tasks], [len(files) for files, _ in results]]


if __name__ == '__main__':
    root = Path(sys.argv[1]).resolve()
    stage = root / 'producers'
    serial = os.environ.get('CODER_EVIDENCE_SERIAL') == '1'
    tasks = plan(Path(os.environ['CARGO_TARGET_DIR']) / 'debug', stage, serial)
    start = time.monotonic()
    receipt = collect(root, stage, tasks, 1 if serial else 5)
    with (root / 'evidencePool.json').open('x') as stream:
        json.dump(receipt, stream, separators=(',', ':'))
    print(f'Collected {sum(receipt[1])} files from {len(tasks)} producers in {time.monotonic()-start:.2f}s.')
