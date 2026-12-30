"""Run independent Lean refutations inside one pinned Lake environment."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


@dataclass(frozen=True)
class Control:
    kind: str
    name: str
    file: str
    change: str
    label: str
    extension: str

    @property
    def theorem(self) -> str:
        if self.kind == 'source':
            return f'checked{self.name}Source'
        return f'{self.name}Agrees'

    def prepare(self, root: Path, job: Path, equation: str) -> Path:
        source = self.kind == 'source'
        if source:
            filename = f'{self.file}.{self.extension}'
            if Path(filename).name != filename or f'include_str "{filename}"' not in equation:
                raise ValueError('wrong source file')
            original = (root / filename).read_bytes()
        else:
            original = (equation + '\n').encode()
        # Keep the original sed dialect, including native BRE escaping. Never
        # execute the plan as shell input or edit a shared copy of the evidence.
        changed = subprocess.run(['sed', self.change], input=original,
                                 stdout=subprocess.PIPE, check=True).stdout
        if changed == original:
            raise ValueError('mutation did not change the input')
        if source:
            (job / filename).write_bytes(changed)
            equation = equation.removesuffix('by check_source') + 'by decide'
        else:
            equation = changed.decode().rstrip('\n')
        if not equation.startswith(f'theorem {self.theorem} ') or not equation.endswith('by decide'):
            raise ValueError('invalid mutated equation')
        path = job / 'Mutation.lean'
        limit = 1200000 if source else 2500000
        path.write_text('import Coder\nset_option maxRecDepth 8192\n'
                        f'set_option maxHeartbeats {limit}\n{equation}\n')
        return path

    def rejected(self, status: int, path: Path, log: str) -> bool:
        # A crash, timeout, unrelated error, or successful proof cannot count
        # as a negative control. Require one diagnostic on the changed theorem.
        if status != 1:
            return False
        try:
            diagnostic = json.loads(log)
        except ValueError:
            return False
        if not isinstance(diagnostic, dict) or diagnostic.get('severity') != 'error':
            return False
        if diagnostic.get('fileName') != str(path) or diagnostic.get('pos', {}).get('line') != 4:
            return False
        prefix = 'Tactic `decide` proved that the proposition\n'
        message = diagnostic.get('data', '')
        if not message.startswith(prefix) or not message.endswith('\nis false'):
            return False
        proposition = message[len(prefix):-len('\nis false')].strip()
        if self.kind == 'source':
            return proposition.endswith(f'Coder.{self.name}.source')
        return proposition.startswith(f'Coder.{self.name} =')


def read_plan(path: Path) -> list[Control]:
    fields = path.read_bytes().decode().split('\0')
    if fields.pop() or not fields or len(fields) % 6:
        raise ValueError('invalid or empty negative control plan')
    tasks = [Control(*fields[i:i+6]) for i in range(0, len(fields), 6)]
    if len(set(tasks)) != len(tasks) or any(t.kind not in ('observation', 'source') for t in tasks):
        raise ValueError('duplicate or unknown negative control')
    return tasks


def workers() -> int:
    # Each job launches a single-threaded Lean process.
    count = int(os.environ.get('CODER_VERIFY_JOBS', '10'))
    if not 1 <= count <= 32:
        raise ValueError('CODER_VERIFY_JOBS must be between 1 and 32')
    return count


def complete(count: int, results: list[tuple[int, bool]]) -> bool:
    return (count > 0 and [index for index, _ in results] == list(range(count))
            and all(ok for _, ok in results))


def dispatch(count, jobs, check):
    # map returns submission order even if completions race. Worker exceptions
    # propagate to the parent. Never report success before every job joins.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(check, range(count)))


def checked_equations(root: Path, tasks: list[Control], joint: Path) -> dict[str, str]:
    # The reviewed edges set the floor independently of the jobs we received.
    # Several edges can share one receipt; never infer a target from a label.
    lines = joint.read_text(encoding='utf8').splitlines()
    header = 'resource edge lean test receipt hypotheses_and_claim gap'.split()
    if len(lines) < 2 or lines[0].split('\t') != header:
        raise ValueError('invalid joint inventory')
    required = set()
    for line in lines[1:]:
        row = line.split('\t')
        if len(row) != len(header) or not row[4].isascii() or not row[4].isalpha():
            raise ValueError('invalid joint receipt')
        required.add(row[4])

    equations = {}
    for line in (root / 'Replay.lean').read_text().splitlines():
        if line.startswith('theorem '):
            theorem = line.split(' ', 2)[1]
            if theorem in equations:
                raise ValueError(f'duplicate replay theorem: {theorem}')
            equations[theorem] = line

    observed = (root / 'observations').read_text().splitlines()
    # complete() below requires an actual semantic rejection for every job.
    targets = {t.name for t in tasks if t.kind == 'observation'}
    for name in sorted(required):
        if observed.count(name) != 1:
            raise ValueError(f'expected one joint observation: {name}')
        # Match the literal used by check.sh, including its command substitution.
        value = (root / f'{name}.json').read_bytes().rstrip(b'\n').decode('ascii')
        theorem = f'{name}Agrees'
        expected = f'theorem {theorem} : Coder.{name} = {value} := by decide'
        if not value or not set(value) <= set('0123456789,[]') or equations.get(theorem) != expected:
            raise ValueError(f'missing or changed joint comparison: {name}')
        if name not in targets:
            raise ValueError(f'missing joint control: {name}')
    return equations


def run(root: Path, jobs: int) -> None:
    tasks = read_plan(root / 'controls.plan')
    equations = checked_equations(root, tasks, Path(__file__).resolve().parent / 'coverage' / 'joint.tsv')
    output = Path(tempfile.mkdtemp(dir=root, prefix='controls.'))
    start = time.monotonic()
    print(f'Checking {len(tasks)} mutations with {jobs} workers in {output.name}', flush=True)

    def check(index: int) -> tuple[int, bool]:
        task = tasks[index]
        job = output / f'{index:04d}-{task.name}'
        job.mkdir()
        path = task.prepare(root, job, equations[task.theorem])
        log = job / 'lean.json'
        with log.open('xb') as stream:
            status = subprocess.run(['lean', '-j1', '-s65536', '--json', str(path)],
                                    stdout=stream, stderr=subprocess.STDOUT).returncode
        return index, task.rejected(status, path, log.read_text())

    results = dispatch(len(tasks), jobs, check)
    if not complete(len(tasks), results):
        for index, ok in results:
            if not ok:
                print(f'Expected Lean to reject [{index}] {tasks[index].label}', file=sys.stderr)
        raise SystemExit('Negative controls failed; inspect the per-job logs')
    for task in tasks:
        print(f'Lean rejected {task.label} as expected.')
    print(f'Checked {len(tasks)} mutations with {jobs} workers in {time.monotonic()-start:.2f}s.')


if __name__ == '__main__':
    run(Path(sys.argv[1]).resolve(), workers())
