"""Exercise the worker and diagnostic boundaries before replaying their receipt."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path
from threading import Event

from controls import Control, complete, dispatch
from evidence import Producer, collect


def check_dispatch():
    # Force the first submitted worker to wait until the second has run.
    second = Event()

    def delayed(index):
        if index == 0:
            if not second.wait(timeout=10):
                raise RuntimeError('workers did not overlap')
        else:
            second.set()
        return index, True

    ordered = dispatch(2, 2, delayed)
    serial = dispatch(2, 1, lambda index: (index, True))
    if ordered != serial:
        raise RuntimeError('completion order changed the report')

    def crash(index):
        if index == 1:
            raise ChildProcessError('worker crashed')
        return index, True

    try:
        dispatch(2, 2, crash)
    except ChildProcessError:
        pass
    else:
        raise RuntimeError('worker exception went missing')

    first, last = ordered
    reports = [ordered, [first], [first, first], [last, first], [first, last, last],
               [first, (last[0], False)]]
    return [[int(complete(2, report)) for report in reports], [int(complete(0, []))]]


def check_diagnostics():
    control = Control('observation', 'example', '', '', 'fixture', '')
    path = Path('Mutation.lean')
    message = 'Tactic `decide` proved that the proposition\n  Coder.example = [0]\nis false'
    diagnostic = json.dumps({'fileName': str(path), 'pos': {'line': 4},
                             'severity': 'error', 'data': message})
    if not control.rejected(1, path, diagnostic):
        raise RuntimeError('expected refutation not recognized')
    for status, output in [(0, diagnostic), (-9, diagnostic), (1, 'timeout'),
                           (1, diagnostic.replace('example', 'different')),
                           (1, diagnostic.replace('Mutation', 'Other')),
                           (1, diagnostic.replace('is false', 'timed out')),
                           (1, diagnostic + '\n' + diagnostic)]:
        if control.rejected(status, path, output):
            raise RuntimeError('unrelated failure counted as a refutation')


def check_evidence():
    # Exercise the real collector, including failures after another process
    # has produced a valid file. None of these batches may publish a receipt.
    valid = (sys.executable, '-c', 'print("[1]")')
    first = Producer('first', valid)
    for second, error in [
        (first, ValueError),
        (Producer('stale', valid), ValueError),
        (Producer('overbooked', valid, slots=10), ValueError),
        (Producer('missing', valid, ('companion',)), ValueError),
        (Producer('empty', (sys.executable, '-c', 'pass')), ValueError),
        (Producer('failed', (sys.executable, '-c', 'exit(1)')), subprocess.CalledProcessError),
    ]:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stale = root / 'stale.json'
            stale.write_text('[0]')
            try:
                collect(root, root / 'jobs', [first, second], 2)
            except error:
                if list(root.glob('*.json')) == [stale] and stale.read_text() == '[0]':
                    continue
            raise RuntimeError(f'invalid evidence published: {second.name}')


if __name__ == '__main__':
    check_diagnostics()
    check_evidence()
    print(json.dumps(check_dispatch(), separators=(',', ':')))
