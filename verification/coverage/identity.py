#!/usr/bin/env python3
"""Check 02.1 owner rules and reviewed Rust excerpts. Run at the checkout root. No writes."""
import argparse
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re
import sys


TABLE = Path(__file__).with_suffix('.tsv')
HEADER = ('axis owner scope generation reuse fork invalidation preservation rust lean '
          'mismatch contrary_schedule qualified sha256').split()
AXES = ('workspace session revision goal_version grant_epoch turn sigil_visit logical_request '
        'physical_attempt tool_slot billing_receipt').split()
# Independently pin the reviewed manifest: replacing a row and its digest is not approval.
REVIEW = 'd44f8a84b47b034ec693222378bb6b26940aba31ec60a7d144c78e8d2da7f0da'
PATH = re.compile(r'(?:src|crates/sigil-runtime/src)/(?:[a-z_][a-z_0-9]*/)*[a-z_][a-z_0-9]*\.rs')
NUMBER = r'[1-9][0-9]{0,8}'
SPAN = re.compile(rf'({NUMBER})(?:-({NUMBER}))?')
NAME = re.compile(rf'([A-Za-z_][A-Za-z_0-9]*)@({NUMBER})')


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def rows(data):
    need(data.endswith(b'\n') and b'\r' not in data and b'\0' not in data, 'table framing')
    header, *body = data[:-1].decode('utf-8').split('\n')
    need(header.split('\t') == HEADER, 'table header')
    result = {}
    for i, line in enumerate(body, 2):
        fields = line.split('\t')
        need(len(fields) == len(HEADER), f'row width: {i}')
        axis = fields[0]
        need(axis in AXES, f'unknown axis: row {i}')
        need(axis not in result, 'duplicate axis: ' + axis)
        need(all(f.strip() == f and f not in ('', '-') for f in fields), 'empty field: ' + axis)
        need(re.fullmatch('[0-9a-f]{64}', fields[-1]), 'digest syntax: ' + axis)
        result[axis] = fields
    for axis in AXES:
        need(axis in result, 'missing axis: ' + axis)
    need(list(result) == AXES, 'axis order')
    return result


def declarations():
    # Membership only: the attribution checker owns the elaborated-index comparison.
    header, *body = Path('verification/coverage/decisions.tsv').read_bytes().decode().splitlines()
    need(header.split('\t') == 'declaration level role review boundary'.split(), 'Lean register header')
    names = set()
    for row in body:
        parts = row.split('\t')
        need(len(parts) == 5 and parts[0] not in names, 'invalid Lean register')
        names.add(parts[0])
    return names


@lru_cache(maxsize=None)
def source(name):
    path = Path(name)
    need(not any(p.is_symlink() for p in (path, *path.parents)) and path.is_file(),
         'missing or linked Rust source: ' + name)
    return path.read_bytes().splitlines(keepends=True)


def excerpts(axis, name, spans, symbols, lines):
    # Each group binds both the containing declaration lines and the cited body bytes.
    seen = set()
    for symbol in symbols.split(','):
        chain = symbol.split('::')
        need(len(chain) in (1, 2) and symbol not in seen, 'bad symbol: ' + axis)
        seen.add(symbol)
        previous = 0
        for i, item in enumerate(chain):
            match = NAME.fullmatch(item)
            need(match, 'bad symbol: ' + axis)
            ident, n = match[1], int(match[2])
            need(previous < n <= len(lines), 'symbol bounds: ' + axis)
            previous = n
            if i == 0 and len(chain) == 2:
                pattern = rf'^impl(?:<[^>]+>)?\s+(?:Drop for )?{ident}\b'
            else:
                indent = '    ' if i else ''
                pattern = rf'^{indent}(?:pub(?:\([^)]+\))? )?(?:async )?(?:fn|struct) {ident}\b'
            need(re.match(pattern, lines[n-1].decode()), 'wrong Rust declaration: ' + axis)
            yield f'{name}::{symbol}:{n}', lines[n-1]
    used = set()
    for span in spans.split(','):
        match = SPAN.fullmatch(span)
        need(match, 'bad range: ' + axis)
        start, end = int(match[1]), int(match[2] or match[1])
        need(start <= end <= len(lines), 'range bounds: ' + axis)
        interval = range(start-1, end)
        need(used.isdisjoint(interval), 'overlapping range: ' + axis)
        used.update(interval)
        yield f'{name}:{span}', b''.join(lines[start-1:end])


def aggregate(fields, read, lean):
    axis = fields[0]
    refs = fields[9].split(';')
    need(len(set(refs)) == len(refs) and all(r.startswith('Coder.') and r in lean for r in refs),
         'unregistered Lean reference: ' + axis)
    sites, groups = fields[8].split(';'), fields[12].split(';')
    need(len(sites) == len(groups), 'symbol groups: ' + axis)
    digest = sha256(b'identity-v1\0')

    def feed(blob):
        digest.update(len(blob).to_bytes(8, 'big'))
        digest.update(blob)

    feed('\t'.join(fields[:-1]).encode())
    seen = set()
    for site, symbols in zip(sites, groups, strict=True):
        name, sep, spans = site.partition(':')
        need(sep and PATH.fullmatch(name) and name not in seen, 'bad source: ' + axis)
        seen.add(name)
        for label, blob in excerpts(axis, name, spans, symbols, read(name)):
            feed(label.encode())
            feed(blob)
    return digest.hexdigest()


def validate(data, read, lean):
    for axis, fields in rows(data).items():
        need(aggregate(fields, read, lean) == fields[-1], 'review drift: ' + axis)
    need(sha256(data).hexdigest() == REVIEW, 'unreviewed manifest')


def probe(data, lean):
    def reject(reason, candidate=data, read=source, names=lean):
        try:
            validate(candidate, read, names)
        except ValueError as exc:
            need(str(exc) == reason, f'wanted {reason}, got {exc}')
        else:
            raise ValueError('accepted mutation: ' + reason)

    head, first, second, *rest = data.splitlines(keepends=True)
    reject('table header', b'wrong\n' + data[len(head):])
    reject('table framing', data[:-1])
    reject('row width: 2', data.replace(first, first.rsplit(b'\t', 1)[0] + b'\n'))
    reject('missing axis: billing_receipt', data[:-len(rest[-1])])
    reject('duplicate axis: workspace', data + first)
    reject('unknown axis: row 2', data.replace(b'workspace\t', b'renamed\t', 1))
    reject('axis order', head + second + first + b''.join(rest))
    fields = rows(data)['workspace']

    def edit(index, value, repin=False):
        row = fields.copy()
        row[index] = value
        if repin:
            row[-1] = aggregate(row, source, lean)
        return data.replace(first, ('\t'.join(row) + '\n').encode())

    reject('empty field: workspace', edit(1, ''))
    reject('digest syntax: workspace', edit(-1, '0' * 63))
    reject('review drift: workspace', edit(1, 'changed'))
    reject('unreviewed manifest', edit(1, 'changed', True))
    reject('bad source: workspace', edit(8, '../' + fields[8]))
    reject('symbol groups: workspace', edit(12, fields[12].split(';')[0]))
    reject('wrong Rust declaration: workspace', edit(12, fields[12].replace('run@', 'other@', 1)))
    reject('unregistered Lean reference: workspace', names=lean - {fields[9].split(';')[0]})
    for reason, span in [('bad range', '0'), ('bad range', '01'), ('bad range', '2-'),
                         ('bad range', '3,,4'), ('bad range', '2x'), ('range bounds', '4-3'),
                         ('range bounds', '1-999999999'), ('overlapping range', '1-3,3-4'),
                         ('review drift', '58')]:
        reject(reason + ': workspace', edit(8, 'src/console.rs:' + span + ';' + fields[8].split(';', 1)[1]))
    # Challenge a distinct body line per axis; preserve names, declarations and all other files.
    cuts = [('src/console.rs', 58), ('src/session.rs', 761), ('src/session/shared.rs', 31),
            ('src/goal.rs', 192), ('src/console/bash.rs', 155), ('src/agent.rs', 887),
            ('crates/sigil-runtime/src/lib.rs', 586), ('src/agent.rs', 1017),
            ('src/transport.rs', 960), ('src/agent.rs', 1342), ('src/session/billing.rs', 73)]
    for axis, (name, n) in zip(AXES, cuts, strict=True):
        changed = source(name).copy()
        need(n <= len(changed), 'invalid probe cut: ' + axis)
        changed[n-1] = b' ' + changed[n-1]
        reject('review drift: ' + axis, read=lambda path: changed if path == name else source(path))
    validate(data, source, lean)
    print('identity-v1: in-memory controls rejected; baseline rechecked')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table', type=Path, default=TABLE)
    parser.add_argument('--probe', action='store_true')
    args = parser.parse_args()
    data, lean = args.table.read_bytes(), declarations()
    validate(data, source, lean)
    print(f'identity-v1: {len(AXES)} reviewed axes; source excerpts and registered names only')
    if args.probe:
        probe(data, lean)


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit('identity: ' + str(exc))
