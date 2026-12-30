"""Check source and reviewed decisions against this run's elaborated index.

This is a roster of named declarations, not a Lean parser or semantic audit.
A source change reopens the file even if all names and levels still match.
"""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
# The current command forms put the name on the keyword line. Use the
# elaborated selection position to exclude generated projections/recursors.
COMMAND = re.compile(
    r'^\s*(?:@\[[^]]+\]\s*)*(?:(?:noncomputable|partial|private|protected|unsafe)\s+)*'
    r'(?:def|theorem|inductive|structure|abbrev)\s+([^\s:]+)')
LEVELS = {'L0 primitive', 'L1 component', 'L2 subsystem', 'L3 interaction', 'L4 product-profile'}
REVIEW = {'first', 'second', 'lifecycle', 'confirmed', 'writer', 'mixed', 'uniform', 'rewind',
          'integration'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path, header):
    with path.open(encoding='utf-8', newline='') as file:
        rows = csv.reader(file, delimiter='\t', quoting=csv.QUOTE_NONE)
        require(next(rows, None) == header.split(), f'header: {path}')
        for i, row in enumerate(rows, 2):
            require(len(row) == len(header.split()), f'width: {path}:{i}')
            yield row


def collect(index):
    sources = sorted([Path('verification/Coder.lean'), *Path('verification/Coder').rglob('*.lean')])
    files, commands = {}, {}
    for rel in sources:
        name = rel.relative_to('verification')
        data = rel.read_bytes()
        files[str(name)] = sha256(data).hexdigest()
        for i, line in enumerate(data.decode().splitlines(), 1):
            if match := COMMAND.match(line):
                commands[f'{name}:{i}'] = '.' + match[1]
    declarations = {}
    for level, _, role, key, site, origin, _ in read(
            index, 'level domain role declaration source attribution features'):
        require(level in LEVELS, f'unknown or whole-system level: {key}: {level}')
        if site in commands and ('.' + key).endswith(commands[site]):
            require(origin in ('explicit', 'module'), f'origin: {key}')
            require(key not in declarations, f'repeated declaration: {key}')
            declarations[key] = level[:2], role
            del commands[site]
    require(not commands, f'unindexed command: {next(iter(commands), "")}')
    return files, declarations


def load(directory):
    files, decisions = {}, {}
    for path, digest in read(directory / 'reviewed.tsv', 'source sha256'):
        require(path not in files, f'repeated source: {path}')
        files[path] = digest
    for key, level, role, review, reason in read(
            directory / 'decisions.tsv', 'declaration level role review boundary'):
        require(key not in decisions, f'repeated review: {key}')
        require(review in REVIEW and reason.strip() not in ('', '-'), f'unreviewed: {key}')
        decisions[key] = level, role
    return files, decisions


def check(expected, observed):
    for axis, prior, live in zip(('source', 'decision'), expected, observed, strict=True):
        changes = sorted(k for k in prior.keys() | live.keys() if prior.get(k) != live.get(k))
        if changes:
            raise ValueError(f'reopen {axis}: {len(changes)} differences; {changes[:5]}')


def reject(prefix, action):
    try:
        action()
    except ValueError as error:
        require(str(error).startswith(prefix), f'wrong rejection: {error}')
    else:
        raise ValueError(f'accepted mutation: {prefix}')


def probe(expected, observed, index):
    files, decisions = observed
    first = next(iter(files))
    invariant = next(k for k, v in decisions.items() if v[1] == 'invariant')
    level = decisions[invariant][0]
    mutations = [
        ('source', (files | {first: 'changed'}, decisions)),
        ('source', ({k: v for k, v in files.items() if k != first}, decisions)),
        ('decision', (files, decisions | {invariant: (level, 'predicate')})),
        ('decision', (files, decisions | {invariant: ('L1' if level == 'L0' else 'L0', 'invariant')})),
        ('decision', (files, decisions | {'Coder.unreviewed': ('L2', 'theorem')})),
    ]
    for axis, mutation in mutations:
        reject(f'reopen {axis}:', lambda: check(expected, mutation))

    # Exercise parsing as well as comparison without editing the real receipts.
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'reviewed.tsv').write_bytes((HERE / 'reviewed.tsv').read_bytes())
        rows = (HERE / 'decisions.tsv').read_text().splitlines(keepends=True)
        missing = root / 'decisions.tsv'
        missing.write_text(''.join(rows[:-1]))
        reject('reopen decision:', lambda: check(load(root), observed))
        missing.write_text(''.join(rows + rows[-1:]))
        reject('repeated review:', lambda: load(root))
        missing.write_text(''.join(rows[:-1] + [rows[-1].rsplit('\t', 1)[0] + '\t-\n']))
        reject('unreviewed:', lambda: load(root))
        forged = root / 'proof-index.tsv'
        header, _, body = index.read_text().partition('\n')
        forged.write_text(header + '\nL5 whole-system\t' + body.split('\t', 1)[1])
        reject('unknown or whole-system level:', lambda: collect(forged))
    check(load(HERE), collect(index))
    print(f'Rejected {len(mutations) + 4} review mutations; original rechecked.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--indexes', type=Path, default=Path('target/verification'))
    args = parser.parse_args()
    expected = load(HERE)
    observed = collect(args.indexes / 'proof-index.tsv')
    check(expected, observed)
    files, decisions = observed
    marked = sum(role == 'invariant' for _, role in decisions.values())
    print(f'Attribution: {len(decisions)} named declarations in {len(files)} files; {marked} invariants.')
    probe(expected, observed, args.indexes / 'proof-index.tsv')


if __name__ == '__main__':
    main()
