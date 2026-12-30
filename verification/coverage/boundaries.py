"""Cross-check reviewed resource and trust boundaries against current evidence IDs."""
import argparse
import csv
import hashlib
import re
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def records(path, name):
    with path.open(encoding='utf8', newline='') as source:
        rows = csv.DictReader(source, delimiter='\t', quoting=csv.QUOTE_NONE)
        require(rows.fieldnames and len(set(rows.fieldnames)) == len(rows.fieldnames),
                f'{path.name}: repeated field')
        result = {}
        for row in rows:
            require(None not in row and all(v and v.strip() == v for v in row.values()),
                    f'{path.name}:{rows.line_num}: malformed row')
            key = row[name]
            require(key not in result, f'{path.name}: duplicate {key}')
            result[key] = row
        require(result, f'{path.name}: empty')
        return result


def fingerprint(lines):
    return hashlib.sha256(('\n'.join(sorted(lines)) + '\n').encode()).hexdigest()


class Evidence:
    def __init__(self, indexes, profile_table):
        self.profiles = records(profile_table, 'id')
        self.trust = defaultdict(set)
        for key, row in self.profiles.items():
            for item in row['assumptions'].split(','):
                self.trust[item].add(key)
        self.claims = set(re.findall(r'^- \[.\] \*\*(\d\d\.\d+)\*\*',
                                     Path('doc-for-agent/backlog/lean-system-plan.md').read_text(), flags=re.M))
        self.proofs = {}
        with (indexes / 'proof-index.tsv').open(encoding='utf8') as stream:
            for row in csv.DictReader(stream, delimiter='\t', quoting=csv.QUOTE_NONE):
                if row['role'] == 'theorem':
                    self.proofs[row['declaration']] = row['source']
        self.owners = defaultdict(list)
        with (indexes / 'contract-index.tsv').open(encoding='utf8') as stream:
            for row in csv.DictReader(stream, delimiter='\t', quoting=csv.QUOTE_NONE):
                self.owners[row['symbol']].append(row)
        self.receipts = {'mixedRuntime': 'tests::mixed_runtime',
                         'privateHandles': 'tests::handles::private_handles',
                         'scopeAttachOrder': 'browser::interaction::desktop_attach_order'}
        self.registry = Path('verification/rust-tests.txt').read_bytes().splitlines()
        self.positions = {}
        for index, raw in enumerate(self.registry):
            line = raw.decode('utf8')
            if not line.strip() or line.startswith('#'):
                continue
            _, test, *names = line.split()
            require(test not in self.positions, f'ambiguous test anchor: {test}')
            self.positions[test] = index
            for name in names:
                require(name not in self.receipts, f'duplicate receipt: {name}')
                self.receipts[name] = test
        require(self.claims and self.proofs and self.owners and self.receipts, 'missing evidence index')

    def rust(self, symbol, guard=None):
        rows = self.owners.get(symbol, [])
        if guard is not None:
            rows = [r for r in rows if r['guard'] == guard]
        require(rows, f'unregistered owner: {symbol}')
        require(len({r['guard'] for r in rows}) == 1, f'ambiguous owner: {symbol}')
        return rows

    def links(self):
        result = set()
        for symbol, group in self.owners.items():
            for r in group:
                if r['evidence'] == 'missing':
                    continue
                theorem = r['theorem']
                require(theorem in self.proofs, f'unknown theorem: {theorem}')
                require(self.receipts.get(r['receipt']) == r['test'], f'bad receipt for {symbol}')
                link = symbol, r['guard'], theorem, r['receipt']
                require(link not in result, f'duplicate link: {symbol}')
                result.add(link)
        return result


GLOBAL = set('lean rust capture identity locks durability clocks process network reports judgment services'.split())


def tokens(field, sep=','):
    values = [] if field == '-' else field.split(sep)
    require(len(set(values)) == len(values) and '' not in values, f'duplicate or empty key: {field}')
    return set(values)


def excerpt(e, ref):
    if ref.startswith('test:'):
        endpoints = ref[5:].split('..')
        require(len(endpoints) <= 2 and all(test in e.positions for test in endpoints),
                f'unknown test anchor: {ref}')
        start, end = e.positions[endpoints[0]], e.positions[endpoints[-1]]
        require(start < end or len(endpoints) == 1, f'invalid test range: {ref}')
        return e.registry[start:end+1]
    hit = re.fullmatch(r'([^:]+):(\d+)-(\d+)', ref)
    require(hit, f'bad trust anchor: {ref}')
    path = Path(hit[1])
    require(path.is_file() and path.resolve().is_relative_to(ROOT), f'bad source: {ref}')
    require(path.resolve() != (ROOT/'verification/rust-tests.txt').resolve(),
            f'use named test anchor: {ref}')
    lines = path.read_bytes().splitlines()
    start, end = int(hit[2]), int(hit[3])
    require(1 <= start <= end <= len(lines), f'missing source lines: {ref}')
    return lines[start-1:end]


def check_trust(e, rows):
    require(set(rows) == GLOBAL | set(e.trust), 'trust boundary inventory')
    fg = set(re.findall(r'^\| (A\d+) \|', Path('verification/system.md').read_text(), re.M))
    covered = set()
    anchors = set()
    for key, r in rows.items():
        linked = tokens(r['foreground'])
        require(linked <= fg, f'unknown foreground assumption: {key}')
        covered.update(linked)
        claims = tokens(r['claims'])
        require(claims and claims <= e.claims, f'unlinked claim: {key}')
        if key in GLOBAL:
            require(r['scope'] == 'global' and r['profiles'] == '*', f'global scope: {key}')
        else:
            require(r['scope'] == 'profile' and tokens(r['profiles']) == e.trust[key],
                    f'profile reverse links: {key}')
        require(tokens(r['receipts']) <= e.receipts.keys(), f'unknown trust receipt: {key}')
        fields = {r[col] for col in ('applies','assumed','observed','enforced','gap')}
        require(len(fields) == 5 and '-' not in fields, f'incomplete trust rationale: {key}')
        refs = tokens(r['anchors'], ';')
        require(refs, f'unanchored trust claim: {key}')
        for ref in refs:
            digest = hashlib.sha256(b'\n'.join(excerpt(e, ref))).hexdigest()
            anchors.add(f'{key}:{ref}:{digest}')
    require(covered == fg and covered, 'foreground assumption lost')
    return anchors


ROLES = ('creates', 'reads', 'mutates', 'invalidates', 'recovers')


def source_owner(e, name):
    if name in e.owners:
        receipts = e.rust(name)
        return receipts[0]['body-sha256']
    parts = name.split('::')
    require(len(parts) >= 2, f'unknown resource owner: {name}')
    path = Path(parts[0])
    require(path.is_file() and path.resolve().is_relative_to(ROOT), f'bad owner path: {name}')
    # Operational scripts and benchmark examples are outside the workspace
    # syn scan. Check their named source anchors; do not infer reachability.
    source = path.read_text(encoding='utf8')
    label = re.escape(parts[-1])
    if path.name == 'Makefile':
        pattern = rf'^{label}\s*:'
    elif path.suffix in {'.py','.rb'}:
        pattern = rf'^\s*(?:async )?def {label}\b'
    elif path.suffix == '.rs' and parts[0].startswith('benchmarks/'):
        pattern = rf'^\s*(?:pub(?:\(super\))? )?fn {label}\b'
    else:
        raise ValueError(f'unknown resource owner: {name}')
    require(re.search(pattern, source, re.M), f'unknown source owner: {name}')
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_graph(e, rows):
    edges = {}
    covered = set()
    sources = {}
    for key, row in rows.items():
        profiles = tokens(row['profiles'], ';')
        require(profiles and profiles <= e.profiles.keys(), f'unknown profile: {key}')
        covered.update(profiles)
        edges[key] = tokens(row['depends'], ';')
        require(edges[key] <= rows.keys(), f'dangling dependency: {key}')
        for role in ROLES:
            owners = tokens(row[role], ';')
            require(owners or role in ('invalidates', 'recovers'), f'missing {role}: {key}')
            for owner in owners:
                if owner not in sources:
                    sources[owner] = source_owner(e, owner)
        require(all(row[col] != '-' for col in ('assumes', 'guarantees', 'gap')), f'empty boundary: {key}')
        for th in tokens(row['lean'], ';'):
            require('Coder.' + th in e.proofs, f'unknown resource theorem: {th}')
        tests, receipts = tokens(row['tests'], ';'), tokens(row['receipts'], ';')
        ordered = [] if not receipts else [e.receipts.get(x) for x in row['receipts'].split(';')]
        require(ordered == ([] if not tests else row['tests'].split(';')), f'receipt ownership: {key}')
        require(row['lean'] == '-' or tests, f'no joint witness: {key}')
    require(covered == e.profiles.keys(), 'unmapped profiles')
    # Transitive closure identifies exactly which resources need simultaneous
    # reasoning. Cyclic edges are allowed, never silently topologically sorted.
    for mid in edges:
        for reach in edges.values():
            if mid in reach:
                reach.update(edges[mid])
    cycles = {','.join(sorted(b for b in edges[a] if a in edges[b])) for a in edges if a in edges[a]}
    return cycles, {f'{owner}\t{digest}' for owner, digest in sources.items()}


def check_joint(graph, joint):
    # Never infer a test/theorem pairing from two independent lists.
    for edge, row in joint.items():
        resource = graph.get(row['resource'])
        require(resource is not None, f'unknown joint resource: {edge}')
        proofs = tokens(row['lean'], ';')
        require(proofs and proofs <= tokens(resource['lean'], ';'), f'unrelated theorem: {edge}')
        pairs = zip(resource['tests'].split(';'), resource['receipts'].split(';'), strict=True)
        require((row['test'], row['receipt']) in pairs and row['receipt'] != '-',
                f'unrelated receipt: {edge}')
        require('-' not in (row['hypotheses_and_claim'], row['gap']), f'unscoped joint edge: {edge}')


# Do not treat a plan, policy, or unobserved producer as a joint witness.
# Every resource lacking a paired edge must be named explicitly. The separate
# external checker validates producer/receipt and strength against its pins.
OPEN = {}  # Every listed resource needs at least one paired witness.

# No recovery function is asserted for these resources. Require a reason;
# in particular an unresolved external action is not an ephemeral permission.
NO_RECOVERY = {
    'permit': 'expires: issue a fresh logical ticket, never replay one',
    'visit': 'expires: activation belongs to the current interpreter run',
    'delivery': 'expires: finalization token belongs to one window',
    'attempt': 'unknown: remote outcome may outlive local cancellation',
    'reminder': 'expires: recheck eligibility rather than reuse a previous poll',
    'launch': 'reselect: parse the new invocation under current settings',
    'program': 'reselect: validate the selected declaration and route again',
    'authority': 'reselect: check the current host, workspace and consent',
    'offline': 'reselect: start another planner run, not a recovered activation',
    'fixture': 'reselect: rerun in a fresh root; task recovery is separate',
    'trial': 'unknown: no general interrupted-worker recovery contract',
    'harbor': 'expires: never reuse the same adapter after setup failure',
    'candidate': 'reselect: reevaluate the current draft before release',
    'installed': 'unknown: no general rollback after a partial installation',
    'evidence': 'expires: capture into a fresh root, never complete an old receipt',
}


def witness_partition(graph, joint, external):
    core = {r['resource'] for r in joint.values()}
    other = {r['resource'] for r in external.values() if r['strength'] == 'joint'}
    require(core | other <= graph.keys(), 'unknown witness resource')
    require(graph.keys() - (core | other) == OPEN.keys(), 'unreviewed witness partition')
    require({k for k, r in graph.items() if r['recovers'] == '-'} == NO_RECOVERY.keys(),
            'missing recovery classification')
    return ([f'core\t{key}' for key in core] + [f'external\t{key}' for key in other] +
            [f'open\t{key}\t{gap}' for key, gap in OPEN.items()] +
            [f'no recovery\t{key}\t{why}' for key, why in NO_RECOVERY.items()])


def partition_probes(graph, joint, external):
    from copy import deepcopy
    for key in ('input', 'view', 'publication', 'offline', 'candidate', 'trial', 'installed', 'harbor', 'attempt'):
        g, j, x = deepcopy((graph, joint, external))
        reason = 'unreviewed witness partition'
        if key == 'attempt':
            g[key]['recovers'] = g[key]['creates']
            reason = 'missing recovery classification'
        else:
            for edges in (j, x):
                for edge in list(edges):
                    row = edges[edge]
                    if row['resource'] == key and (edges is j or row['strength'] == 'joint'):
                        del edges[edge]
            if key in ('installed', 'trial'):
                require(any(row['resource'] == key for row in x.values()), 'lost policy or plan control')
        try:
            witness_partition(g, j, x)
        except ValueError as exc:
            require(reason == str(exc), f'{key}: wrong rejection: {exc}')
        else:
            raise ValueError(f'accepted witness partition mutation: {key}')
    witness_partition(graph, joint, external)
    print(f'Witness inventory: {len(graph)-len(OPEN)}/{len(graph)} resources paired; '
          f'open: {", ".join(sorted(OPEN)) or "none"}. Rejected 9 partition mutations.')


def summary(e, trust, graph, joint):
    anchors = check_trust(e, trust)
    cycles, sources = check_graph(e, graph)
    check_joint(graph, joint)
    linked = {r for row in trust.values() for r in tokens(row['receipts'])}
    linked.update(r for row in graph.values() for r in tokens(row['receipts'], ';'))
    groups = {
        'assumptions': ['\t'.join(r.values()) for r in trust.values()],
        'anchors': anchors,
        'resources': ['\t'.join(r.values()) for r in graph.values()],
        'joint': ['\t'.join(r.values()) for r in joint.values()],
        'owners': sources,
        'cycles': cycles,
        'witnesses': witness_partition(graph, joint, records(HERE/'external.tsv', 'edge')),
        'producers': [f'{name}\t{e.receipts[name]}' for name in linked],
        'contracts': ['\t'.join(link) for link in e.links() if link[-1] in linked],
    }
    return ''.join(f'boundaries-v1\t{k}\t{len(v)}\t{fingerprint(v)}\n' for k,v in groups.items())


def probe(e, trust, graph, joint, expected):
    from copy import deepcopy
    mutations = [
        ('trust boundary inventory', 'lean', None, None),
        ('global scope', 'judgment', 'profiles', 'native.goal'),
        ('unlinked claim', 'network', 'claims', '88.1'),
        ('unknown foreground', 'reports', 'foreground', 'A88'),
        ('unknown trust receipt', 'capture', 'receipts', 'absent'),
        ('use named test anchor', 'locks', 'anchors', 'verification/rust-tests.txt:1-2'),
        ('unknown test anchor', 'locks', 'anchors', 'test:goal::nonexistent'),
        ('invalid test range', 'agy', 'anchors',
         'test:antigravity::permission_phase..antigravity::permission_receipt'),
        ('reviewed pins', 'agy', 'anchors', 'test:antigravity::permission_phase'),
        ('missing source lines', 'rust', 'anchors', 'verification/check.sh:1-99999'),
        ('reviewed pins', 'reports', 'receipts', 'goalRecovery'),
        ('reviewed pins', 'lean', 'enforced', 'Kernel trust silently assumed.'),
    ]
    for state in ('rejected', 'unreviewed'):
        profile = next(k for k,v in e.profiles.items() if v['status'] == state)
        key = e.profiles[profile]['assumptions'].split(',')[0]
        mutations.append(('profile reverse links', key, 'profiles',
                          ','.join(sorted(e.trust[key] - {profile})) or '-'))
    mutations.append(('profile reverse links', 'terminal', 'profiles',
                      ','.join(sorted(e.trust['terminal'] - {'external.allow-once'}))))
    graph_mutations = [
        ('unmapped profiles', 'viewer', 'profiles', graph['viewer']['profiles'].replace(';scope.alias-busy', '')),
        ('unknown profile', 'voice', 'profiles', graph['voice']['profiles'] + ';voice.nonexistent'),
        ('dangling dependency', 'units', 'depends', 'unregistered'),
        ('unknown resource theorem', 'permit', 'lean', 'System.Turns.Delivered'),
        ('receipt ownership', 'objective', 'receipts', 'goalHandoff;goalResumeModel'),
        ('receipt ownership', 'visit', 'receipts', 'goalRecovery'),
        ('unknown profile', 'reply', 'profiles', 'sigil.absent'),
        ('reviewed pins', 'queue', 'depends', '-'),
        ('reviewed pins', 'view', 'creates', 'src/goal.rs::Goal::new'),
        ('unknown joint resource', 'evidence', None, None),
    ]
    # Test individual feedback paths, including redundant paths that do
    # not change the strongly connected components when removed alone.
    for consumer, additions in {
        'input': 'queue;stream;admission;lease;credential',
        'attempt': 'stream',
        'reply': 'stream',
        'batch': 'snapshot',
        'view': 'stream;snapshot',
        'queue': 'stream',
        'draft': 'voice;snapshot;admission;lease;credential',
        'lease': 'owners;route',
        'authority': 'objective',
        'snapshot': 'input',
        'context': 'snapshot;reminder',
        'stream': 'objective;route',
    }.items():
        deps = graph[consumer]['depends'].split(';')
        for producer in additions.split(';'):
            require(producer in deps, f'missing producer: {producer} → {consumer}')
            without = ';'.join(d for d in deps if d != producer)
            graph_mutations.append(('reviewed pins', consumer, 'depends', without))
    edge = 'editor identity → tool dispatch'
    joint_mutations = [
        ('unknown joint resource', edge, 'resource', 'absent'),
        ('unrelated theorem', edge, 'lean', 'System.Lease.serial'),
        ('unrelated receipt', edge, 'receipt', 'leaseHandoff'),
        ('unscoped joint edge', edge, 'gap', '-'),
        ('reviewed pins', edge, None, None),
    ]
    for target, cases in [(trust, mutations), (graph, graph_mutations), (joint, joint_mutations)]:
        for reason, key, col, value in cases:
            a, g, j, table = deepcopy((trust, graph, joint, target))
            if col is None:
                del table[key]
            else:
                require(table[key][col] != value, f'no-op mutation: {key}')
                table[key][col] = value
            try:
                require(summary(e,a,g,j) == expected, 'reviewed pins')
            except ValueError as exc:
                require(reason in str(exc), f'{key}: wrong rejection: {exc}')
            else:
                raise ValueError(f'accepted boundary mutation: {key}')
    require(summary(e,trust,graph,joint) == expected, 'restored boundary check')
    print(f'Rejected {len(mutations)+len(graph_mutations)+len(joint_mutations)} boundary mutations; original rechecked.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--indexes', type=Path, default=Path('target/verification'))
    parser.add_argument('--summary', action='store_true', help='print candidate pins for review')
    args = parser.parse_args()
    e = Evidence(args.indexes, HERE/'profiles.tsv')
    trust = records(HERE/'assumptions.tsv', 'key')
    graph = records(HERE/'resources.tsv', 'resource')
    joint = records(HERE/'joint.tsv', 'edge')
    actual = summary(e,trust,graph,joint)
    if args.summary:
        print(actual,end='')
        return
    require(actual == (HERE/'boundaries.tsv').read_text(), 'boundary drift: review changed groups')
    print(f'Checked {len(trust)} trust boundaries and {len(graph)} resources across {len(e.profiles)} profiles.')
    partition_probes(graph, joint, records(HERE/'external.tsv', 'edge'))
    probe(e, trust, graph, joint, actual)


if __name__ == '__main__':
    main()
