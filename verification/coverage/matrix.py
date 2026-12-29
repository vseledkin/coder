#!/usr/bin/env python3
"""Build Coder's 01.1 inventory from a checkout and its existing Lean indexes."""
import argparse
import hashlib
import re
import subprocess
import sys
import tomllib
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERSION = 'coverage-v1'
HEADER = ('schema kind scope subject guard target domain state-owner entry effect theorem '
          'level evidence test receipt gap sha256').split()
INDEX = 'domain symbol guard body-sha256 evidence entry effect theorem test receipt gap'.split()
PROOFS = 'level domain role declaration source attribution features'.split()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def table(path, width, header=None):
    lines = path.read_text(encoding='utf8').splitlines()
    if header:
        require(lines and lines.pop(0).split('\t') == header, f'{path.name}: bad header')
    for number, line in enumerate(lines, 1):
        if line.startswith('#'):
            continue
        fields = line.split('\t')
        require(len(fields) == width and all(x.strip() for x in fields),
                f'{path.name}: malformed record {number}')
        yield fields


def digest(data):
    return hashlib.sha256(data).hexdigest()


@dataclass(frozen=True, order=True)
class Row:
    kind: str
    scope: str
    subject: str
    guard: str = '-'
    target: str = '-'
    domain: str = 'unknown'
    owner: str = 'unknown'
    entry: str = 'unknown'
    effect: str = 'unknown'
    theorem: str = '-'
    level: str = '-'
    evidence: str = 'unmodeled'
    test: str = '-'
    receipt: str = '-'
    gap: str = 'state and effects not reviewed; no linked contract'
    sha: str = '-'

    def line(self):
        values = [VERSION, *vars(self).values()]
        require(len(values) == len(HEADER) and all(v and not re.search(r'[\t\r\n]', v) for v in values),
                'invalid output field')
        return '\t'.join(values) + '\n'


def files():
    raw = subprocess.check_output(['git', 'ls-files', '--stage', '-z']).decode()
    result = {}
    for record in raw.split('\0')[:-1]:
        meta, path = record.split('\t', 1)
        mode, _, stage = meta.split()
        require(stage == '0' and mode in ('100644', '100755') and not Path(path).is_symlink(),
                f'unsupported git entry: {path}')
        result[path] = mode
    # New nonignored sources must not disappear between a local gate and CI.
    others = subprocess.check_output(['git', 'ls-files', '--others', '--exclude-standard', '-z'])
    for path in others.decode().split('\0')[:-1]:
        p = Path(path)
        require(p.is_file() and not p.is_symlink(), f'unsupported untracked entry: {path}')
        result[path] = '100755' if p.stat().st_mode & 0o111 else '100644'
    return result


def workspace(tracked, rows):
    """Manifest subset used here. Refuse layouts we do not implement."""
    members = tomllib.loads(Path('Cargo.toml').read_text())['workspace']['members']
    roots, sources = {}, set()
    for member in ['.', *members]:
        base = Path(member)
        manifest = base / 'Cargo.toml'
        require(str(manifest) in tracked, f'unknown or nonliteral workspace member: {member}')
        data = tomllib.loads(manifest.read_text())
        package = data['package']
        name = package['name']
        require(not any(k in data for k in ('bin', 'lib', 'bench')) and not any(
            k.startswith('auto') or k == 'build' for k in package) and not (base/'build.rs').exists()
            and not (base/'src/bin').exists(), f'review Cargo target layout: {name}')
        rows.append(Row('package', 'workspace', name, entry=str(manifest), sha=digest(manifest.read_bytes())))
        src = base / 'src'
        sources.update(str(p) for p in src.rglob('*.rs'))
        targets = []
        for kind, filename in [('bin', 'main.rs'), ('lib', 'lib.rs')]:
            path = str(src / filename)
            if path in tracked:
                target = kind + ':' + (name if kind == 'bin' else name.replace('-', '_'))
                roots[path] = target
                targets.append(target)
                rows.append(Row(kind, 'workspace', path, target=target,
                                entry=path + ('::main' if kind == 'bin' else '')))
        require(targets, f'no targets: {name}')
        for feature, enables in data.get('features', {}).items():
            rows.append(Row('feature', 'workspace', f'{name}:{feature}', target=','.join(targets),
                            entry=str(manifest), effect='enables: ' + (','.join(enables) or '[]'),
                            gap='manifest only; no resolved feature profiles'))
        for condition, sections in data.get('target', {}).items():
            for dep in sections.get('dependencies', {}):
                rows.append(Row('dependency', 'workspace', f'{name}:{dep}', guard=condition,
                                entry=str(manifest), gap='platform dependency; implementation external'))
        for kind, dirname in [('example', 'examples'), ('test', 'tests'), ('bench', 'benches')]:
            directory = base / dirname
            extras = {p.stem: p for p in directory.glob('*.rs')}
            extras.update({p.parent.name: p for p in directory.glob('*/main.rs')})
            for item in data.get(kind, []):
                extras[item['name']] = base / item['path']
            for key, p in extras.items():
                require(str(p) in tracked, f'unknown {kind} source: {p}')
                rows.append(Row(kind, 'excluded', str(p), target=f'{name}:{key}', entry=str(p),
                                evidence='excluded', gap=f'Cargo {kind}, not a production target'))
    manifests = {str(Path(member) / 'Cargo.toml') for member in ['.', *members]}
    for path in tracked:
        if path.endswith('/Cargo.toml') and path not in manifests:
            require(path.startswith('benchmarks/tasks/'), f'unclassified Cargo manifest: {path}')
    require(sources <= tracked.keys(), 'ignored workspace Rust source')
    return roots, sources


# Use the same visibility grammar for top-level inline and file modules.
VISIBILITY = r'(?:pub(?:\((?:\w+|in [\w:]+)\))? )?'
MOD = re.compile(r'(?m)^((?:#\[[^\n]+\]\n)*)' + VISIBILITY + r'mod (\w+);')
INLINE = re.compile(r'(?m)^' + VISIBILITY + r'mod (\w+) \{')
CFG = re.compile(r'#\s*!?\s*\[\s*cfg(?:_attr)?\s*\([^\]\n]*\)\s*\]|\bcfg!\s*\([^;\n]*?\)(?=[^\w]|$)')


def modules(roots, sources):
    """Follow this workspace's out-of-line modules, including inherited test edges."""
    paths = defaultdict(set)
    pending = [(p, target, False) for p, target in roots.items()]
    while pending:
        path, target, test = pending.pop()
        if (target, test) in paths[path]:
            continue
        paths[path].add((target, test))
        parent = Path(path)
        base = parent.parent if path in roots or parent.name == 'mod.rs' else parent.with_suffix('')
        for attrs, name in MOD.findall(parent.read_text()):
            override = re.search(r'#\[path = "([^"]+)"\]', attrs)
            if override:
                child = str((parent.parent / override[1]).resolve().relative_to(Path.cwd()))
            else:
                child = str(base / (name + '.rs'))
                if child not in sources:
                    child = str(base / name / 'mod.rs')
            inherited = test or '#[cfg(test)]' in attrs
            if child == 'benchmarks/context_bench.rs' and inherited:
                continue  # reported as an experiment outside src/
            require(child in sources, f'unresolved module: {path} -> {child}')
            pending.append((child, target, inherited))
    require(paths.keys() == sources, f'unclassified module: {sorted(sources - paths.keys())[:1]}')
    return paths


def contracts(verification, indexes, sources):
    names = {}
    for line in (verification / 'system-functions.txt').read_text().splitlines():
        path, *functions = line.split()
        require(path not in names, f'duplicate module: {path}')
        names[path] = Counter(functions)
    require(names.keys() == sources, 'module baseline mismatch')
    symbols = {}
    for symbol, guard, sha in table(verification / 'system-symbols.tsv', 3):
        key = symbol, guard
        require(key not in symbols, f'duplicate declaration: {symbol}')
        path, _, fn = symbol.partition('::')
        require(path in sources and fn and re.fullmatch('[a-f0-9]{64}', sha), f'bad symbol: {symbol}')
        names[path][fn.split('::')[-1]] -= 1
        symbols[key] = sha
    for path, counts in names.items():
        require(not any(counts.values()), f'declaration multiplicity mismatch: {path}')

    library = {'mixedRuntime': 'tests::mixed_runtime', 'privateHandles': 'tests::handles::private_handles',
               'scopeAttachOrder': 'browser::interaction::desktop_attach_order'}
    tests = set((verification / 'rust-tests.txt').read_text().splitlines())
    expected = defaultdict(dict)
    for symbol, guard, sha, entry, effect, proof, test, receipt, gap in table(
            verification / 'system-contracts.tsv', 9):
        key = symbol, guard
        require(symbols.get(key) == sha, f'orphan or stale contract: {symbol}')
        require(receipt not in expected[key], f'duplicate receipt: {symbol}')
        owned = library[receipt] == test if receipt in library else f'core {test} {receipt}' in tests
        require(owned, f'wrong test owner: {receipt}')
        expected[key][receipt] = ['replay', entry, effect, 'Coder.' + proof, test, receipt, gap]
    require(expected, 'empty contracts')
    referenced = {detail[3] for links in expected.values() for detail in links.values()}
    levels = {}
    proof_lines = (indexes / 'proof-index.tsv').read_text().splitlines()
    require(proof_lines[0].split('\t') == PROOFS, 'bad proof index header')
    allowed = {'L0 primitive', 'L1 component', 'L2 subsystem', 'L3 interaction',
               'L4 product-profile', 'L5 whole-system'}
    for line in proof_lines[1:]:
        fields = line.split('\t')
        require(len(fields) == len(PROOFS), 'malformed proof index row')
        level, _, role, declaration, *_ = fields
        if declaration in referenced:
            require(role == 'theorem', f'not an indexed theorem: {declaration}')
            require(level in allowed, f'bad theorem level: {declaration}')
            require(declaration not in levels, f'duplicate theorem: {declaration}')
            levels[declaration] = level
    domains, links = {}, defaultdict(dict)
    for domain, symbol, guard, sha, *detail in table(indexes / 'contract-index.tsv', 11, INDEX):
        key = symbol, guard
        path = symbol.partition('::')[0]
        require(symbols.get(key) == sha, f'orphan or stale index: {symbol}')
        require(domains.setdefault(path, domain) == domain, f'domain mismatch: {path}')
        receipt = detail[5]
        require(receipt not in links[key], f'duplicate index row: {symbol}')
        links[key][receipt] = detail
    for key in symbols:
        wanted = expected.get(key, {'-': ['missing', '-', '-', '-', '-', '-', 'unreviewed']})
        require(links[key] == wanted, f'index coverage mismatch: {key[0]}')
        for detail in expected.get(key, {}).values():
            require(detail[3] in levels, f'not an indexed theorem: {detail[3]}')
    return symbols, domains, expected, levels


def rust(rows, roots, sources, args):
    paths = modules(roots, sources)
    symbols, domains, bindings, levels = contracts(args.verification, args.indexes, sources)
    for path, target in roots.items():
        if target.startswith('bin:'):
            require((path + '::main', '-') in symbols, f'missing binary entry: {path}')
    anchors = {}
    for kind, symbol, owner, entry, effect in table(args.owners, 5):
        require(kind in ('foreground', 'adapter', 'linked') and symbol not in anchors, f'bad anchor: {symbol}')
        anchors[symbol] = kind, owner, entry, effect
    seen = set()
    for path, edges in sorted(paths.items()):
        targets = ','.join(sorted(t + ('[test]' if test else '') for t, test in edges))
        excluded = all(test for _, test in edges)
        common = dict(domain=domains.get(path, 'unknown'), target=targets)
        if excluded:
            common.update(evidence='excluded', gap='only via cfg(test) module')
        scope = 'test' if excluded else 'workspace'
        rows.append(Row('module', scope, path, entry=targets, sha=digest(Path(path).read_bytes()), **common))
        text = Path(path).read_text()
        for match in CFG.finditer(text):
            line = text.count('\n', 0, match.start()) + 1
            column = match.start() - text.rfind('\n', 0, match.start())
            guard = match.group()
            local = common.copy()
            if guard in ('#[cfg(test)]', 'cfg!(test)') or guard.startswith('#[cfg(all(test,'):
                local.update(evidence='excluded', gap='test-only guard')
            rows.append(Row('cfg', 'test' if 'evidence' in local else scope, f'{path}:{line}:{column}',
                            guard, entry=path, **local))
        for m in INLINE.finditer(text):
            require(excluded or text[:m.start()].rstrip().endswith('#[cfg(test)]'), f'review inline module: {path}')
            rows.append(Row('inline', 'test', path + '::' + m[1], 'cfg(test)', target=targets,
                            domain=common['domain'], evidence='excluded', gap='inline test module'))

    for (symbol, guard), sha in symbols.items():
        path = symbol.partition('::')[0]
        edges = paths[path]
        test = all(t for _, t in edges) or bool({'test', 'cfg (test)'} & set(guard.split(';')))
        targets = ','.join(sorted({t for t, only_test in edges if test or not only_test}))
        base = dict(subject=symbol, guard=guard, target=targets, domain=domains[path], sha=sha)
        links = bindings.get((symbol, guard), {})
        if test:
            require(not links, f'replay on test-only symbol: {symbol}')
            rows.append(Row('function', 'test', **base, entry=targets, evidence='excluded',
                            gap='test attribute or test-only module'))
            continue
        owner, entry, effect = 'unknown', targets, 'unknown'
        if symbol in anchors:
            seen.add(symbol)
            kind, owner, entry, effect = anchors[symbol]
            if kind == 'linked':
                require(links and entry == effect == '-', f'unbound replay owner: {symbol}')
            else:
                rows.append(Row(kind, 'workspace', **base, owner=owner, entry=entry, effect=effect,
                                evidence='source-note', gap='manual boundary; not execution evidence'))
        require(not links or owner not in ('unknown', '-'), f'missing replay owner: {symbol}')
        # A new replay must not erase an existing individual adapter review.
        if not links or kind != 'linked':
            require(all(v == v.strip() and v not in ('unknown', '-') for v in (owner, entry, effect))
                    and not owner.startswith('module: ') and not effect.startswith('module scope: '),
                    f'missing individual source review: {symbol}')
        if not links:
            rows.append(Row('function', 'workspace', **base, owner=owner,
                            entry=entry, effect=effect,
                            gap='no reviewed replay link; effects not established'))
        for _, entry, effect, theorem, case, receipt, gap in links.values():
            rows.append(Row('function', 'workspace', **base, owner=owner, entry=entry, effect=effect,
                            theorem=theorem, level=levels[theorem], evidence='replay-link', test=case,
                            receipt=receipt, gap=gap))
    require(seen == anchors.keys(), f'orphan anchor: {sorted(anchors.keys() - seen)[:1]}')


def other(rows, tracked, sources):
    operations = {
        '.github/workflows/homebrew.yml': ('Homebrew tap and prefix', 'compare formula, check fetched URL and digest in Lean, install and test'),
        '.github/workflows/licenses.yml': ('CI license and packaging workspace', 'install tools, check licenses and build distribution'),
        '.github/workflows/release-build.yml': ('tagged Linux candidates', 'check protected ref and version, package, extract and run candidate --version in build job, upload artifacts and separately attest without executing them in attest job; no release publication'),
        '.github/workflows/verification.yml': ('CI model and implementation jobs', 'check models, replay implementation and inspect conformance log'),
        'verification/Audit.lean': ('Lean environment', 'audit model imports, declarations, dependencies and allowed axioms'),
        'verification/CheckCatalog.lean': ('bundled and offline model data', 'verify catalog rates, capabilities and effort values'),
        'verification/CheckSigil.lean': ('offline retry cases', 'compare granted reply projections without executing a graph'),
        'verification/Homebrew.lean': ('host package selection', 'compare supplied release URL and digest with immutable archive expectations'),
        'verification/ProofIndex.lean': ('proof and source indexes', 'validate declaration attribution, documentation and replay links; export indexes'),
        'verification/Scenarios.lean': ('product fixture inputs', 'emit ordered default or terminal journey pairs'),
        'verification/Suite.lean': ('test plan and discovered results', 'check ownership and results and write observation list'),
        'verification/VerifyUsage.lean': ('numeric usage stream', 'validate each cache partition and price before publishing totals'),
        'verification/check-harbor.sh': ('Docker trial observations', 'validate external numeric data and run Lean comparison'),
        'verification/check.sh': ('verification workspace', 'dispatch model or implementation gate, collect receipts, replay and challenge results'),
        'verification/contract_probe.py': ('isolated proof-index copies', 'challenge symbol, fingerprint and link acceptance'),
        'verification/control_probe.py': ('worker and diagnostic fixtures', 'exercise evidence failures and rejection diagnostics'),
        'verification/controls.py': ('Lean control workers', 'run mutated cases and require intended rejection diagnostics'),
        'verification/coverage/attribution.py': ('Lean declaration reviews', 'compare file digests, roles and levels with the elaborated proof index'),
        'verification/coverage/boundaries.py': ('assumptions and resources', 'check trust ranges, resource graph, joint edges and negative cases'),
        'verification/coverage/identity.py': ('identity inventory', 'check ownership rules, qualified Rust excerpts and negative cases'),
        'verification/coverage/check_profiles.py': ('support inventory', 'check profile outcomes, source pins and negative cases'),
        'verification/coverage/check_supplement.py': ('checkout delta', 'check path assignments, source sites, selections and guard coverage'),
        'verification/coverage/external.py': ('non-core producer inventory', 'check source bindings and optional receipt shapes, not value equality'),
        'verification/coverage/matrix.py': ('coverage inventory', 'join checkout, owners and proof indexes and emit or compare matrix'),
        'verification/coverage/probe.py': ('isolated inventory copies', 'mutate ownership and coverage inputs and require targeted failures'),
        'verification/evidence.py': ('producer workspace', 'dispatch capture workers and publish checked output sets'),
        'verification/harbor_local.py': ('local adapter fixture', 'exercise one-use Harbor setup with host doubles and native CLI'),
        'verification/installed_local.py': ('temporary Cargo prefix', 'install CLI offline and observe installed path selection and update requests'),
        'verification/install_probe.py': ('installation dry run', 'observe Make selection without installing packages'),
        'verification/release_evidence.py': ('disposable release fixtures', 'exercise archive and approval checks with isolated keys and simulated services'),
        'Makefile': ('build, install and CLI launch environment', 'dispatch builds, checks, packaging, local installs and optional live CLI actions including sign-in, trust changes, prompts and unsandboxed Bash agent modes'),
        'Formula/coder-agent.rb': ('Homebrew prefix', 'install packaged CLI and notices, plus voice starting at 0.1.3'),
        'coder_harbor.py': ('Harbor environment', 'run Coder agent'),
        'editors/winc/sigil/scripts/check.sh': ('Winc plugin', 'invoke Coder Sigil checker'),
        'scripts/voice-entitlements.plist': ('macOS signing inputs', 'request microphone input for the signed voice helper'),
        'scripts/voice-info.plist': ('macOS helper metadata', 'embed helper identity and microphone purpose string'),
        'scripts/dist.py': ('release staging', 'build and archive distribution'),
        'scripts/linux-license-tools.sh': ('Linux runner', 'install pinned license tools'),
        'scripts/mbx-cargo': ('build environment', 'require mbx, refuse conflicting compiler wrappers, unset CARGO, set development job defaults and override remote and cache settings before exec'),
        'scripts/publish-voice-model.sh': ('local model staging and remote models-v1 release', 'reuse or download model and check digest even for plan; only first argument --publish requests gh release create with asset'),
        'scripts/release_gate.py': ('draft review and approval evidence', 'query GitHub, inspect tag and jobs, download and verify staged assets and platform evidence; review emits manifest, check also verifies detached approval; neither publishes'),
        'scripts/verify_release.py': ('archive', 'check binary and licenses'),
        'voice/native/whisper.cmake': ('native build tree', 'substitute checked source copies into Whisper and optional ggml-metal targets; gate first-window encoder reuse and change Metal descriptor dimensions'),
        'verification/catalog_evidence.py': ('catalog evidence and optional linked account', 'fetch public data, optionally run authenticated Codex metadata listing under CODER_VERIFY_CODEX=1, write observations and check generated Lean source'),
    }
    for path, mode in tracked.items():
        p = Path(path)
        if path in sources:
            continue
        test = 'tests' in p.parts or path.endswith('/test.sh')
        experiment = 'examples' in p.parts or 'benchmarks' in p.parts
        if p.suffix == '.rs' or path.endswith('/Cargo.toml') and experiment:
            require(test or experiment, f'unclassified Rust file: {path}')
            rows.append(Row('external-source', 'test' if test else 'experiment', path, evidence='excluded',
                            gap='test harness' if test else 'example, benchmark or task fixture'))
        elif path.endswith(('.sgl', '.sgl.in')):
            used = p.name in ('coder.sgl', 'bounded-loop.sgl', 'brief.sgl')
            rows.append(Row('graph', 'workspace' if used else 'experiment', path, entry=path,
                            evidence='unmodeled' if used else 'excluded', sha=digest(p.read_bytes()),
                            gap='reviewed program or bundled viewer data; nodes not indexed' if used
                            else 'offline graph fixture'))
        elif (mode == '100755' or path.startswith(('scripts/', '.github/workflows/'))
              or p.suffix in ('.py', '.sh', '.rb', '.cmake', '.ps1', '.js')
              or p.name == 'Makefile' or path.endswith('Dockerfile')
              or (p.parent == Path('verification') and p.suffix == '.lean' and p.name != 'Coder.lean')):
            scope = 'test' if test else 'experiment' if experiment else 'operations'
            owner, effect = operations.pop(path, ('unknown', 'unknown'))
            require(scope != 'operations' or owner != 'unknown', f'missing operational owner: {path}')
            rows.append(Row('script', scope, path, entry=path, domain='operations', sha=digest(p.read_bytes()),
                            owner=owner, effect=effect,
                            evidence='unmodeled' if scope == 'operations' else 'excluded',
                            gap='operational effects not linked' if scope == 'operations' else f'{scope} harness'))
    require(not operations, f'orphan script owner: {sorted(operations)[:1]}')
    for subject, gap in [
        ('generated', 'macro expansions, derives and compiler-generated code outside syn baseline'),
        ('closures', 'closures and async lowering not separately identified'),
        ('external', 'third-party sources and native libraries outside workspace'),
        ('outputs', 'ignored build products, generated receipts and experiment outputs'),
        ('data', 'non-executable data, documentation and assets outside script inventory'),
    ]:
        rows.append(Row('exclusion', 'excluded', subject, evidence='excluded', gap=gap))


MODULES = ['module', 'state-boundary', 'entry-surface', 'potential-effects']


def guard_sites(path):
    # Use the reviewed checkout delta, not the enclosing module's effects.
    # check_supplement.py independently pins these ranges and their contents.
    sites = defaultdict(list)
    for key, scope, _, ranges, owner, entry, effect, gap in table(
            path, 8, 'id scope paths sites owner entry effect gap'.split()):
        if ranges == '-':
            continue
        for region in ranges.split(';'):
            source, spans = region.rsplit(':', 1)
            for span in spans.split(','):
                endpoints = span.split('-')
                sites[source].append((int(endpoints[0]), int(endpoints[-1]), key, scope, owner, entry, effect, gap))
    return sites


def attribute(rows, path, supplement):
    """Report the reviewed outer boundary, not inferred per-function behavior."""
    sites = guard_sites(supplement)
    boundaries = {}
    for module, owner, entry, effect in table(path, 4, MODULES):
        require(module not in boundaries, f'duplicate module authority: {module}')
        require(all(v == v.strip() and v not in ('-', 'unknown') for v in (owner, entry, effect)),
                f'incomplete module authority: {module}')
        boundaries[module] = owner, entry, effect
    shipped = {r.subject for r in rows if r.kind == 'module' and r.scope == 'workspace'}
    require(shipped == boundaries.keys(), 'module authority mismatch')
    for r in rows:
        if r.scope != 'workspace' or r.evidence != 'unmodeled':
            yield r
            continue
        if r.kind in ('package', 'feature', 'dependency'):
            package = r.subject.split(':')[0]
            effect = {'package': 'define workspace targets and dependencies',
                      'feature': r.effect, 'dependency': 'select external platform dependency'}[r.kind]
            yield replace(r, owner=package + ' build manifest', effect=effect,
                          gap='manifest selection only; runtime behavior not linked')
        elif r.kind == 'graph':
            yield replace(r, owner='Sigil program data', effect='supply graph to loader or viewer')
        elif r.kind == 'cfg':
            source, line, _ = r.subject.rsplit(':', 2)
            matches = [site for site in sites[source] if site[0] <= int(line) <= site[1]]
            require(len(matches) == 1, f'guard attribution: {r.subject}')
            _, _, key, scope, owner, entry, effect, gap = matches[0]
            require(scope in ('optional', 'shipped', 'build'), f'non-product guard: {r.subject}')
            yield replace(r, owner=owner, entry=entry, effect=effect, evidence='source-note',
                          gap=f'{key}: {gap}')
        elif r.kind == 'function':
            yield r  # Keep the required individual review, even without a replay.
        elif r.kind in ('bin', 'lib', 'module'):
            module = r.subject.partition(':')[0]
            owner, entry, effect = boundaries[module]
            yield replace(r, owner='module: ' + owner, effect='module scope: ' + effect,
                          entry=r.entry if r.kind in ('bin', 'lib') else entry,
                          gap='module context only; individual effects and contract not established')
        else:
            raise ValueError(f'unclassified workspace row: {r.kind}')


def local_sites(rows, path):
    # Qualified body hashes join the exact AST snapshot, never bare names.
    functions = {(r.subject, r.guard): r for r in rows if r.kind == 'function'}
    seen = set()
    for name, guard, sha, mutable, writes, calls, opaque in table(path, 7):
        key = name, guard
        require(key not in seen, f'duplicate footprint: {name}')
        seen.add(key)
        r = functions.get(key)
        require(r and r.sha == sha, f'stale or orphan footprint: {name}')
        if r.scope == 'test':
            continue
        for field in (mutable, writes, calls, opaque):
            entries = field.split(';')
            require(all(entries) and entries == sorted(set(entries)), f'malformed footprint: {name}')
        yield Row('syntax', 'workspace', name, guard, target=r.target, domain=r.domain,
                  owner=r.owner, entry=name, sha=sha, evidence='source-note',
                  effect=f'mutable={mutable} writes={writes} calls={calls} opaque={opaque}',
                  gap='lexical only; no expansion, resolution, order, multiplicity or transitive effects')
    require(seen == functions.keys(), 'missing function footprint')


def generate(args):
    rows = []
    tracked = files()
    roots, sources = workspace(tracked, rows)
    rust(rows, roots, sources, args)
    other(rows, tracked, sources)
    rows = list(attribute(rows, args.modules, args.supplement))
    rows.extend(local_sites(rows, args.verification / 'system-sites.tsv'))
    require(len(set(rows)) == len(rows), 'duplicate matrix row')
    return sorted(rows)


def render(rows, summary):
    if not summary:
        return '\t'.join(HEADER) + '\n' + ''.join(row.line() for row in rows)
    groups = defaultdict(list)
    for row in rows:
        groups[row.kind, row.scope, row.evidence].append(row.line())
    text = 'schema\tkind\tscope\tevidence\trows\tsha256\n'
    for key, lines in sorted(groups.items()):
        text += '\t'.join([VERSION, *key, str(len(lines)), digest(''.join(lines).encode())]) + '\n'
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verification', type=Path, default=Path('verification'))
    parser.add_argument('--indexes', type=Path, default=Path('target/verification'))
    parser.add_argument('--owners', type=Path, default=HERE/'owners.tsv')
    parser.add_argument('--modules', type=Path, default=HERE/'modules.tsv')
    parser.add_argument('--supplement', type=Path, default=HERE/'supplement.tsv')
    parser.add_argument('--summary', action='store_true', help='emit compact per-group review pins')
    parser.add_argument('--check', type=Path, help='verify an existing matrix (or --summary pins)')
    args = parser.parse_args()
    text = render(generate(args), args.summary)
    if args.check:
        require(args.check.read_bytes() == text.encode(), 'summary drift' if args.summary else 'matrix drift')
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, IndexError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f'coverage: {error}')
