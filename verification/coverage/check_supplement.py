#!/usr/bin/env python3
"""Validate the 01.1 delta against coverage-v1 and the local checkout. No writes."""
import argparse
from fnmatch import fnmatchcase
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

HEADER = 'id scope paths sites owner entry effect gap'.split()
MATRIX = ('schema kind scope subject guard target domain state-owner entry effect theorem '
          'level evidence test receipt gap sha256').split()
DIRECT = {'module','package','script','external-source','graph'}
SCOPES = set('optional shipped generated build operations verification experiment test excluded'.split())
# Only record membership for model sources, registries, docs and historical reports.
# In particular, checks of matrix.py must not recursively hash this checker via pins.tsv.
NAMES = set('lean-models verification-data guides journal reports unused-icons docs'.split())
PINS = {
    "@features": "1e46746acb43ebd5ef3a6b18782b1e9accbec21fabf1032a7437e6848334e582",
    "@guards": "b555a7a72725d342a54b79512d6d2e3f369ecb9a14caa9dfb0417eeed2bd28e2",
    "@includes": "54f3329e1fb0428f4e7805b58f7edab8b0a883fea3ccb7e16c4a195a6d4e4546",
    "@selectors": "47015289f34aa8773dd5c211dfbe7081f2416356e44629a364983ce8c0d84da5",
    "@sources": "a77e5e40a47bbfe951f67c6c6ce287da8da886c16342d8965b1e583abb20a4ff",
    "agent-children": "072371287ba41b6fa02c69098892ebccd3dcbd744d5cdc34e56282bd6bfb518e",
    "aliases": "20a518202f1c3d0711c8649ea2ce6d5a1ac147539ee6ea6363578adc7be7ecd1",
    "browser": "1740bde6fc4e004c316f764f97d271464f1aa0140ffcf71944edaab27cdceb02",
    "catalog": "44209305c461f0d6bf14ec4bed6913cb13fc57dea333016b8ea0d1c90f98de09",
    "ci-inline": "4f1f5325146d1c6f4fb515c9827e9260560804c914676389fc64c2a9e2ef1f14",
    "compiler": "07bcab9fa11ec132a0170700f9d73ba0a3f0166edb6607404ed7aaef79e5517c",
    "copilot": "74f0fe52cfb3d1e2dba189d866f1389b9a1b7b2757641e8114b640d0c13efdef",
    "dependency-switches": "4b9b4fc24a1ced226d6d80854c91492a62ed61a777cb525550c6074713c5ce7e",
    "dev-switches": "53d454c293d70fb152cc0d71da591eae21e82926fe26840f0166f380ccc89c52",
    "discovery": "803aeefa69abade1308b816d39396ea624d250b4ce46271d85e95afd585b58b8",
    "docs": "e056323d3cdb6669bf2e348c0e102a2319f80ff512f8259a85569e8ccd94b471",
    "fixture-host": "9d1869b9e27b2abcd99f354146dc409c799cf10bdcacc7f7f9161d68c32431e0",
    "guides": "149087d44e221faa184f18b484aacad6c5f3b6b0c06dae3390b77c2b1bb12033",
    "harbor": "e8944a8d8c2d0d24c4a1e0a3bca47c269d3aed5c7b147fe9986b25a458c28ef5",
    "harbor-test": "6d91db18b84ac364e76641a06b6809047e1b8e263fd06481b2ce4982acfa7d02",
    "images": "cc076e56082b022a85315767d27dd7ea4252720f3501db3c5ec4e9ddc7d9ca62",
    "instructions": "05daf658eb30b6e7ed3a2d94927b8e46e36ce49ad33ca4ddf39c51f9ea5a1d07",
    "journal": "0d5b9f411fb94bda9a49d04c3f89795feeae81726a7305dc3bfff6b199520109",
    "journeys": "99e5f92e89306e7668d7138bd852a6eb9c6606c6d2b68daa5c9e8422b28cecb5",
    "lean-models": "f3baadfe6bf179d57dc61f65f9ba21b5e213a730c425f1c53cab4329e70f4eed",
    "lean-tools": "fb268adb69b54383c997e5fb52e3540f2de25a3c4a760222452690f318d6b5eb",
    "mcp-daemon": "e08049674d8dcc9e425e3e709d9b9636163e5ab647e2b449de503f678852828d",
    "project": "33d7d5823343597a7124ba678fcf78dc344611fe32fcf5c56fdb6b4c5d83d061",
    "reference": "9c0921d060e64e4c669a21e227c7e58ce0f01bcb3519c5613caf0d9f8482a716",
    "release": "a4fff4a933f885ba46bfb800d4881d178acefc8473edd307ffd92286dc16f51d",
    "replay-generation": "138bd7f4a9e71684f6c326f243aba44407c8c3c99ad3026dd47ab6a337f90495",
    "reports": "a83d424425066b8c8962ecde93a44923928daeba12bc25306cd3c97b5c9c93ec",
    "repository": "d45ef48ae4ce93b6f5cdfb6ec9a246a479742e2d1eb4fc1321e604d8da5ce18d",
    "rust-build": "2518da62962af17cae502fc46750eb3c2e1902bea297f96ac3446a1336e9e4dc",
    "samples": "b568355c1d9d35a6ab8e5fcc2e3a0dfba1e348104faf10151cf841c665695b76",
    "scope-launch": "e2913f54266ecd2f284594f6ad6caa844c6f6ca9e4eb2c7ff8a2d6961b22e44d",
    "scope-peer": "3143e1dd73b2134576bf6e7ad534c9acc732e98d5b60e1650ac721ea8cbbc450",
    "scope-ui": "7d5ecdbe3b9b601e68cd7900d1c51409b1e4931d333dbf2763595272db89f130",
    "settings": "e8ca81a1f1ca54875c160e73470f83cc06e826778c6bd40fdc79c61fc7464f6a",
    "shadow-git": "8e66860aaaa69b2cb2995fed202497c50abd5159e90fcb8c8834bc555dfa2575",
    "sigil-lab": "f4035dfe26586013ead6ba49598ebf606299e127d844b88ee62f111187b0080c",
    "sync": "d99f01dfc5c2cbedaab7afcaf29cbfe2101ee9585ddc4cabcddaa514afdd2aeb",
    "tasks": "8300a0b69b52d0dff3858044de543277523704d4159e9c5991ed425cb560bee9",
    "terminal": "4f98e9ff225e350561873525fe18b0668c34cf38aa84fccec8bab17ea7fd219c",
    "unused-icons": "bd0fc871813c2e4b23dfbe132651fb31f8d5110c0fd6850595993e693f157b9a",
    "update": "759becef01168d84bccf1cd5a9403c46f3a4d66ad7dc8485e5901259021dd8b8",
    "verification-data": "76370c71a4035a0053bd167c285b42881cb952ded38d54722f21bfab480192ec",
    "vertex": "d6dc7643d3b348367f0976e769a8d45373b93b6fa816a287b406707597adc7f9",
    "voice-backend": "b9db70a17d060b7563d8f8d109bc841c2d1ff58d5f57be7c0fde1ce2ac609dd2",
    "voice-native": "9711108f5789d2e0ec5434db43619d3945320a4f70e0dbb5c22d9e4daa137262",
    "winc": "c57c75bea02859900fbc149de77cdd2dc813b3cbb48abdcc09c62fd78632e49a"
}


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(data):
    return sha256(data).hexdigest()


def records(text, header):
    lines = text.splitlines()
    need(lines and lines[0].split('\t') == header, 'bad header')
    for line in lines[1:]:
        cells = line.split('\t')
        need(len(cells) == len(header) and all(v and v == v.strip() for v in cells), 'malformed row')
        yield dict(zip(header, cells))


def checkout():
    # Match matrix.files' tracked + non-ignored local universe. Do not recurse through target.
    data = subprocess.check_output(['git','ls-files','-z','--cached','--others','--exclude-standard'])
    names = data.decode().split('\0')[:-1]
    need(len(names) == len(set(names)), 'duplicate Git paths')
    for name in names:
        p = Path(name)
        need(p.is_file() and not p.is_symlink(), 'missing or unsafe path: '+name)
    return set(names)


@lru_cache(None)
def read(path):
    return Path(path).read_bytes()


@lru_cache(None)
def lines(path):
    return read(path).decode().splitlines()


def project(rows, names):
    direct, guards, features, deps, includes = {}, {}, {}, set(), set()
    for row in rows:
        kind, scope, subject = row['kind'], row['scope'], row['subject']
        need(row['schema']=='coverage-v1','matrix schema')
        if kind in DIRECT:
            path = row['entry'] if kind=='package' else subject
            need(path in names and path not in direct, 'missing or repeated base path: '+path)
            direct[path] = (kind,scope)
            if kind!='external-source':
                need(row['sha256']==sha(read(path)), 'stale matrix: '+path)
            if kind=='module':
                # Direct string literal includes only. Includes inside test submodules count
                # as syntax here; product classification is made separately in the table.
                for m in re.finditer(r'include_(?:str|bytes)!\(\s*"([^"]+)"', read(path).decode()):
                    dest = (Path(path).parent/m[1]).resolve().relative_to(Path.cwd()).as_posix()
                    need(dest in names,'missing include: '+dest)
                    includes.add((path,read(path).decode().count('\n',0,m.start())+1,dest))
        elif kind=='cfg' and scope=='workspace':
            path, line, col = subject.rsplit(':',2)
            key = (path,int(line),int(col))
            need(key not in guards and path in names,'bad guard: '+subject)
            need(lines(path)[key[1]-1][key[2]-1:].startswith(row['guard']), 'stale guard: '+subject)
            guards[key] = row['guard']
        elif kind=='feature':
            need(subject not in features,'duplicate feature')
            features[subject] = row['effect']
        elif kind=='dependency':
            key=(subject,row['guard'])
            need(key not in deps,'duplicate platform dependency')
            deps.add(key)
    expected, targets = {}, set()
    for path,(kind,_) in direct.items():
        if kind!='package':
            continue
        manifest = tomllib.loads(read(path).decode())
        name = manifest['package']['name']
        for feature, enabled in manifest.get('features',{}).items():
            expected[name+':'+feature] = 'enables: '+(','.join(enabled) or '[]')
        for guard, spec in manifest.get('target',{}).items():
            targets.update((name+':'+d,guard) for d in spec.get('dependencies',{}))
    need(features==expected and deps==targets,'manifest selection mismatch')
    return direct,guards,features,deps,includes


def parts(field):
    return [] if field=='-' else field.split(';')


def digest(obj):
    return sha(json.dumps(obj,sort_keys=True,separators=(',',':')).encode())


def validate(table, names, base, summary=False):
    direct,guards,features,deps,includes = base
    uncovered = names - direct.keys()
    assignments, spans, pins = {}, {}, {}
    for row in table:
        key = row['id']
        need(key not in pins and re.fullmatch('[a-z][a-z-]*',key),'duplicate or invalid id: '+key)
        need(row['scope'] in SCOPES,'scope: '+key)
        need(all(row[k] not in ('-','unknown','?','') for k in ('owner','entry','effect','gap')), 'empty attribution: '+key)
        need(row['sites']!='-' or row['scope']=='excluded','missing sites: '+key)
        members = {}
        for pattern in parts(row['paths']):
            need('*' not in pattern or key in NAMES or key=='tasks', 'unreviewed wildcard: '+key)
            matches = {p for p in uncovered if fnmatchcase(p,pattern)}
            need(matches,'empty selector: '+pattern)
            for p in sorted(matches):
                need(p not in assignments,'overlap: '+p)
                assignments[p] = key
                members[p] = '-' if key in NAMES else sha(read(p))
        references = []
        for site in parts(row['sites']):
            path,nums = site.rsplit(':',1)
            need(path in names,'orphan site: '+path)
            for span in nums.split(','):
                need(re.fullmatch(r'[1-9]\d*(?:-[1-9]\d*)?',span),'bad range: '+site)
                lo,hi = int(span.split('-')[0]),int(span.split('-')[-1])
                need(1<=lo<=hi<=len(lines(path)),'bad range: '+site)
                spans.setdefault(path,[]).append((lo,hi,key))
                references.append(lines(path)[lo-1:hi])
        pins[key] = digest([row,members,references])
    missing = sorted(uncovered-assignments.keys())
    need(not missing,'unassigned paths: '+', '.join(missing[:5]))
    def at(path,n):
        return [k for a,b,k in spans.get(path,[]) if a<=n<=b]
    selectors=[]
    for path,(kind,_) in sorted(direct.items()):
        if kind!='package':
            continue
        # This checkout uses single-line dependency declarations. Refuse new
        # switches without an explicit runtime or test owner.
        for num,line in enumerate(lines(path),1):
            if re.search(r'\b(?:features|optional)\s*=',line):
                owners=set(at(path,num)) & {'dependency-switches','dev-switches'}
                need(len(owners)==1,'dependency switch: '+path+':'+str(num))
                selectors.append([path,num,line,owners.pop()])
    pins['@selectors']=digest(selectors)
    pinned_guards=[]
    for (path,n,c),guard in sorted(guards.items()):
        owners=at(path,n)
        need(len(owners)==1,'guard attribution: '+path+':'+str(n))
        pinned_guards.append([path,n,c,guard,owners[0]])
    # Embedding already inventoried .sgl graphs is not a new path. Require a
    # concrete consumer site for every new literal include, not just a glob.
    for path,n,dest in includes:
        if dest not in direct:
            need(assignments[dest] in at(path,n) or direct[path][1]=='test'
                 or (path=='src/terminal/voice.rs' and dest=='src/default-config.json'
                     and '#[cfg(test)]\nmod tests {' in '\n'.join(lines(path)[:n])),
                 'missing include owner: '+dest)
    pins['@guards'] = digest(pinned_guards)
    pins['@features'] = digest([features,sorted(deps)])
    pins['@includes'] = digest(sorted(includes))
    pins['@sources'] = digest({p:direct[p] for p in spans if p in direct})
    if not summary:
        drift=sorted(k for k in pins.keys()|PINS.keys() if pins.get(k)!=PINS.get(k))
        need(not drift,'review drift: '+', '.join(drift))
    return pins,assignments


def probes(table,names,base):
    direct, guards, features, deps, includes = base
    def change(key,**edits):
        return [{**r,**edits} if r['id']==key else r for r in table]
    cases = [
        ('duplicate',table+table[:1],names,base),
        ('unassigned',[r for r in table if r['id']!='winc'],names,base),
        ('overlap',change('docs',paths='src/services.json'),names,base),
        ('empty attribution',change('browser',owner='unknown'),names,base),
        ('orphan site',change('compiler',sites='nonexistent.rs:1'),names,base),
        ('bad range',change('compiler',sites='src/main.rs:1-999999'),names,base),
        ('review drift: copilot',change('copilot',entry='unrelated'),names,base),
        ('review drift: journal',change('journal',scope='shipped'),names,base),
        ('review drift: harbor',change('harbor',effect='proved'),names,base),
        ('guard attribution',[r for r in table if r['id']!='vertex'],names,base),
        ('dependency switch',[r for r in table if r['id']!='dev-switches'],names,base),
        ('unassigned',table,names|{'new-adapter.lua'},base),
        ('review drift: @guards',table,names,(direct,dict(list(guards.items())[1:]),features,deps,includes)),
        ('review drift: @features',table,names,(direct,guards,{**features,'coder:vertex':'disabled'},deps,includes)),
        ('review drift: @includes',table,names,(direct,guards,features,deps,set())),
        ('empty selector',table,names,(dict(direct,**{'src/prompt.md':('script','operations')}),guards,features,deps,includes)),
    ]
    for reason,rs,ns,bs in cases:
        try:
            validate(rs,ns,bs)
        except ValueError as exc:
            need(str(exc).startswith(reason), f'wanted {reason}, got {exc}')
        else:
            raise ValueError('accepted mutation: '+reason)
    validate(table,names,base)
    print(f'{len(cases)} in-memory negative controls rejected; baseline rechecked')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--matrix',help='existing coverage-v1 TSV, - for stdin; default: in-memory matrix.py using existing indexes')
    parser.add_argument('--table',type=Path,default=Path(__file__).with_name('supplement.tsv'))
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--probe',action='store_true')
    mode.add_argument('--summary',action='store_true',help='candidate digests only, no pin comparison')
    mode.add_argument('--expand',action='store_true',help='list exact path assignments')
    args=parser.parse_args()
    names=checkout()
    if args.matrix is None:
        text=subprocess.check_output([sys.executable,'-B','verification/coverage/matrix.py'],text=True)
    else:
        text=sys.stdin.read() if args.matrix=='-' else Path(args.matrix).read_text()
    base=project(records(text,MATRIX),names)
    table=list(records(args.table.read_text(),HEADER))
    pins,assigned=validate(table,names,base,args.summary)
    if args.summary:
        print(json.dumps(pins,indent=4,sort_keys=True)); return
    if args.expand:
        for path,owner in sorted(assigned.items()):
            print(owner,path,sep='\t')
        return
    direct,guards,features,deps,includes=base
    print(f'supplement-v1: {len(names)} paths = {len(direct)} base + {len(assigned)} delta; {len(table)} groups; '
          f'{len(guards)} production guards, {len(features)} features, {len(deps)} platform dependencies, '
          f'{len(includes)} literal includes (including tests); source review only')
    if args.probe:
        probes(table,names,base)


if __name__=='__main__':
    try:
        main()
    except (ValueError,OSError,IndexError,KeyError,subprocess.CalledProcessError) as exc:
        sys.exit('supplement: '+str(exc))
