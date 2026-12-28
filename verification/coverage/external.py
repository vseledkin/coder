#!/usr/bin/env python3
"""Review non-core source bindings. No imports of producers, commands or writes."""
import argparse
import ast
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

TABLE = Path(__file__).with_suffix('.tsv')
HEADER = 'resource edge strength producer command capture receipt prediction lean sources cases positive rejected hypotheses_and_claim gap'.split()
# Separate from the proposed table: resource, exact writer, number of scenarios,
# prediction/theorem module. A test owner is relative to the trajectory example.
OWNERS = {
    'sigilReplay': ('offline', 'sigilReplay', 15, 'Sigil/Replay'),
    'sigilLoopback': ('fixture', 'sigilFull', 12, 'Sigil/Loopback'),
    'sigilLease': ('fixture', 'sigilFull', 1, 'Sigil/Lease'),
    'sigilManual': ('fixture', 'sigilFull', 2, 'Sigil/Manual'),
    'sigilTools': ('fixture', 'sigilFull', 12, 'Sigil/Tools'),
    'taskAdmission': ('trial', 'trajectory:registry::tests::admission_receipt', 32, 'TaskRegistry'),
    'liveRoutes': ('trial', 'trajectory:login::tests::routes', 32, 'Trajectory'),
    'coordinatorDecisions': ('trial', 'trajectory:coordinator::decisions', 32, 'Trajectory'),
    'trajectoryEvidence': ('trial', 'trajectory:evidence::tests::receipt', 9, 'Trajectory'),
    'releaseGate': ('candidate', 'python:release_evidence', 21, 'Release'),
    'installPlan': ('installed', 'python:install_probe', 4, 'BuildReuse'),
}
SIGIL = 'benchmarks/sigil/'
SHELL = 'verification/check.sh'
POOL = 'verification/evidence.py'
FIXTURE = SIGIL + 'cases.json'
RELEASE = 'verification/release_evidence.py'
FULL = 'benchmarks/sigil_full.rs'
REPLAY = 'benchmarks/sigil_replay.rs'
TOOLS = SIGIL + 'tools.rs'
TRAJECTORY = 'benchmarks/trajectory.rs'
# Only these explicit files are read; input tables never supply file paths.
COMMON = [POOL, 'Cargo.toml', 'verification/CheckSigil.lean', 'benchmarks/fixture_pool.rs',
          'verification/Coder/Sigil/Full.lean', 'scripts/dist.py', 'scripts/release_gate.py',
          'scripts/verify_release.py', 'deny.toml', 'Makefile', 'verification/install_probe.py',
          RELEASE, TRAJECTORY, FULL, REPLAY, FIXTURE, TOOLS,
          SIGIL+'manual.rs', SIGIL+'lease.rs', 'benchmarks/tasks/registry.rs']
COMMON += ['benchmarks/trajectory/'+m+'.rs' for m in ('evidence','login','coordinator')]
COMMON += [SIGIL+n+'.sgl' for n in ('coder','echo','bounded-loop','retry','invalid/missing-port',
           'invalid/stale','invalid/overlap','invalid/gap','invalid/cycle','invalid/recursive')]
COMMON += sorted({'verification/Coder/'+o[3]+'.lean' for o in OWNERS.values()})
# Review-only hashes; --summary never updates them.
PINS = {
    "Cargo.toml": "8d38f8aac0bf53bc1762c2e58d4a7a28fede84c516a07b41fa29eb18347b20c7",
    "Makefile": "4aa41b05b2e971630fc8f958a2a25512a2e7caf14ebf7483a50c3b88e399c10d",
    "benchmarks/fixture_pool.rs": "a9b3b740fce332e309738ab1d9ac8f7e943eb6de49c5b601a03269fd424ff1a2",
    "benchmarks/sigil/bounded-loop.sgl": "0b94a48ceca0c1771a49cbf349dafe0d8ccb34c980f0e012b97d59a0f8489dd6",
    "benchmarks/sigil/cases.json": "c0ce31d794e968a820c941fed96b3fa461a05b0bab6be87d330d11926c2499a2",
    "benchmarks/sigil/coder.sgl": "784672e17ee79902d5e4301810698b7fdc01a54714b2275c6db0aa1f7ef11e2c",
    "benchmarks/sigil/echo.sgl": "ec9bbcd5580a5454088b4733e018ad7d1b3d7e79006ee6abee17cf0842a34d67",
    "benchmarks/sigil/invalid/cycle.sgl": "e6d47255316d10edda6db8d6395d92004e5cd4c177944d46206ee40d20d06e08",
    "benchmarks/sigil/invalid/gap.sgl": "2afc53cce162125b1a1fa1e3657a5c3ff54d9d83ad75d3c9ba87ab69ced81204",
    "benchmarks/sigil/invalid/missing-port.sgl": "0b8192ea9f38b1cbfbd745651cc54962dc100ac11d374601c90e97a1eb43631c",
    "benchmarks/sigil/invalid/overlap.sgl": "369f9feb441c8e755e5900c6714ea1309d7437465eab7a4f548efd4c21531e48",
    "benchmarks/sigil/invalid/recursive.sgl": "4108762ebb503631d3abf695e0e2f6da6aed032e9ea12a43b3cf86b890b644d2",
    "benchmarks/sigil/invalid/stale.sgl": "c98f2e23e894d6c98a6cf18b0b6e60eaa171bcc0173d3c52a5a9bd1d9aa65327",
    "benchmarks/sigil/lease.rs": "32e7969aacd7da9ce11ce3e6e6ac17da5e5f4110e409bc956b3ac4cbe2974b12",
    "benchmarks/sigil/manual.rs": "a1ddaab5d6766fcbe831e26f36d3a39975b386f5de45178cce98b7b42fc1ec3a",
    "benchmarks/sigil/retry.sgl": "bbe2a72b21267eec2661766bf89b12857b83468d20b5b8c0abf217852a90f5eb",
    "benchmarks/sigil/tools.rs": "c55965eee5de7f3776063dbdac866ed952b3dfab5ec13598c0620534b330d134",
    "benchmarks/sigil_full.rs": "cc801a5e4a1dfc8341d6c8e0eded932a162bcaf6845330ff3310b96ef09e56b0",
    "benchmarks/sigil_replay.rs": "0f8ba0dabc48fccb1acb8e59a02ccf7ca7fc70d9c6774a6cb77c6ae41cb12fce",
    "benchmarks/tasks/registry.rs": "c2712748b26e999c55c303b32748fc5e1c91fb0306c5eef50fed7266625df99f",
    "benchmarks/trajectory.rs": "6c76c8f13f510f05e1d7882e84b41a5e13db1fac42082a67790b3a87dbd6a7d3",
    "benchmarks/trajectory/coordinator.rs": "6ada3b0791ace52fb5abbd5952853d08fc27d6ee5027625f3618db1a3f374b45",
    "benchmarks/trajectory/evidence.rs": "0ef145d4024d56dcb965ff7527fbe8cd49a61222d3dc41f191081899688725b0",
    "benchmarks/trajectory/login.rs": "0b7c8ebfe9db7eb570c28c3906ad8124d5f362e14f03da31527c7a4f8b379c2c",
    "coordinatorDecisions": "6f83a0da9bde91963b1b0953f80864870734901eb8c4bdf727d500d657330e5e",
    "deny.toml": "783efa60bd8fb6cf90e37898eddde3367851e5aeb282eed3c0d62e2f7ba72fe0",
    "installPlan": "263bdccb2a8c6fcf38c8b993c028a98e5a2412ab08b74bfa0a412f575f867736",
    "liveRoutes": "54255b887f83b536d459daae61aa0f1ef53d5300f4a99c2b42a98bdfb7ece09c",
    "releaseGate": "fc513715da6258b0438685e42aa09828623320a51ca5642c52fe6aaa71a177cb",
    "scripts/dist.py": "db317343e198e859357c583a701b5729c4bc9698f807f3b93f88449d73a8ee8a",
    "scripts/release_gate.py": "0ff945c09fd5a875b3e52c66c8d49f32dc96e6318dec0c542774437b4113f96d",
    "scripts/verify_release.py": "9e0f691000183cfc9b2de4770a45da860ceb4c573c018ec2d9e3efc4b0ee627e",
    "shell-links": "dcf55c00e9a77ad348d977547b6693dbe1844f5a5c576ed6ae17e22dd7aff6ec",
    "sigilLease": "b4002bbb998487864fa9d77d705fdc69dab5985ddc623ea9d01b41802c5d685f",
    "sigilLoopback": "21ac56fe79cf43cca3387d0e7b8d4fa77fb2f63ec980fb43c4ed2e429bdc0acb",
    "sigilManual": "94d18358da15381d8daf5c4e06b39951e913c45519a91f832cd3e2e1ab30d6f3",
    "sigilReplay": "d280f4830bfa61cea7db45479ce9c62e7efc93191682890d96caaabf4ab1a257",
    "sigilTools": "dfb81143babebd61391e768c2b47de9e3e3bba76f7b5b22aef418d43bea6ef09",
    "taskAdmission": "09d69649718de85e455249d520ca8e91912b639e6e8613d1775a1bdbe72351b2",
    "trajectoryEvidence": "e24d3d7457f2e66782b9c087fcec0ca0c154570f576d59706bae7214f04e7eb2",
    "verification/CheckSigil.lean": "d92e4c9987506ab3a60db0d461658866915f898738cee7c3fa300600c95fd869",
    "verification/Coder/BuildReuse.lean": "0de97d7d6ce092434681259d912537c7b5f424769d75f48145306f81b3e7955f",
    "verification/Coder/Release.lean": "3d5904b41819c33013d9d0af630d30ccbeedc5f37900156cf92c374a48cfcc8e",
    "verification/Coder/Sigil/Full.lean": "b50c5ae5f884f7dec162504ff35a36df0b37dd2b4cc71417182eac2cbfab6d36",
    "verification/Coder/Sigil/Lease.lean": "956eae76a6a38e7ee59b31ecbbbcbc5ecd9d1a97b4b2320d8828414a19ac61c8",
    "verification/Coder/Sigil/Loopback.lean": "5ce21a0a4b4fd53916edc18ed1f02ae9b6fe2ec24156f47101f06da4085ca30f",
    "verification/Coder/Sigil/Manual.lean": "3d4b2af735235174bfcea149be476a0b8bdd0dbac3150d6804634d04df31568f",
    "verification/Coder/Sigil/Replay.lean": "72de1e5c53627831a1a06c331a6177ac62a6de7e163d2cf9a97bec165a92914d",
    "verification/Coder/Sigil/Tools.lean": "497d458084a4cdd4dbe691522b56a9ee2b49d5ccb1390785266e8f66e453bad7",
    "verification/Coder/TaskRegistry.lean": "6922ea5356316ce6d23047c34043f94a1b98aaf64e6aec05ab69b3bfb99ea4c0",
    "verification/Coder/Trajectory.lean": "2f08c5911f25fe28a2433a2c204df2ed3d6b13ca18f130dadff1a0a7cc051a43",
    "verification/check.sh": "c1b04a6c61a17e4a310c73e3fc7e3733f1ebc5199db6dd11a4c52a29d4bee3dd",
    "verification/evidence.py": "1499c2a3672b48e0791568ac7a82eaeb31ed466daa14f4814a408927393ca4f2",
    "verification/install_probe.py": "fcaec79b87fdbdd7afac3b52cb28424a1e15ccdf58ac4b9afd0874b737cbc905",
    "verification/release_evidence.py": "13453b22d8c8c880958bb6716a90bea5884bbca9d8c6eed6adcd1dc265099659"
}


def need(ok, why):
    if not ok:
        raise ValueError(why)


def read(path):
    path = Path(path)
    need(not path.is_symlink() and path.is_file(), f'missing or unsafe: {path}')
    return path.read_bytes().decode('utf-8')


def table(text, header, name):
    lines = text.splitlines()
    need(lines and lines[0].split('\t') == header, 'schema '+name)
    result = []
    for line in lines[1:]:
        cells = line.split('\t')
        need(len(cells) == len(header), 'width '+name)
        result.append(dict(zip(header, cells)))
    return result


def inventory(index):
    wanted = {'Coder.'+r for r in OWNERS}
    modules = {'Coder/'+o[3]+'.lean' for o in OWNERS.values()}
    result = {}
    for row in table(index, 'level domain role declaration source attribution features'.split(), 'index'):
        key = row['declaration']
        if key in wanted or row['source'].partition(':')[0] in modules:
            need(key not in result, 'duplicate indexed declaration '+key)
            result[key] = row
    return result


def digest(text):
    return sha256(text.encode()).hexdigest()


def shell_links(sh):
    # Pin the actual capture/registration and comparison paths, not unrelated core mutations.
    lines = sh.splitlines()
    relevant = []
    registered = []
    controls = Counter()
    for line in lines:
        if line.endswith(' >> "$dir/observations"'):
            lhs = line.split(' >> ')[0]
            if lhs.startswith('echo '):
                names = lhs.split()[1:]
            elif lhs.startswith("printf '%s\\n' "):
                names = lhs.split()[2:]
            else:
                continue  # unrelated viewer loop
            selected = [n for n in names if n in OWNERS]
            if selected:
                registered.extend(selected)
                relevant.append(line)
        if line.startswith('reject_changed_observation '):
            key = line.split()[1]
            if key in OWNERS:
                controls[key] += 1
                relevant.append(line)
    for key in OWNERS:
        need(registered.count(key) == 1, 'registration '+key)
        need(controls[key] > 0, 'missing mutation control '+key)
    start = lines.index('while IFS= read -r name; do')
    end = lines.index('done < "$dir/observations"', start)
    replay = '\n'.join(lines[start:end+1])
    need('file="$dir/$name.json"' in replay and 'theorem %sAgrees : Coder.%s = %s := by decide' in replay
         and 'audit [``%sAgrees]' in replay and '"$name" "$name" "$(cat "$file")" "$name"' in replay,
         'missing replay equality')
    need(sh.count('python3 -B verification/evidence.py "$dir"') == 1, 'collector invocation')
    need('export CODER_TEST_RECEIPTS="$dir"' in lines and 'cd verification' in lines, 'capture environment')
    # Commands and their ordering, including the check/build and actual Lean replay.
    capture = lines[lines.index('# The release checker consumes Python 3.11+ and OpenSSH, not Cargo. Keep its'):lines.index('printf \'%s\\n\' scopeReplay scopeStream scopeProducer scopeDispatch scopeEdges >> "$dir/observations"')]
    return '\n'.join(capture + relevant + lines[start:end+4])


def producer_plan(sources):
    # Read literals only. Pin collector code as well as all output names and their order.
    tree = ast.parse(sources[POOL])
    plan = next(f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == 'plan')
    assignments = {s.targets[0].id:s.value for s in plan.body if isinstance(s, ast.Assign)}
    flags = ast.literal_eval(assignments['sigil'])
    need(len(flags) == 17 and len(set(flags.values())) == 17, 'Sigil companion inventory')
    output = {v:f'--{k}-observations $stage/sigilFull/{v}.json' for k,v in flags.items()}
    owners = [ast.literal_eval(n.args[0]) for n in ast.walk(plan) if isinstance(n, ast.Call)
              and isinstance(n.func, ast.Name) and n.func.id == 'Producer']
    for p in ('sigilFull','sigilReplay'):
        need(owners.count(p) == 1, 'pool producer '+p)
    need('tuple(full), tuple(sigil.values())' in sources[POOL] and
         "full.extend([f'--{flag}-observations', stage / 'sigilFull' / f'{name}.json'])" in sources[POOL]
         and 'os.link(path, root / path.name)' in sources[POOL], 'pool publication')
    return output


def scenario_checks(sources):
    cases = json.loads(sources[FIXTURE])
    need([r['expect']['exit'] for r in cases['execute']] == ['success','success','ActivationLimit','SG301',
         'EmptyReply','success','TurnLimit','EmptyReply','success'], 'offline executions')
    need([r['code'] for r in cases['reject']] == ['SG101','SG103','SG201','SG202','SG203','SG204'],
         'offline rejections')
    need(sum(r['file']=='retry.sgl' and r.get('grants')==['model'] for r in cases['execute']) == 5,
         'script inventory')
    faults = [ast.literal_eval(n.iter) for n in ast.walk(ast.parse(sources[RELEASE]))
              if isinstance(n,ast.For) and isinstance(n.target,ast.Name) and n.target.id=='fault']
    need(faults == [tuple('ok mutable unsigned cancel published missing checksum extra private mac linux absent notes replace team-reviewed team unknown no-pr unresolved relaxed wrong-app'.split())], 'release fault inventory')
    need('gate.check_approval(manifest' in sources[RELEASE] and 'gate.check_draft(args)' in sources[RELEASE], 'approval linkage')
    cases = sources[TOOLS].split('const CASES:')[1].split('];')[0]
    need(re.findall(r'"([\w-]+)"',cases) == 'ordered cutoff partial invalid duplicate reused limit denied crash prefix cancel write-failure'.split(), 'ordered tool cases')
    for example in ('sigil_replay','sigil_full','trajectory'):
        need(f'name = "{example}"\npath = "benchmarks/{example}.rs"' in sources['Cargo.toml'], 'example '+example)


def writer(row, sources, outputs):
    label, owner = row['receipt'], row['producer']
    command, channel = row['command'], row['capture']
    sh = sources[SHELL].splitlines()
    if owner == 'sigilReplay':
        need(command == '$debug/examples/sigil_replay $debug/coder $stage/sigilReplay/sigilGraph.json $stage/sigilReplay/sigilFrames.json'
             and channel == 'stdout' and 'serde_json::to_string(&rows)' in sources[REPLAY], 'replay producer')
    elif owner == 'sigilFull':
        need(command == '$debug/examples/sigil_full --coder $debug/coder --program benchmarks/sigil/coder.sgl [--parallel-comparisons] $outputs'
             and channel == outputs.get(label), 'companion flag '+label)
        flag = channel.split('-observations ')[0][2:]
        token = 'args.'+flag+'_observations'
        need(token in sources[FULL] and f'{flag}_observations: Option<PathBuf>' in sources[FULL], 'missing writer '+label)
    elif owner.startswith('trajectory:'):
        test = owner.partition(':')[2].split('::')
        path = row['sources'].split(':')[0]
        need(channel == 'CODER_TEST_RECEIPTS' and sh.count('(cd .. && '+command+')') == 1,
             'example command '+label)
        need(f'#[path = "{path.removeprefix("benchmarks/")}"]\nmod {test[0]};' in sources[TRAJECTORY], 'example module '+label)
        text = sources[path]
        hit = re.search(r'(?m)^([ ]*)#\[test\]\n\1fn '+test[-1]+r'\(\) -> Result<\(\)> \{',text)
        need(hit is not None, 'example test '+label)
        body = text[hit.end():].split('\n'+hit[1]+'}',1)[0]
        need('var_os("CODER_TEST_RECEIPTS")' in body and body.count('join("'+label+'.json")') == 1,
             'example output '+label)
    else:
        cmd = '(cd .. && '+command+')' if label == 'releaseGate' else command.removeprefix('cd verification && ')
        need(channel == 'stdout' and sh.count(cmd+' > "$dir/'+label+'.json"') == 1, 'python command '+label)


def validate(lines, sources, index, resources, core, summary=False):
    records = table(lines, HEADER, 'external')
    labels = [r['receipt'] for r in records]
    need(len(set(labels))==len(labels), 'duplicate receipt')
    need(set(labels)==set(OWNERS), 'receipt inventory')
    need(len({r['edge'] for r in records}) == len(records), 'duplicate edge')
    captures = {n for l in core.splitlines() if not l.startswith('#') for n in l.split()[2:]}
    need(not captures.intersection(labels), 'core collision')
    need(all(resources.count(k)==1 for k,_,_,_ in OWNERS.values()), 'resource inventory')
    selected = shell_links(sources[SHELL])
    outputs = producer_plan(sources)
    scenario_checks(sources)
    hashes = {p:digest(sources[p]) for p in COMMON}
    hashes['shell-links'] = digest(selected)
    hashes[SHELL] = digest(sources[SHELL])
    for row in records:
        label = row['receipt']
        resource,owner,count,module = OWNERS[label]
        need(all(v.strip()==v and v not in ('','-','?','*') for v in row.values()), 'empty field '+label)
        need(row['resource']==resource and row['producer']==owner,'owner '+label)
        need(row['cases']==str(count),'case count '+label)
        need(row['prediction']=='Coder.'+label,'prediction '+label)
        writer(row,sources,outputs)
        for ref in row['sources'].split(';'):
            filename,_,spans = ref.partition(':')
            need(filename in COMMON, 'source '+label)
            if spans:
                for part in spans.split(','):
                    start,end = map(int,part.split('-'))
                    need(1<=start<=end<=len(sources[filename].splitlines()),'span '+label)
        bindings = []
        for kind,key in [('definition',row['prediction'])]+[('theorem','Coder.'+t) for t in row['lean'].split(';')]:
            hit = index.get(key)
            need(hit is not None and hit['role']==kind,'indexed '+kind+' '+key)
            path,_,number = hit['source'].rpartition(':')
            need(path=='Coder/'+module+'.lean' and number.isdecimal(), 'index source '+key)
            code = sources['verification/'+path].splitlines()
            name = key if kind=='definition' else key.split('.')[-1]
            need(0<int(number)<=len(code) and re.search(r'\b(?:def|theorem) '+re.escape(name)+r'\b',code[int(number)-1]), 'declaration line '+key)
            bindings.append('\t'.join(hit.values()))
        hashes[label] = digest('\n'.join(['\t'.join(row.values()),*bindings]))
    if not summary:
        changed = sorted(k for k in set(hashes)|set(PINS) if hashes.get(k)!=PINS.get(k))
        need(not changed, 'review drift: '+', '.join(changed))
    return hashes


def receipt_shape(label, raw):
    need(re.fullmatch(r'[\[\]0-9,]+\n?', raw), 'invalid receipt '+label)
    data = json.loads(raw)
    need(isinstance(data,list) and len(data)==OWNERS[label][2], 'observation count '+label)
    if label=='releaseGate':
        need(all(type(v) is int and v in (0,1) for v in data), 'gate flags')
        return
    widths = dict(sigilLease=7, sigilManual=5, taskAdmission=5, liveRoutes=6,
                  trajectoryEvidence=4, coordinatorDecisions=6, installPlan=3)
    for row in data:
        need(isinstance(row,list) and row and all(type(v) is int and v>=0 for v in row)
             and len(row)==widths.get(label,len(row)), 'invalid vector '+label)
    if label in ('taskAdmission','liveRoutes'):
        need(len({tuple(row[:-1]) for row in data})==32, 'missing flag combination '+label)


def probes(base):
    text,src,idx,resources,core=base
    trials=[]
    def edit(label,column,value,reason):
        rows=text.splitlines()
        i=next(i for i,s in enumerate(rows) if s.split('\t')[HEADER.index('receipt')]==label)
        if column=='drop': del rows[i]
        else:
            cells=rows[i].split('\t');cells[HEADER.index(column)]=value;rows[i]='\t'.join(cells)
        trials.append((reason, ('\n'.join(rows), *base[1:])))
    edit('sigilLease','drop','','receipt inventory')
    edit('sigilReplay','receipt','sigilLoopback','duplicate receipt')
    edit('sigilManual','producer','sigilReplay','owner sigilManual')
    edit('sigilLease','resource','offline','owner sigilLease')
    edit('sigilTools','capture','--repair-observations $stage/sigilFull/sigilRepair.json','companion flag')
    edit('taskAdmission','command','trajectory tasks validate','example command')
    edit('releaseGate','prediction','Coder.installPlan','prediction')
    edit('sigilReplay','lean','SigilReplay.executions','indexed theorem')
    edit('sigilLease','lean','SigilLease.settle_once','review drift: sigilLease')
    edit('liveRoutes','cases','31','case count')
    edit('installPlan','gap','runtime installation certified','review drift: installPlan')
    def mutate(path,before,after,reason):
        need(before in src[path], 'stale probe '+path)
        trials.append((reason,(text,{**src,path:src[path].replace(before,after,1)},*base[2:])))
    mutate(SHELL,'echo releaseGate >>','echo wrong >>','registration releaseGate')
    mutate(SHELL,'Coder.%s = %s := by decide','True := by trivial','missing replay equality')
    mutate(RELEASE,'        "notes",\n','','release fault inventory')
    mutate(TOOLS,'    "denied",\n','','ordered tool cases')
    mutate('benchmarks/trajectory/login.rs','liveRoutes.json','taskAdmission.json','example output')
    mutate('benchmarks/tasks/registry.rs','for bits in 0..8 {','for bits in 0..7 {','review drift: benchmarks/tasks/registry.rs')
    mutate('verification/install_probe.py','"make", "-n"','"make", "-q"','review drift: verification/install_probe.py')
    cases=json.loads(src[FIXTURE]);cases['reject'].pop()
    trials.append(('offline rejections',(text,{**src,FIXTURE:json.dumps(cases)},*base[2:])))
    trials.append(('core collision',(*base[:-1],core+'\ncore unrelated::test sigilLease\n')))
    partial=idx.copy();del partial['Coder.Release.stale']
    trials.append(('indexed theorem Coder.Release.stale',(text,src,partial,resources,core)))
    for why,args in trials:
        try: validate(*args)
        except ValueError as e: need(str(e).startswith(why), f'{why}: wrong rejection {e}')
        else: raise ValueError('accepted mutation: '+why)
    try: receipt_shape('sigilLease','[]')
    except ValueError as e: need(str(e)=='observation count sigilLease','wrong missing case diagnostic')
    else: raise ValueError('accepted empty observation')
    validate(*base)
    print(f'{len(trials)+1} in-memory mutations rejected as intended; original rechecked')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table',type=Path,default=TABLE)
    parser.add_argument('--indexes',type=Path,default=Path('target/verification'))
    parser.add_argument('--receipts',type=Path,help='Optional existing implementation run: presence and shape only')
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--probe',action='store_true')
    group.add_argument('--summary',action='store_true',help='Print candidate digests for review instead of comparing pins')
    args=parser.parse_args()
    src={p:read(p) for p in COMMON+[SHELL]}
    idx=inventory(read(args.indexes/'proof-index.tsv'))
    resources=[s.partition('\t')[0] for s in read('verification/coverage/resources.tsv').splitlines()[1:]]
    base=(read(args.table),src,idx,resources,read('verification/rust-tests.txt'))
    hashes=validate(*base,summary=args.summary)
    if args.summary:
        print('Candidate digests only; not validated against reviewed pins')
        print(json.dumps(hashes,sort_keys=True,indent=2)); return
    print(f'external-v1: {len(OWNERS)} scoped bindings, {len(hashes)} reviewed pins; source/index only')
    if args.receipts:
        registered=read(args.receipts/'observations').splitlines()
        for label in OWNERS:
            need(registered.count(label)==1, 'run registration '+label)
            receipt_shape(label,read(args.receipts/(label+'.json')))
        print('Receipt shapes checked; no content equality or freshness claim')
    if args.probe: probes(base)


if __name__=='__main__':
    try: main()
    except (OSError, ValueError, KeyError, SyntaxError, StopIteration, IndexError, TypeError) as error:
        sys.exit('external: '+str(error))
