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
    'harborLocal': ('harbor', 'python:harbor_local:offline', 49, 'System/Adapter'),
    'harborLocalLoopback': ('harbor', 'python:harbor_local:loopback', 48, 'System/Adapter'),
    'installedLocal': ('installed', 'python:installed_local', 14, 'System/Installed'),
    'trialCustody': ('trial', 'trajectory:coordinator::matched_drill', 9, 'System/Trial'),
    'sigilReplay': ('offline', 'sigilReplay', 15, 'Sigil/Replay'),
    'sigilLoopback': ('fixture', 'sigilFull', 13, 'Sigil/Loopback'),
    'sigilLease': ('fixture', 'sigilFull', 1, 'Sigil/Lease'),
    'sigilManual': ('fixture', 'sigilFull', 2, 'Sigil/Manual'),
    'sigilTools': ('fixture', 'sigilFull', 12, 'Sigil/Tools'),
    'taskAdmission': ('trial', 'trajectory:registry::tests::admission_receipt', 32, 'TaskRegistry'),
    'liveRoutes': ('trial', 'trajectory:login::tests::routes', 32, 'Trajectory'),
    'coordinatorDecisions': ('trial', 'trajectory:coordinator::decisions', 32, 'Trajectory'),
    'trajectoryEvidence': ('trial', 'trajectory:evidence::tests::receipt', 9, 'Trajectory'),
    'releaseGate': ('candidate', 'python:release_evidence', 28, 'Release'),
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
COMMON = ['verification/harbor_local.py', 'verification/installed_local.py', 'coder_harbor.py',
          'tests/harbor_adapter.py', 'src/prompt.md', 'src/maintenance.rs', 'src/main.rs',
          'src/auth.rs', 'src/session/task.rs', 'src/invocation.rs', POOL, 'Cargo.toml', 'verification/CheckSigil.lean', 'benchmarks/fixture_pool.rs',
          'verification/Coder/Sigil/Full.lean', 'scripts/dist.py', 'scripts/release_gate.py',
          'scripts/verify_release.py', 'deny.toml', 'Makefile', 'verification/install_probe.py',
          RELEASE, TRAJECTORY, FULL, REPLAY, FIXTURE, TOOLS,
          SIGIL+'manual.rs', SIGIL+'lease.rs', 'benchmarks/tasks/registry.rs',
          'benchmarks/tasks/registry.toml', 'benchmarks/tasks/driver.rs',
          'benchmarks/tasks/001-usage-repair/task.rs']
COMMON += ['benchmarks/trajectory/'+m+'.rs' for m in ('evidence','login','coordinator','experiment','observe')]
COMMON += [SIGIL+n+'.sgl' for n in ('coder','echo','bounded-loop','retry','invalid/missing-port',
           'invalid/stale','invalid/overlap','invalid/gap','invalid/cycle','invalid/recursive')]
COMMON += sorted({'verification/Coder/'+o[3]+'.lean' for o in OWNERS.values()})
# Review-only hashes; --summary never updates them.
PINS = {
    "Cargo.toml": "1fa96b67376e2c08c95ac17e0cc4f30f4a77fdae0f7b6b440f4fb474c70d86fc",
    "Makefile": "5e2d63d8316ac07e903e233cad9ca9f0a44c2b492b9b23afa9cb9ebe93e18621",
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
    "benchmarks/sigil_full.rs": "dbf5dc323269edc3e28fa124ce63ea1831bd2378351c53233d8de8d9964ab0b4",
    "benchmarks/sigil_replay.rs": "0f8ba0dabc48fccb1acb8e59a02ccf7ca7fc70d9c6774a6cb77c6ae41cb12fce",
    "benchmarks/tasks/001-usage-repair/task.rs": "835d6c062f1840abac3511be34a6dcfb9a6530f05dc2b0ce3017bfdaf82b07ed",
    "benchmarks/tasks/driver.rs": "6722e5223251a9b139b81ca525ee207448e24728930935e3815db26e3abeb223",
    "benchmarks/tasks/registry.rs": "c2712748b26e999c55c303b32748fc5e1c91fb0306c5eef50fed7266625df99f",
    "benchmarks/tasks/registry.toml": "cf71a6c3a4e34bdc8e8ff96f737b7ae89a9a50085bef8effc57d1d6af7a03153",
    "benchmarks/trajectory.rs": "6c76c8f13f510f05e1d7882e84b41a5e13db1fac42082a67790b3a87dbd6a7d3",
    "benchmarks/trajectory/coordinator.rs": "24aea060b3161ce162612f35558c493494545ecbbe19a4bc32a13437c7f0b645",
    "benchmarks/trajectory/evidence.rs": "0ef145d4024d56dcb965ff7527fbe8cd49a61222d3dc41f191081899688725b0",
    "benchmarks/trajectory/experiment.rs": "7be6b4c2b4ae033bf974bcd0356eb2896eaf5c6a06bfcdae7b1e8ebfd22029d4",
    "benchmarks/trajectory/login.rs": "0b7c8ebfe9db7eb570c28c3906ad8124d5f362e14f03da31527c7a4f8b379c2c",
    "benchmarks/trajectory/observe.rs": "9e43d425b7dddd0e507cbe2fb88cf1e677cf70cd872a9532a4a0a49133645f0c",
    "coder_harbor.py": "4d3fef9ec860f40a9425310137d21c296f2c3282ae99c612d172e3db5c93509f",
    "coordinatorDecisions": "be7a46844af7e1b29c26dd22838419749b8b65699f2820c585584d6369fa8243",
    "deny.toml": "4706a431bdb458602e1f2c491fa178329351b7258019836175cea62d5a5054a3",
    "harborLocal": "0a88d30e59ca800d1b631686bb1a8939464d8ee0b794d55136e6b1ea1e5732f6",
    "harborLocalLoopback": "27160e46326851c5f6fff9b33de4c1839588fec0cbdb374203c51d02bda67a59",
    "installPlan": "8d16b9533c3bd62db08196e691267cfd5f2bb119972aaec4c5959463a6d8d7ab",
    "installedLocal": "bcf1fe136828ef996fe1d6c447ddbf41a3d5258ca076475bfc8bd50c660972f9",
    "liveRoutes": "a8c66d770c56ad4c330ec964c34e940090ddd41945ecced021fa537f42840dd5",
    "releaseGate": "e4964c848fa4a5a053923e1791c6e5e0248d779e9697d31c0e404ab76e4b454e",
    "scripts/dist.py": "1e9a58cf344eb739596c87c89cde6dea23c3cc6972be692c658ffc749753ffd6",
    "scripts/release_gate.py": "0a930dab4b1ad248f98cc1649f1f3e381e1d39a798de66e808e75aaa001d30a1",
    "scripts/verify_release.py": "d70c4bd3e0306a1c5c919623369c5e9d0e62763db781c0d45c7ed494aae23602",
    "shell-links": "b0c87767198ed5fd86f72fe4414de632bc0821b5d47585f6a774662ab4010be3",
    "sigilLease": "87133d2eff2d8ed1de35ae767c2c14ad65a6918385e14461dedec806260f0600",
    "sigilLoopback": "3e2cd557ebf3eff753ff19710001861674f08920d56ce8dacd275b73dfc752cd",
    "sigilManual": "d44306feb4d41edc0c6ab7b742d6463932b1aa96d60bde68e8794b4aa78e0fb1",
    "sigilReplay": "fc6c73b55138c2e4682894bf0ea821382afd7a83db56804964d5bf3416550ec1",
    "sigilTools": "ecdb3914eea386bc167b1066b1fb3936d01e4dd8286a8c679b37e1bd6883f193",
    "src/auth.rs": "0c453573d01e491bfbe59ca506b807c76f2e811a73cf8b449e977696661b2233",
    "src/invocation.rs": "20fddc15cb6abfc9a622ecde722d3ba42d6f2eab46fd2dfd7d5a610cd2f3bc73",
    "src/main.rs": "8f416cd10cc7313dd5c67347a9b2e9dda98f3de03bebf6223c00027846da2dc2",
    "src/maintenance.rs": "1ee7ec67bdb9b1ae97bdea543ad510d668066ed6039180557f18b28b74d67654",
    "src/prompt.md": "aea7a9a804c2c1fa32fc42b90b36dd4cc49cc320afddf1f8ea624766e010802c",
    "src/session/task.rs": "998a8225ac228e2ad3b85cd99adbf76f3910250b186600745ceee0bf6826335f",
    "taskAdmission": "8b057ee600eb6766f38bcb26cae14c3cb8e7eb1d6cd6df41eca48cac027ac945",
    "tests/harbor_adapter.py": "39471fd8445858605e3532590e15753228b24640684361be8b40fa71451461c0",
    "trajectoryEvidence": "c2d2cef2c6192512be37edaf7e6fcf8db3d7a1e9bfe58e3332c5322f1c6335c9",
    "trialCustody": "367d4ae3f313d59942bad5f0db63892dbb414655ea63c552a894e79aa35e1dde",
    "verification/CheckSigil.lean": "d92e4c9987506ab3a60db0d461658866915f898738cee7c3fa300600c95fd869",
    "verification/Coder/BuildReuse.lean": "49f428b5754dda8f332c32fb465cd444a6472280695506b0279203a4a28dcdae",
    "verification/Coder/Release.lean": "6b7bb397c1adc8488e53c5d9bdf7343fdedd3abc957ad212301994ca54fb72fc",
    "verification/Coder/Sigil/Full.lean": "1a576375083864df90127dbdafdccd40ed842df62d0671168f95aa8439aaf0ce",
    "verification/Coder/Sigil/Lease.lean": "48a7abee88c80f437ca79121d188c512124773c981657e73c5e6f6367885a7e1",
    "verification/Coder/Sigil/Loopback.lean": "998c95532b457a9e4cb1b81c2ac18c4619d17840ab84a9104c7143038b901be9",
    "verification/Coder/Sigil/Manual.lean": "64535d97e6af99de300f3f840266b1b1c4a26587234cfe13ea787cdcfdf83ecf",
    "verification/Coder/Sigil/Replay.lean": "f7a33d25a490d3916e9ab29e0251b7ad428d914d2475d96c2986b40cbbbbf133",
    "verification/Coder/Sigil/Tools.lean": "82be9a19c4e4f60273561a90e1fb751d05c5168cd8ae187c5474df406bd97056",
    "verification/Coder/System/Adapter.lean": "fef62d04bc673d0d6b6f3ecd9961f349e1691a860e107e8d0526609f71327f25",
    "verification/Coder/System/Installed.lean": "047b710ccb9185a62568947b07cce976641a7ffff1ff3fc93585e4c96aa13eb4",
    "verification/Coder/System/Trial.lean": "9934efdbdc34f49eed56f13c2789f5750d5d3afaa0b53214658107dbf5cbe25f",
    "verification/Coder/TaskRegistry.lean": "7b6013803640c5b37200ac993729e68c077efa285fd0039d81d76c9b463371a3",
    "verification/Coder/Trajectory.lean": "ab07f3c11bf942f807344a94d8e55b3224f5ce0c3f6863249ec4c138fb6c3bb5",
    "verification/check.sh": "591864d119735293c84a60415e8dfb4654055fb3edf5949c5839a6ea174c4583",
    "verification/evidence.py": "1499c2a3672b48e0791568ac7a82eaeb31ed466daa14f4814a408927393ca4f2",
    "verification/harbor_local.py": "81e2bc7884e912bd53a86c6e4abb8d4e299fd2533bc9b022df01708efa9d9bc5",
    "verification/install_probe.py": "fcaec79b87fdbdd7afac3b52cb28424a1e15ccdf58ac4b9afd0874b737cbc905",
    "verification/installed_local.py": "d2e5e0b2ee0f9abc0293d86faf207200b2339d99e5f31ce471ff227288cbd9a9",
    "verification/release_evidence.py": "0c6039be460c371f34dbb50ec75b8e92e3bf2b48452736657016b985e3f152b3"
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
    after_replay = lines.index('cat "$dir/replay.log"', end)
    return '\n'.join(capture + relevant + lines[start:after_replay])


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
    need(faults == [tuple('ok mutable unsigned cancel published missing checksum extra private mac linux absent notes replace team-reviewed team unknown no-pr unresolved relaxed wrong-app voice-missing voice-arch voice-mode voice-private helper-signature audio intel'.split())], 'release fault inventory')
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
    elif owner.startswith('python:harbor_local:'):
        mode = owner.split(':')[-1]
        output = f'"$dir/adapter-{mode}/{label}.json"'
        need(channel == output and sh.count('(cd .. && '+command+')') == 1 and
             f'harbor_local.py --{mode} ' in command and
             sh.count(f'ln {output} "$dir/{label}.json"') == 1, 'adapter command '+label)
        need(sources['verification/harbor_local.py'].count("'"+label+".json'") == 1,
             'adapter output '+label)
    elif owner == 'python:installed_local':
        need(channel == 'stdout' and sh.count('(cd .. && '+command+') > "$dir/installedLocal.json"') == 1,
             'installed command')
        need("['cargo', 'install', '--locked', '--offline', '--path', '.', '--debug'," in
             sources['verification/installed_local.py'], 'installed offline writer')
    elif owner.startswith('trajectory:'):
        test = owner.partition(':')[2].split('::')
        path = row['sources'].split(':')[0]
        need(channel == 'CODER_TEST_RECEIPTS' and sh.count('(cd .. && '+command+')') == 1,
             'example command '+label)
        need(f'#[path = "{path.removeprefix("benchmarks/")}"]\nmod {test[0]};' in sources[TRAJECTORY], 'example module '+label)
        text = sources[path]
        attributes = r'(?m)^([ ]*)#\[test\]\n\1'
        if label == 'trialCustody':
            need(command.endswith('--example trajectory -- --include-ignored'), 'ignored drill runner')
            attributes = (r'(?m)^()#\[cfg\(test\)\]\n#\[test\]\n'
                          r'#\[ignore = "requires Coder; covered by make benchmark and the conformance gate"\]\n')
        hit = re.search(attributes + 'fn '+test[-1]+r'\(\) -> Result<\(\)> \{',text)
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
    widths = dict(harborLocal=16, harborLocalLoopback=16, installedLocal=5,
                  sigilLease=7, sigilManual=5, taskAdmission=5, liveRoutes=6,
                  trajectoryEvidence=4, coordinatorDecisions=6, installPlan=3)
    for row in data:
        need(isinstance(row,list) and row and all(type(v) is int and v>=0 for v in row)
             and len(row)==widths.get(label,len(row)), 'invalid vector '+label)
    if label == 'trialCustody':
        need(list(map(len, data)) == [28]*8 + [15], 'trial receipt widths')
        need([r[0] for r in data] == [0,1,2,3]*2 + [4], 'trial policy order')
    if label.startswith('harborLocal'):
        points = {2:[1,2,3,4,5,6,11,12],4:[1,2,6,11,12]}
        cases = range(5) if label == 'harborLocal' else range(5,9)
        need([r[:2] for r in data] == [[k,i] for k in cases for i in points.get(k,range(1,13))],
             'adapter snapshot order')
    if label == 'installedLocal':
        need([r[0] for r in data] == list(range(14)), 'installed scenario order')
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
    edit('harborLocal','producer','python:harbor_local:loopback','owner harborLocal')
    edit('harborLocalLoopback','cases','49','case count')
    edit('installedLocal','producer','python:install_probe','owner installedLocal')
    edit('installPlan','strength','joint','review drift: installPlan')
    edit('trialCustody','producer','trajectory:coordinator::decisions','owner trialCustody')
    edit('trialCustody','strength','policy','review drift: trialCustody')
    edit('trialCustody','lean','Trajectory.paired','index source Coder.Trajectory.paired')
    # Challenge a coordinated edit of the command and its owner, not only a stale pin.
    without = lambda s: s.replace('--example trajectory -- --include-ignored', '--example trajectory')
    trials.append(('ignored drill runner', (without(text), {**src,SHELL:without(src[SHELL])}, *base[2:])))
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
    mutate(SHELL,'ln "$dir/adapter-loopback/', 'ln "$dir/adapter-offline/', 'adapter command harborLocalLoopback')
    mutate('verification/harbor_local.py', 'harborLocal.json', 'other.json', 'adapter output harborLocal')
    mutate('verification/installed_local.py', "'--offline', ", '', 'installed offline writer')
    mutate('coder_harbor.py', 'if self._environment is not environment:',
           'if self._environment != environment:', 'review drift: coder_harbor.py')
    mutate(RELEASE,'        "notes",\n','','release fault inventory')
    mutate('benchmarks/trajectory/coordinator.rs','trialCustody.json','wrong.json','example output trialCustody')
    mutate('benchmarks/trajectory/coordinator.rs','fn matched_drill()', 'fn unmatched_drill()', 'example test trialCustody')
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
