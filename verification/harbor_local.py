#!/usr/bin/env python3
"""Coordinator-only local Harbor *host doubles*, not Harbor or a Docker trial.
Run in a fresh isolated process on trusted sources. See coverage/external.md for limitations.
"""
import asyncio
from contextlib import contextmanager, redirect_stderr, redirect_stdout
from hashlib import file_digest
from http.server import HTTPServer
import json
import logging
import os
from pathlib import Path
import runpy
import shlex
import socket
import sys
import tempfile
import threading
import tomllib
from types import ModuleType, SimpleNamespace
import unittest


PINS = {
    'coder_harbor.py': '4d3fef9ec860f40a9425310137d21c296f2c3282ae99c612d172e3db5c93509f',
    'tests/harbor_adapter.py': '39471fd8445858605e3532590e15753228b24640684361be8b40fa71451461c0',
    'src/prompt.md': 'aea7a9a804c2c1fa32fc42b90b36dd4cc49cc320afddf1f8ea624766e010802c',
}
STATUS = ('done', 'stopped_max_turns', 'stopped_max_cost', 'error')
PHASE = 'prerequisites'


def require(ok):
    if not ok:
        raise AssertionError('local invariant')


def digest(path):
    require(path.is_file() and not path.is_symlink())
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


# Deliberately minimal protocol surfaces. No CLI, trial state or measurement logic here.
class BaseDouble:
    def __init__(self, logs_dir, model_name, logger, mcp_servers, skills_dir, *,
                 skip_model_parsing=False, extra_env=None):
        require(mcp_servers is None and skills_dir is None)
        self.logs_dir, self.model_name = logs_dir, model_name
        self.skip_model_parsing = skip_model_parsing
        self.logger = logger or logging.getLogger('local-double')
        self.extra_env = dict(extra_env or {})


class ContextDouble:
    def __init__(self):
        self.n_input_tokens = self.n_cache_tokens = self.n_output_tokens = None
        self.cost_usd = self.metadata = None

    def is_empty(self):
        return len(vars(self)) == 5 and all(v is None for v in vars(self).values())


def load_fixture(binary):
    require(not any(n == 'coder_harbor' or n.split('.')[0] == 'harbor' for n in sys.modules))
    # Process-private import slots only; never install, replace an imported host or publish a version.
    for name in ('harbor', 'harbor.agents', 'harbor.agents.base', 'harbor.agents.capabilities',
                 'harbor.environments', 'harbor.environments.base', 'harbor.models',
                 'harbor.models.agent', 'harbor.models.agent.context'):
        module = ModuleType(name, 'harbor_local test double')
        module.__path__ = []
        sys.modules[name] = module
        parent, _, attr = name.rpartition('.')
        if parent:
            setattr(sys.modules[parent], attr, module)
    sys.modules['harbor.agents.base'].BaseAgent = BaseDouble
    sys.modules['harbor.agents.capabilities'].AgentCapabilities = SimpleNamespace
    sys.modules['harbor.environments.base'].BaseEnvironment = object
    sys.modules['harbor.models.agent.context'].AgentContext = ContextDouble
    os.environ['CODER_TEST_BINARY'] = str(binary)
    prior = sys.path[:]
    try:
        t = runpy.run_path('tests/harbor_adapter.py', run_name='harbor_local_fixture')
    finally:
        sys.path[:] = prior
    real = sys.modules['coder_harbor']
    require(Path(real.__file__).resolve() == Path.cwd() / 'coder_harbor.py')
    require(t['CoderAgent'] is real.CoderAgent and t['AgentContext'] is ContextDouble)
    require(t['BINARY'] == binary)
    return SimpleNamespace(**{k: t[k] for k in ('CoderAgent', 'LocalEnvironment', 'Provider',
                                               'HarborAdapter', 'HarborMeasurements')})


def original_tests(t, loopback):
    # Keep the repository cases (and all their assertions) separate from receipt trials.
    cases = [t.HarborMeasurements('test_failed_setup_cannot_run'),
             t.HarborMeasurements('test_missing_final_metadata_clears_live_sample')]
    if loopback:
        cases += [t.HarborMeasurements('test_usage_is_atomic_and_price_is_independent'),
                  t.HarborAdapter('test_protocol_options'), t.HarborAdapter('test_staged_task_and_stops')]

    class Results(unittest.TestResult):
        def __init__(self):
            super().__init__()
            self.labels = []

        def addSubTest(self, test, subtest, err):
            self.labels.append(subtest.params['status'])
            super().addSubTest(test, subtest, err)

    result = Results()
    unittest.TestSuite(cases).run(result)
    require(result.testsRun == len(cases) and result.wasSuccessful() and not result.skipped
            and not result.unexpectedSuccesses and not result.expectedFailures)
    require(result.labels == (list(STATUS) if loopback else []))


@contextmanager
def peer(t, case):
    if case < 5:
        yield None
        return
    with HTTPServer(('127.0.0.1', 0), t.Provider) as server:
        server.calls, server.failure = [], case == 8
        thread = threading.Thread(target=server.serve_forever, args=(0.05,), daemon=True)
        thread.start()
        try:
            yield server
        finally:
            server.shutdown()
            thread.join()


async def observe(t, binary, checksum, version, root, case, server):
    workspace = root / 'work area'
    workspace.mkdir()
    logs = root / 'logs'
    staged = None
    submitted = None
    context = ContextDouble()
    options = dict(provider='openai-responses', auth='none', model_name='fixture', request_max_retries=0)
    if server is None:
        options.update(max_turns=-1 if case == 1 else 0, base_url='http://127.0.0.1:1/v1')
    else:
        options['base_url'] = f'http://127.0.0.1:{server.server_port}/tag/v1'
        if case == 6:
            options['max_turns'] = 1
        if case == 7:
            options['max_cost_usd'] = '0.001'
    agent = t.CoderAgent(logs, binary=root / 'absent' if case == 4 else binary,
                         session_root=root / 'trials', workdir=workspace, **options)
    rows = []
    files = []
    state = SimpleNamespace(version=0, entered=0, uploaded=0, exit=0, download=0, status=0,
                            calls=0, actions=0, identity=0, launches=0)

    def sample(point, outcome=0):
        if agent.root is not None:
            require(Path(agent.root) == staged and agent.version() == version)
        require(agent._environment is None or agent._environment is owner)
        marker = workspace / 'answer.txt'
        if marker.exists():
            require(marker.read_text() == 'done')
        rows.append([case, point, outcome, int(agent._setup_started), int(agent.root is not None),
                     int(agent._environment is owner), len(files), state.version, state.entered,
                     state.uploaded, state.exit, state.download, state.status, state.calls,
                     0 if server is None else 1 + len(server.calls), int(marker.exists())])

    async def operation(point, coro, expected):
        global PHASE
        PHASE = f'case {case} point {point}'
        try:
            await asyncio.wait_for(coro, timeout=45)
        except FileNotFoundError as error:
            require(str(error).startswith('Set CODER_HARBOR_BINARY'))
            code = 5
        except IsADirectoryError as error:
            require(staged is not None and Path(error.filename) == staged / (
                'coder.stage' if point == 6 else 'task.md.stage'))
            code = 6
        except RuntimeError as error:
            code = {
                'Harbor must call setup before run': 2,
                'Create a new Coder agent for each Harbor trial': 3,
                'Run Coder once in the same Harbor environment used for setup': 4,
                'Coder exited with status 1. See harness/stderr.log': 7,
            }[str(error)]
        else:
            code = 1
        PHASE = f'case {case} point {point}'
        require(code == expected)
        if point == 10 and case != 3:
            validate_download()
        sample(point, code)

    async def deny(point, code, host):
        before = (state.actions, agent.root, agent._setup_started, agent._environment)
        scratch = ContextDouble()
        scratch.n_input_tokens = 17
        coro = agent.setup(host) if code == 3 else agent.run('denied', host, scratch)
        await operation(point, coro, code)
        if code != 3:
            require(scratch.n_input_tokens == 17)
        require(before == (state.actions, agent.root, agent._setup_started, agent._environment))

    class Tap(t.LocalEnvironment):
        # Value-equal impostor: a guard using != in place of `is not` must fail this control.
        def __eq__(self, other):
            return isinstance(other, Tap) and self.root == other.root

        def touch(self):
            state.actions += 1
            require(self is owner)

        async def exec(self, command, *, cwd=None, env=None):
            nonlocal staged
            self.touch()
            if command == 'id -un 2>/dev/null || id -u':
                state.identity += 1
                require(state.identity == 1 and agent._setup_started and agent.root is None
                        and agent._environment is None)
                sample(3)
                # The parent setup is suspended at its very first environment await.
                await deny(4, 3, owner)
                await deny(5, 2, owner)
            elif command.startswith('unset CDPATH; for d in '):
                require(staged is None and state.identity == 1)
            elif command.endswith('&& ./coder --version'):
                require(files == ['coder', 'config.json', 'prompt.md'] and agent.root is None
                        and agent._environment is None and not state.version)
            elif command.startswith('cat '):
                require(state.exit and agent._environment is None)
            else:
                require(staged is not None and state.uploaded == 1 and not state.launches)
                require(cwd == str(workspace) and env == {'CODER_HOME': str(staged / 'home')})
                require(agent._environment is None and digest(staged / 'coder') == checksum)
                q = shlex.quote(str(staged))
                require(f'{q}/coder --allow-bash --json run-session {q}/home/sessions/harbor ' in command)
                state.launches += 1
            result = await super().exec(command, cwd=cwd, env=env)
            if command.startswith('unset CDPATH; for d in '):
                require(result.return_code == 0)
                staged = Path(result.stdout.removesuffix('\n'))
                require(staged.is_dir() and staged.resolve().parent == root / 'trials')
            elif command.endswith('&& ./coder --version'):
                require(result.return_code == 0 and result.stdout.strip() == 'coder ' + version)
                require(digest(staged / 'coder') == checksum)
                installed = staged / 'home/sessions/harbor'
                require(digest(installed / 'prompt.md') == PINS['src/prompt.md'])
                settings = json.loads((installed / 'config.json').read_text())
                require(settings['workdir'] == str(workspace))
                require(settings['auth'] == 'none' and settings['api_base'] == options['base_url'])
                require(settings['model'] == 'fixture' and settings['provider'] == 'openai-responses')
                if server is None:
                    require(settings['max_turns'] == (-1 if case == 1 else 0))
                state.version += 1
            elif ' run-session ' in command:
                require(result.return_code in (0, 1))
                state.exit = result.return_code + 1
            return result

        async def upload_file(self, source, destination):
            nonlocal submitted
            self.touch()
            require(staged is not None and Path(destination) == staged / (source.name + '.stage'))
            task = source.name == 'task.md'
            if task:
                state.entered += 1
                require(state.entered == 1 and agent._environment is None and agent.root == str(staged))
                submitted = source.read_text()
                require(submitted == (f"<environment>\ncwd: {workspace} (the task's container; "
                                      f"you are {agent._user})\n</environment>\n\nlocal witness\n"))
                sample(8)
                await deny(9, 4, owner)
            else:
                require(agent.root is None and agent._environment is None)
            # Exercise the original copy operation against a real directory, not a forged return.
            if (case == 2 and source.name == 'coder') or (case == 3 and task):
                Path(destination).mkdir()
            await super().upload_file(source, destination)
            if task:
                state.uploaded += 1
            else:
                files.append(source.name)

        async def download_dir(self, source, destination):
            self.touch()
            require(state.exit and Path(source) == staged / 'home' and destination == logs / 'harness')
            await super().download_dir(source, destination)
            state.download += 1

    def validate_download():
        # run() swallows errors during refresh and download. Validate only outside its try/finally.
        require(state.launches == state.download == state.uploaded == 1 and state.entered == 1)
        destination = logs / 'harness'
        task = destination / 'sessions/harbor'
        require((task / 'task.md').read_text() == submitted)
        events = [json.loads(line) for line in (destination / 'events.jsonl').read_text().splitlines()]
        require([e['type'] for e in events].count('result') == 1 and events[-1]['type'] == 'result')
        meta = json.loads((task / '.state/meta.json').read_text())
        require(meta['status'] == events[-1]['status'] == context.metadata['status'])
        require(meta['version'] == context.metadata['version'] == version)
        require(type(meta['model_calls']) is int and meta['model_calls'] == context.metadata['model_calls'])
        journal = [json.loads(line) for line in (task / 'log/journal.jsonl').read_text().splitlines()]
        kinds = [e['type'] for e in journal]
        require(kinds.count('usage') == meta['model_calls'])
        require(kinds.count('model_call') == (len(server.calls) if server is not None else 0))
        require(kinds.count('result') == int(case != 1))
        state.status = STATUS.index(meta['status']) + 1
        state.calls = meta['model_calls'] + 1
        if case == 1:
            require('Invalid max_turns' in events[-1]['summary'] and not (task / 'transcript.json').exists())
        else:
            require((task / 'log/result.md').is_file())
            require(journal[-1]['type'] == 'result' and journal[-1]['status'] == meta['status'])
            first = json.loads((task / 'transcript.json').read_text())['items'][0]
            require(first['role'] == 'user' and first['content'][0]['text'] == submitted)
        if server is None:
            require(meta['model_calls'] == 0 and not any(e['type'] in ('model_call', 'usage') for e in events))
        else:
            require(len(server.calls) == (2 if case == 5 else 1))
            for path, auth, body in server.calls:
                require(path == '/tag/v1/responses' and auth is None and body['model'] == 'fixture')
                require(body['input'][0]['content'][0]['text'] == submitted)
            require(meta['model_calls'] == (0 if case == 8 else len(server.calls)))

    owner, foreign = Tap(root), Tap(root)
    require(owner is not foreign and owner == foreign and owner.root == foreign.root)
    require(agent._setup_started is False and agent.root is None and agent._environment is None)
    sample(1)
    await deny(2, 2, owner)
    await operation(6, agent.setup(owner), {2: 6, 4: 5}.get(case, 1))
    require(agent._setup_started is True and state.identity == int(case != 4))
    if case in (2, 4):
        require(agent.root is None and agent._environment is None and not state.version)
        await deny(11, 2, owner)
    else:
        require(agent._environment is owner and agent.root == str(staged) and state.version == 1)
        await deny(7, 4, foreign)
        await operation(10, agent.run('local witness', owner, context), {1: 7, 3: 6, 8: 7}.get(case, 1))
        require(agent._environment is None and state.entered == 1)
        if case != 3:
            require(state.calls > 0)
            require(state.status == {0: 2, 1: 4, 5: 1, 6: 2, 7: 3, 8: 4}[case])
            require(state.exit == (2 if case in (1, 8) else 1))
            require((workspace / 'answer.txt').exists() == (case in (5, 6, 7)))
        await deny(11, 4, owner)
    if case in (2, 3, 4):
        require(context.is_empty() and not (logs / 'harness').exists())
        if staged is not None:
            require(not (staged / 'home/events.jsonl').exists())
            require(not (staged / 'home/sessions/harbor/task.md').exists())
        require(not any((state.uploaded, state.launches, state.download, state.status, state.calls)))
    await deny(12, 3, owner)
    points = {2: [1, 2, 3, 4, 5, 6, 11, 12], 4: [1, 2, 6, 11, 12]}.get(case, list(range(1, 13)))
    require([r[1] for r in rows] == points)
    return rows


def verify_sources():
    for name, expected in PINS.items():
        require(digest(Path(name)) == expected)


def offline_audit(event, args):
    # asyncio uses a local socketpair. This is not containment for the subprocesses.
    if event == 'socket.__new__' and args[1] in (socket.AF_INET, socket.AF_INET6):
        raise RuntimeError('IP disabled')
    if event in ('socket.getaddrinfo', 'socket.gethostbyname', 'socket.gethostbyaddr'):
        raise RuntimeError('resolution disabled')


def main():
    global PHASE
    require(__debug__ and sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode)
    require(sys.version_info >= (3, 11) and os.name == 'posix')
    require(len(sys.argv) == 4 and sys.argv[1] in ('--offline', '--loopback'))
    mode, exe, dest = sys.argv[1:]
    loopback = mode == '--loopback'
    binary = Path(exe)
    output = Path(dest)
    require(binary.is_absolute() and os.access(binary, os.X_OK))
    require(output.is_absolute() and output.parent.is_dir() and not os.path.lexists(output))
    verify_sources()
    checksum = digest(binary)
    version = tomllib.loads(Path('Cargo.toml').read_text())['package']['version']
    if not loopback:
        sys.addaudithook(offline_audit)
    os.umask(0o077)
    os.environ.clear()
    logging.disable(logging.CRITICAL)
    rows = []
    with tempfile.TemporaryDirectory(prefix='harbor_local-', dir='/tmp') as tmp:
        private = Path(tmp).resolve()
        tempfile.tempdir = str(private)
        sys.pycache_prefix = str(private / 'cache')
        os.environ.update(PATH='/usr/bin:/bin', HOME=str(private), TMPDIR=str(private),
                          HARBOR_TELEMETRY='0', LITELLM_LOCAL_MODEL_COST_MAP='True')
        PHASE = 'load local doubles'
        t = load_fixture(binary)
        PHASE = 'unmodified fixture cases'
        original_tests(t, loopback)
        for case in (range(5, 9) if loopback else range(5)):
            PHASE = f'case {case} start'
            with tempfile.TemporaryDirectory() as trial, peer(t, case) as server:
                part = asyncio.run(observe(t, binary, checksum, version, Path(trial).resolve(), case, server))
            if server is not None:
                require(part[-1][14] == len(server.calls) + 1)
            rows.extend(part)
    PHASE = 'final checks'
    verify_sources()
    require(digest(binary) == checksum)
    require(len(rows) == (48 if loopback else 49))
    require(all(len(r) == 16 and all(type(v) is int and 0 <= v < 2**64 for v in r) for r in rows))
    payload = json.dumps(rows, separators=(',', ':'), allow_nan=False) + '\n'
    PHASE = 'exclusive publication'
    output.mkdir(mode=0o700)
    name = 'harborLocalLoopback.json' if loopback else 'harborLocal.json'
    with (output / name).open('x', encoding='ascii') as sink:
        require(sink.write(payload) == len(payload))
    return name, len(rows)


if __name__ == '__main__':
    try:
        with open(os.devnull, 'w') as quiet, redirect_stdout(quiet), redirect_stderr(quiet):
            name, count = main()
    except BaseException as error:
        # No exception value, provider payload, workspace or traceback leaves the process.
        print('Local host-double failure:', PHASE, type(error).__name__, file=sys.stderr)
        sys.exit(1)
    print(f'Local host doubles only: {name}, {count} rows; no Harbor installation or Docker.')
