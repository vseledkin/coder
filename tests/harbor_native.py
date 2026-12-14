"""Capture the Harbor accounting cases with native Coder and a loopback provider."""

import asyncio
from http.server import HTTPServer
import os
from pathlib import Path
import pwd
import sys
import tempfile
import threading

from harbor_adapter import AgentContext, BINARY, CoderAgent, LocalEnvironment, ROOT
from harbor_results import cases, verify_trial, write_rows

# The container copies this same file to /opt/provider.py.
TASK = ROOT / "tests/harbor"
sys.path.insert(0, str(TASK / "environment"))
from provider import Fixture


async def run_case(trial, scenario, instruction, account):
    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp).resolve()
        workspace = home / "app"
        workspace.mkdir()

        class NativeFixture(Fixture):
            workdir = str(workspace)
            user = account

            def log_message(self, *args):
                pass

        with HTTPServer(("127.0.0.1", 0), NativeFixture) as server:
            model = "unpriced-local" if scenario == "unpriced" else "gpt-6-astra"
            overrides = {
                "unpriced": {"pricing_per_token": "{}"},
                "turncap": {"max_turns": "1"},
                "costcap": {"max_cost_usd": "0.001"},
            }
            agent = CoderAgent(
                trial / "agent", binary=BINARY, workdir=workspace, model_name=f"openai/{model}",
                api_base=f"http://127.0.0.1:{server.server_port}/{scenario}/v1",
                reasoning_effort="high", parallel_tool_calls="no", keep_reasoning_items="off",
                **overrides.get(scenario, {}),
            )
            context = AgentContext()
            env = LocalEnvironment(home)
            await agent.setup(env)
            worker = threading.Thread(target=server.serve_forever, args=(0.05,), daemon=True)
            worker.start()
            try:
                await agent.run(instruction, env, context)
            finally:
                server.shutdown()
                worker.join()
        assert (workspace / "answer.txt").read_text() == "done"
        (trial / "context.json").write_text(context.model_dump_json(indent=2) + "\n")
        return context.model_dump()


async def main(directory):
    if not __debug__:
        raise RuntimeError("Run Harbor verification with Python assertions enabled")
    try:
        user = pwd.getpwuid(os.geteuid()).pw_name
    except KeyError:
        user = str(os.geteuid())
    instruction = (TASK / "instruction.md").read_text()
    rows = []
    for index, (scenario, *_) in enumerate(cases):
        trial = directory / scenario
        trial.mkdir()
        result = await run_case(trial, scenario, instruction, user)
        rows.append(verify_trial(index, trial, result, user))
    write_rows(directory / "trials.json", rows)


if __name__ == "__main__":
    asyncio.run(main(Path(sys.argv[1])))
