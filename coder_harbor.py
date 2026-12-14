"""Run the Rust CLI in Harbor task environments with isolated trial state."""

from __future__ import annotations

import asyncio
import json
import logging
import math
import os
from pathlib import Path, PurePosixPath
import shlex
import shutil
import tempfile
import time

from harbor.agents.base import BaseAgent
from harbor.agents.capabilities import AgentCapabilities
from harbor.environments.base import BaseEnvironment
from harbor.models.agent.context import AgentContext

_PROTOCOLS = {
    "openai_responses": "openai-responses",
    "openai_chat_completions": "openai-chat",
    "anthropic_messages": "anthropic",
}
_SESSION = "home/sessions/harbor"
_POLL_SECONDS = 60

_FLAGS = {
    "stream", "prompt_cache_key", "parallel_tool_calls", "progress_updates",
    "status_line", "keep_reasoning_items", "unbounded_connection_retries",
}
_STRINGS = {
    "provider", "api_base", "api_key_env", "model", "reasoning_effort", "auth",
}
_SETTINGS = _FLAGS | _STRINGS | {
    "request_max_retries", "stream_max_retries", "stream_idle_timeout_ms",
    "retry_budget_s", "max_output_tokens", "context_window", "max_turns", "timeout_s",
    "max_cost_usd", "bash_timeout_s", "reasoning_summary", "service_tier", "request_extra",
    "compaction", "send_reasoning", "shell_environment_policy", "pricing_per_token",
    "accounts", "tool_output_max_chars", "image_max_bytes",
}


def _setting(key, value):
    """Decode Harbor's string arguments without treating model names as numbers."""
    if not isinstance(value, str) or key in _STRINGS:
        return value
    raw = value.strip().lower()
    if key in _FLAGS or key == "send_reasoning":
        if raw in ("1", "on", "true", "yes"):
            return True
        if raw in ("0", "off", "false", "no"):
            return False
        if key in _FLAGS:
            raise ValueError(f"{key} must be a boolean")
    if raw in ("null", "none"):
        return None
    try:
        return json.loads(value)
    except ValueError:
        return value


class CoderAgent(BaseAgent):
    """Stage a target-native Coder executable and collect the resulting session."""

    capabilities = AgentCapabilities(base_url=True, reasoning_effort=True)

    def __init__(self, logs_dir: Path, model_name: str | None = None,
                 logger: logging.Logger | None = None, mcp_servers=None, skills_dir=None,
                 *, binary=None, session_root=None, task_dir=None, **kwargs):
        self._overrides = {k: _setting(k, kwargs.pop(k)) for k in _SETTINGS if k in kwargs}
        # This adapter delegates provider selection to the CLI. Harbor's
        # generic BaseAgent rejects options that it does not handle itself.
        base_url = kwargs.pop("base_url", None)
        key_name = kwargs.pop("model_api_key_name", None)
        protocol = kwargs.pop("model_api_format", None)
        if protocol is not None:
            if protocol not in _PROTOCOLS:
                raise ValueError(f"Unsupported Coder model_api_format {protocol!r}")
            provider = _PROTOCOLS[protocol]
            if self._overrides.setdefault("provider", provider) != provider:
                raise ValueError("Conflicting provider and model_api_format")
        if base_url:
            self._overrides["api_base"] = base_url
        if key_name:
            self._overrides["api_key_env"] = key_name
        workdir = kwargs.pop("workdir", None)
        super().__init__(logs_dir, model_name, logger, mcp_servers, skills_dir, **kwargs)
        self.binary = Path(binary or os.environ.get("CODER_HARBOR_BINARY")
                           or Path(__file__).parent / "target/release/coder").resolve()
        self.parent = session_root
        self.task_dir = str(task_dir or workdir or "/app")
        self._user = "an unknown user"
        self.root = None
        self._version = None
        self._setup_started = False
        self._environment = None

    @staticmethod
    def name() -> str:
        return "coder"

    def version(self) -> str | None:
        return self._version

    def _config(self) -> dict:
        cfg = {
            "model": "gpt-6-astra", "reasoning_effort": "high",
            "auth": "api_key", "stream": False, "prompt_cache_key": False,
            "mid_turn_steering": False, "benchmark": True,
            "workdir": self.task_dir,
            "pricing_per_token": {"input": 1e-5, "cached_input": 1e-6, "output": 5e-5},
        }
        if self.model_name:
            cfg["model"] = self.model_name if self.skip_model_parsing else self.model_name.split("/", 1)[-1]
        cfg.update(self._overrides)
        return cfg

    async def setup(self, environment: BaseEnvironment) -> None:
        # Harbor gives each trial its own agent and logs directory. Reserve
        # this instance before any await, including concurrent setup calls.
        if self._setup_started:
            raise RuntimeError("Create a new Coder agent for each Harbor trial")
        self._setup_started = True
        if not self.binary.is_file():
            raise FileNotFoundError("Set CODER_HARBOR_BINARY to a Coder executable built for the task OS and CPU")
        identity = await environment.exec("id -un 2>/dev/null || id -u")
        self._user = (identity.stdout or "").strip() or "an unknown user"
        if not PurePosixPath(self.task_dir).is_absolute():
            # A final sentinel preserves whitespace even when the transport
            # trims command output. Prefixing ./ also handles a literal '-'.
            path = shlex.quote("./" + self.task_dir)
            result = await environment.exec(f"unset CDPATH && cd -- {path} && pwd -P && printf .")
            output = result.stdout or ""
            if result.return_code or not output.startswith("/") or not output.endswith("\n."):
                raise RuntimeError("Cannot resolve the task working directory")
            self.task_dir = output.removesuffix("\n.")
        # Every trial gets a fresh home, including when the task runs as a non-root user.
        parent = shlex.quote(str(self.parent)) if self.parent else ""
        result = await environment.exec(
            f'unset CDPATH; for d in {parent} "${{HOME:+$HOME/.coder}}" /tmp /var/tmp; do '
            '[ -n "$d" ] || continue; '
            '(umask 077 && mkdir -p -- "$d" && cd -- "$d" && '
            'mktemp -d "$(pwd -P)/coder.XXXXXXXX") 2>/dev/null && exit 0; done; exit 1'
        )
        if result.return_code or not result.stdout:
            raise RuntimeError("No writable Coder trial directory in the task environment")
        root = result.stdout.removesuffix("\n")
        if not PurePosixPath(root).is_absolute():
            raise RuntimeError("Expected an absolute Coder trial directory")
        q = shlex.quote(root)
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)
            shutil.copyfile(self.binary, src / "coder")
            (src / "coder").chmod(0o755)
            (src / "config.json").write_text(json.dumps(self._config()), encoding="utf-8")
            (src / "config.json").chmod(0o644)
            # Keep the template in the downloaded trial. A standalone adapter
            # can also use the default embedded in the executable.
            prompt = Path(__file__).parent / "src/prompt.md"
            files = ["coder", "config.json"]
            if prompt.is_file():
                shutil.copyfile(prompt, src / "prompt.md")
                (src / "prompt.md").chmod(0o644)
                files.append("prompt.md")
            for name in files:
                await environment.upload_file(src / name, f"{root}/{name}.stage")
        # Docker may retain the uploader's UID. Copy as the task user before starting.
        install = " && ".join(f"cp {name}.stage {_SESSION}/{name}" for name in files[1:])
        result = await environment.exec(
            f"cd {q} && umask 077 && cp coder.stage coder && chmod 700 coder "
            f"&& mkdir -p {_SESSION} && {install} && ./coder --version"
        )
        if result.return_code:
            raise RuntimeError("Coder failed its in-container version check. Verify the target OS, CPU and libc.")
        self._version = (result.stdout or "").strip().removeprefix("coder ")
        self.root = root
        self._environment = environment

    @staticmethod
    def _clear_usage(context: AgentContext) -> None:
        context.n_input_tokens = context.n_cache_tokens = context.n_output_tokens = None
        context.cost_usd = context.metadata = None

    async def _refresh(self, environment, context, start):
        result = await environment.exec(f"cat {shlex.quote(self.root)}/{_SESSION}/.state/meta.json")
        if result.return_code or not result.stdout:
            return
        meta = json.loads(result.stdout)
        # The session preserves partial sums even when a later response
        # lacks usage. Publish only confirmed totals, including real zeros.
        # A provider can quote a cost without reporting any token counts.
        if not isinstance(meta, dict):
            raise ValueError("Expected a Coder metadata object")
        counts = tuple(meta.get(k) for k in ("input_tokens", "cached_tokens", "output_tokens"))
        if (meta.get("usage_complete") is not True
                or not all(type(v) is int and 0 <= v < 1 << 64 for v in counts)
                or counts[1] > counts[0]):
            counts = (None, None, None)
        cost = meta.get("cost_usd")
        price = None
        if meta.get("cost_known") is True and type(cost) in (int, float) and cost >= 0:
            try:
                if math.isfinite(cost):
                    price = float(cost)
            except OverflowError:
                pass  # An oversized JSON integer cannot represent a Harbor price.
        context.n_input_tokens, context.n_cache_tokens, context.n_output_tokens = counts
        context.cost_usd = price
        context.metadata = {
            **{k: v for k, v in meta.items() if k != "t0"},
            "harness": "coder", "version": self.version(),
            "run_elapsed_s": round(time.monotonic() - start, 1),
            "logs": str(self.logs_dir / "harness"),
        }

    async def run(self, instruction: str, environment: BaseEnvironment, context: AgentContext) -> None:
        if not self.root:
            raise RuntimeError("Harbor must call setup before run")
        if self._environment is not environment:
            raise RuntimeError("Run Coder once in the same Harbor environment used for setup")
        # Consume the staged trial before uploading. A retry would resume
        # the previous transcript and ignore the replacement instruction.
        self._environment = None
        self._clear_usage(context)
        start = time.monotonic()
        q = shlex.quote(self.root)
        with tempfile.TemporaryDirectory() as tmp:
            task = Path(tmp) / "task.md"
            note = (f"<environment>\ncwd: {self.task_dir} (the task's container; "
                    f"you are {self._user})\n</environment>\n\n")
            task.write_text(note + instruction.strip() + "\n", encoding="utf-8")
            task.chmod(0o644)
            await environment.upload_file(task, f"{self.root}/task.md.stage")

        async def poll():
            while True:
                await asyncio.sleep(_POLL_SECONDS)
                try:
                    await self._refresh(environment, context, start)
                except Exception:
                    self.logger.debug("Could not poll Coder usage", exc_info=True)

        watcher = asyncio.create_task(poll())
        try:
            # Use the container runner's native task and cap semantics. A
            # controlled stop still leaves a valid trial for the verifier.
            args = "--allow-bash --json"
            if self._overrides.get("timeout_s") is not None:
                args += f' --timeout-s {int(self._overrides["timeout_s"])}'
            result = await environment.exec(
                f"umask 077 && cp {q}/task.md.stage {q}/{_SESSION}/task.md && "
                f"{q}/coder {args} run-session {q}/{_SESSION} "
                f"> {q}/home/events.jsonl 2> {q}/home/stderr.log",
                cwd=self.task_dir, env={**self.extra_env, "CODER_HOME": f"{self.root}/home"}
            )
            if result.return_code:
                raise RuntimeError(f"Coder exited with status {result.return_code}. See harness/stderr.log")
        finally:
            watcher.cancel()
            await asyncio.gather(watcher, return_exceptions=True)
            # A progress sample cannot stand in for missing final evidence.
            self._clear_usage(context)
            try:
                await self._refresh(environment, context, start)
            except Exception:
                self.logger.warning("Could not read final Coder usage", exc_info=True)
            try:
                await environment.download_dir(f"{self.root}/home", self.logs_dir / "harness")
            except Exception:
                self.logger.warning("Could not download Coder trial logs", exc_info=True)
