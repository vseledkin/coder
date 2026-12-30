# Run a Harbor benchmark

[Agent guides](README.md)

The optional Harbor adapter runs Coder inside a benchmark environment. You can test the adapter locally before running container trials.

## Compare agents

The [Freehand study](https://arxiv.org/html/2612.02442v1#A8.SS2) measured
how long agents took to finish tasks. The offline trials below check that
Coder runs tasks and reports usage correctly. They use scripted replies,
so they can't measure how well a model solves a problem.

For a comparison with another agent, use the same tasks, model, reasoning
effort, provider endpoint, machine resources and time limits. Record three
results separately.

| Measure | How to compare |
| --- | --- |
| Task success | Grade every attempt with the same verifier. A normal process exit alone doesn't mean the task passed. |
| Time to finish | Time the agent from launch to exit on the same completed tasks. Report timeouts separately and exclude container setup and grading. |
| Cost per attempt | Use the same token rates and cache discounts. Include failed attempts and flag missing usage so it can't count as free. |

## Understand the adapter

[Harbor's optional Python adapter](../coder_harbor.py) stages a Rust executable
in the task environment. Each trial runs `coder run-session` with Bash
enabled and a fresh home. Use a new adapter instance for each trial.
Setup and execution must use the same environment. A turn or cost limit ends the trial normally
and leaves the stop reason in the task metadata.
The adapter downloads events, diagnostics and session files to `agent/harness`.
Benchmark logs may contain task data. Keep them private.

## Run offline Docker trials

For the offline tests, use a Linux Docker engine with Compose and Buildx.
From macOS or Linux, run

```sh
uv venv --python 3.13 target/harbor-env
uv pip install --python target/harbor-env/bin/python 'harbor==0.28.0'
PATH="$PWD/target/harbor-env/bin:$PATH" make parity-harbor
```

## Build or select the Linux binary

The test builds a Linux release in Docker and writes it to
`target/harbor-linux/coder`. It sends the Rust sources, Cargo manifests
and [build recipe](../tests/harbor-build.Dockerfile) to the builder. To reuse
a Linux binary matching the engine's CPU and Debian Bookworm libc, set
`CODER_HARBOR_BINARY` to that file. The fixture uses a non-root Docker
user, a loopback provider and no external task network. The adapter includes
the container user and working directory in the instruction. It defaults
to `/app` and accepts `workdir` or `task_dir` for other images. The first run
may need to download container images. The verifier checks `answer.txt`,
the exact task text, provider options, transcript, tool count, cache, token
usage, cost and stop reason across seven trials. To check the adapter alone
against a local provider, use `make test-harbor-adapter` with the same
Python environment. With Elan installed, use `make prove-harbor` in the same
environment to run the trials and compare their results with Lean.
For the same seven accounting checks without Docker, run
`make prove-harbor-native`. It uses the host binary and a temporary
workspace for each task. Docker additionally tests the non-root runner,
container file transfers and verifier reward.

## Read usage and cost results

Harbor reports unknown token totals and unknown costs as `null` independently.
The session metadata retains the measured subtotals and the flags
`usage_complete` and `cost_known`. A quoted charge can be known even when
token usage is missing. A measured zero remains zero. Invalid or inconsistent
token counts make all three token totals unknown. If the final metadata
is unavailable, Coder clears earlier progress samples.

## Use another benchmark task

For other tasks, put the repository root on `PYTHONPATH` and pass
`--agent coder_harbor:CoderAgent` to Harbor. Set the model, endpoint and
credential environment for the task. Use `pricing_per_token` for the
benchmark's rates. The default fixture rates are $10 per million input
tokens, $1 per million cached tokens and $50 per million output tokens.

---

[Run a standalone task directory](../doc-for-human/task-directories.md) · [Build and verify Coder](development.md) · [Compare Coder with Freehand](parity-tests.md)
