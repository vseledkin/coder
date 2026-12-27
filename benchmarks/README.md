# Coder context benchmarks

[Sigil local fixtures and CLI replay](sigil/README.md) cover the first
interpreter and the [Full comparison](sigil/README.md#full-comparison). Native and Sigil paths use a loopback fixture; scripted Sigil is checked separately.


[Illustrated setup and methodology](../doc-for-agent/context-benchmark.md) · [Laboratory journal](experiments/README.md)

Run from the repository root with Rust and [MBX](../doc-for-agent/build-acceleration.md):

```sh
make benchmark
```

This runs the offline request replay, cache simulation tests, four-policy ACP
archive drills and calibration of all three validated tasks. The drill starts real local Coder
processes against loopback responses. No provider credentials or paid requests
are needed. Cargo may need to fetch locked dependencies on a fresh checkout.
For just Usage Repair calibration, with one JSON result on stdout:

```sh
./scripts/mbx-cargo run --quiet --locked --example usage_repair -- check
```

The existing [CI conformance job](../.github/workflows/verification.yml) runs
these checks on pushes and pull requests targeting `master`. Reproduce its
independent proof comparisons with `make lean-verify-model` and
`make lean-verify-implementation-conform-to-model`. Do not interpret synthetic
provider timings, charges or responses as evidence of autonomous performance.

## Local build measurements

`make benchmark` uses MBX for host compilations in the existing offline
suite. `make mbx-benchmark` instead runs the [Rust build comparison](build_reuse.rs)
in private temporary targets and writes [timestamped evidence](experiments/README.md).
See the [setup and measurement guide](../doc-for-agent/build-acceleration.md).
Neither measures model performance or exposes a compiler cache to candidates.

## Task registry

[Browse the tasks and suites](tasks/README.md) or inspect [registry.toml](tasks/registry.toml).
The default task is `001` (Usage Repair). Only validated tasks can run.

```sh
./scripts/mbx-cargo run --quiet --locked --example trajectory -- tasks list
./scripts/mbx-cargo run --quiet --locked --example trajectory -- tasks show 001
./scripts/mbx-cargo run --quiet --locked --example trajectory -- tasks validate
```

Append `--task 001`, `--task 002` (Concurrent Scheduler) or `--task 003`
([five-stage configuration migration](tasks/README.md#task-003--configuration-migration))
to `run` or `lab`. Use `tasks show 003` to review the complete sequence.
`--suite core` still selects `001` alone. `--suite repairs` runs `001` and `002`,
creating a separate `BATCH-ID` record per task. Four policies run for each task.

## Price–time Pareto chart

New verified live batches save `pareto.svg` and `pareto.json` beside `results.json`.
[View E001](experiments/20261221T222112700Z-a83c6d87fb9f4f6f86c9a5a6978ab2a5/pareto.svg) · [Read the comparison](../doc-for-agent/context-benchmark.md#read-the-pareto-chart).
Reproduce from the public report alone, without a batch, account or provider:

```sh
./scripts/mbx-cargo run --quiet --locked --example trajectory -- pareto \
  benchmarks/experiments/20261221T222112700Z-a83c6d87fb9f4f6f86c9a5a6978ab2a5
```

The command accepts a directory containing one matched, graded, fully accounted
schema 2 live report with a registered identity and authentication route. It
checks the reported flags and settings, not the private archive. Use `verify`
for that. Regeneration accepts identical files but never overwrites changes.
The JSON records the SHA-256 of the exact source bytes, integer microdollars,
wall milliseconds, frontier membership and which policies dominate each result.
Failed and interrupted attempts are retained, never plotted as successes.
Scripted rehearsals do not produce fronts.

## What lives here

| Tool | Purpose |
| --- | --- |
| [usage_repair](usage_repair.rs) | Create matched workspaces and grade the [repair task](tasks/001-usage-repair/prompt.txt). |
| [trajectory](trajectory.rs) | Coordinate, seal, verify and compare [private ACP attempts](reports/TRAJECTORIES.md#private-four-policy-acp-benchmark-archive). |
| [cache_replay](cache_replay.rs) | Analyze a journal, reprice with Lean, or run [offline counterfactuals](../verification/README.md). |
| [context_bench](context_bench.rs) | Scripted unit replay against Coder's private request builder. |
| [context_once](context_once.rs) | [Single-decision](reports/ONE_CALL.md) and [structured](reports/STRUCTURED.md) trials; loopback unless `--live`. |
| [context_compare](context_compare.rs) | Older [five-policy selection trial](../doc-for-agent/context-experiments.md#compare-the-five-policies). **Live requests** when invoked. |

Cargo example names are stable. `target/{debug,release}/examples/` contains
build outputs only. The production context controller stays in `src/`, its CLI
regression tests in `tests/cli/`, and proofs in the shared `verification/` package.

## Run the four-policy ACP coordinator

Build from the checkout and start with a **scripted, no-inference** rehearsal:

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example trajectory
rec=./target/release/examples/trajectory
"$rec" --batch rehearsal-r01 run
"$rec" --batch rehearsal-r01 verify
"$rec" --batch rehearsal-r01 observe
```

`run` starts four parallel Coder ACP processes. Each gets the same starter and
prompt, a fresh home and a separate candidate directory. Each slot registers
before prompt submission, stops its ACP writer before grading and seals before
reporting. No automatic repetition. Use a new batch for every trial. The
rehearsal supplies a fixed repair through a local mock server, then grades the
actual files. Without `--image` this **trusted synthetic** patch runs locally;
never interpret rehearsal scores, timings or cache counters as live results.
Use `run --turns 1` with another batch to reproduce four interrupted attempts.

### Colima: bootstrap, run and teardown

From the checkout root, use the release build above. Install `colima`, the
Docker CLI and `team` on PATH. Use an existing default Colima profile with the
Docker runtime, a shared Coder home and a non-root user. Docker Desktop is not
required. Choose a new batch name every time.

```sh
./target/release/examples/trajectory --batch colima-test-01 lab
./target/release/examples/trajectory --batch colima-test-01 verify
```

`lab` starts a stopped profile without activating its context or saving changes,
borrows an already running one, and starts a private `team` hub. On a cache miss
it downloads the pinned official Rust image. This may use the network, but the
rehearsal makes **no paid inference requests**. Candidate containers have no
external network. Teardown removes an image it pulled, not one it borrowed,
and stops a VM it started only if no other containers are running. It never
prunes shared images, volumes or caches, or deletes a Colima profile. Do not
share the profile with other workloads during a trial. The manual `run` path
below does not manage your runtime or hub.

Both `lab` and `run` write [timestamped experiment records](experiments/README.md).
Read the experiment ID on stderr or in the private batch's `experiment.json`.
The runner syncs the results, journal and private submission copies, rechecks
all four archives against their originals, then deletes only the batch's
`work/` scratch tree. Incomplete or changed evidence blocks deletion.
Use `teardown` for a prior coordinated batch or to retry a blocked cleanup
after resolving the discrepancy. Never use it while an ACP writer is active.

```sh
./target/release/examples/trajectory --batch colima-test-01 teardown
```

A hard kill may leave a runtime running. Check the journal and ownership
before stopping any external resource. `teardown` only recovers batch files;
it does not infer ownership of an existing VM or daemon from an old journal.
After approval and a successful rehearsal, `lab --live --max-cost-usd
"$PER_AGENT_USD"` uses the same paid settings and guard caveats as below.


### Isolated rehearsal and live execution

Use a disposable, non-root host with a private local Docker Unix socket and a
reviewed, **already installed** Linux Rust image. Set `RUST_IMAGE_ID` to its
full immutable `sha256:...` image ID, not a tag. It needs `/usr/bin/timeout`,
`/bin/bash`, Cargo and a usable Rust toolchain for the invoking UID/GID. Make
sure the daemon can bind the private benchmark and temporary directories.
Keep the `team` hub private. In a separate terminal start
`team --socket "$TEAM_SOCKET" hub --no-browser` with an absolute path inside
a private directory. Only lifecycle notifications go to `benchmark`; inspect
with `team --socket "$TEAM_SOCKET" recv --agent benchmark`.

```sh
# Exercise the Docker and team paths first. Still no paid inference.
"$rec" --batch isolated-r01 run --image "$RUST_IMAGE_ID" \
  --docker-socket "$DOCKER_SOCKET" --team-socket "$TEAM_SOCKET"
```

**Live:** only after explicit approval for the entire batch and a successful
isolated rehearsal. Choose the route deliberately:

- `--auth codex` uses [Coder's linked shared Codex login](../doc-for-human/codex-auth.md).
  Check `coder status` and `coder --auth codex models --metadata` locally.
  The runner passes only the account fingerprint to each fresh Coder home,
  points the host process at the shared `CODEX_HOME` and checks the exact model
  and effort from a restricted temporary home before dispatch. Coder enforces
  account continuity and the fixed Codex endpoint. Private-only, expired or
  interactive logins that need an external helper must be resolved **outside**
  the lab. No login command, token copying or API-key fallback is performed.
- `--auth api-key` (the compatibility default) uses `OPENAI_API_KEY` from the
  environment. Never put credentials in command arguments or the checkout.

Both routes use `gpt-6.1-sol`, `medium`, no benchmark retries, and a per-session
pre-request USD guard. Divide the authorized combined nominal threshold by
four for a single task. The final response from **each** worker can overshoot;
this is not a hard ceiling. With Codex, logged costs are API-equivalent
estimates, not an invoice or a measure of remaining plan quota. New live
profiles record the route, not the identity. Do not pool routes.

```sh
# Set PER_AGENT_USD only after approval. Use a new batch label each time.
"$rec" --batch usage-repair-codex-r01 lab --task 001 --live --auth codex \
  --max-cost-usd "$PER_AGENT_USD"
```

For a separately managed Docker and team environment using an API key:

```sh
"$rec" --batch usage-repair-r01 run --live --auth api-key --max-cost-usd "$PER_AGENT_USD" \
  --turns 30 --timeout-s 900 --image "$RUST_IMAGE_ID" \
  --docker-socket "$DOCKER_SOCKET" --team-socket "$TEAM_SOCKET"
```

The coordinator checks the isolated reference grader before live dispatch.
The provider client stays on the host. Its only Bash executable is a Rust
adapter which starts a new networkless container for each command. Only the
candidate mount persists. Grading uses a fresh read-only source snapshot;
no credential, Docker socket, hidden probe or archive is mounted in an agent
container. Containers are CPU, memory, PID and time limited. Use host disk
quotas and trusted tools; this is not protection against a hostile Docker
daemon, a container escape or a deliberately dishonest candidate.

`run` exits successfully for a complete and accounted batch, **not necessarily
four passing grades**. Check each JSON `grade`. Only `end_turn` proceeds to
public tests and held-out checks. A noncompletion is `interrupted`; a grader
error is `unscored` and blocks comparison. The sealed manifest includes
`outcome.wall_ms` (prompt through ACP reply, excluding grading), the candidate
fingerprint when available and per-check results. The private batch keeps `submissions.json` and the sealed archives after cleanup. SIGINT/SIGTERM request interruption; after an abrupt kill inspect
`verify` and seal registered pending slots manually **after writers stop**.


## Usage repair: reproduce a trial

The dependency-free [reference crate](tasks/001-usage-repair/reference/) uses Coder's
input partition algorithm, a synthetic two-tier rate card and a snapshot ledger.
The generator seeds five regressions: double billing reads, overlapping extended
writes, treating absent telemetry as cold, switching price at the threshold
and replaying an already settled payment. `check` compiles the reference,
broken starter and five individual mutants. The first five of 14 [held-out
observations](tasks/001-usage-repair/probe.rs) distinguish those defects independently.
The [Lean contract](../verification/Coder/UsageRepair.lean) uses the shared
cache pricing kernel. The numbers are microcredits, not a model tariff.

```sh
./scripts/mbx-cargo build --locked --bin coder --example usage_repair --example trajectory
bench=./target/debug/examples/usage_repair
trial=$(mktemp -d)
"$bench" prepare "$trial/full"
"$bench" prepare "$trial/core"
"$bench" prepare "$trial/economic"
"$bench" prepare "$trial/adaptive"
```

Each `prepare` requires a **new** directory and emits the prompt and a common
SHA-256 digest of the prompt file, probe and initial file names and bytes.
Save the digest, revision, `rustc -V`, Coder build and settings. Use exactly the
returned prompt. A digest identifies inputs, not proof the agent saw them.
`cargo test --locked --offline` in a starter is expected to fail.

Only expose one prepared directory to each agent. The reference and probe are
public in this repository; they are held out **only if** the agent cannot
access this checkout or retrieve them elsewhere. Run agents and graders in
separate disposable environments with no secrets, no network access for
candidate commands, resource/time limits and no access to the archive or other
workspaces. `--allow-bash` is not a sandbox. Keep the provider client separate
from untrusted code. The standalone task generator never launches inference.

After stopping an agent, grade the resulting workspace **inside the isolated
grader** with the same Rust toolchain:

```sh
"$bench" grade "$trial/full"
```

The grader checks protected files, copies only known sources into a fresh crate
and executes the public tests and probe using frozen Cargo. It ignores `.git/`
and `target/`. The JSON includes per-case results, fixture and candidate hashes.
A passing grade requires all checks. Failures exit nonzero; distinguish a failed
score from a grader error with no score. Calibration and evaluation are finite
checks, not a proof for arbitrary submissions. Keep patches and grade receipts
privately alongside the batch; do not publish raw diagnostics.

## Observe matched repetitions

For the ACP pilot use `gpt-6.1-sol`, `medium`, one fresh session per
policy and repetition, identical settings, and no benchmark retries. Record
order, cache conditions, history availability and limits. Do not assume equal
cache warmth or that a fresh Adaptive session has learned from past work.
For manual runs follow the [capture protocol](reports/TRAJECTORIES.md#private-four-policy-acp-benchmark-archive)
including `--fixture-sha256` at registration. Never start a prompt if registration
fails. Keep **all** attempts, including failures and interruptions, outside Git.

```sh
rec=./target/debug/examples/trajectory
"$rec" --coder ./target/debug/coder --batch usage-repair-r01 verify
"$rec" --coder ./target/debug/coder --batch usage-repair-r01 observe usage-repair-r02
```

`verify` prints per-slot state even for incomplete batches. `observe` accepts
one or more batches, verifies all four policies and prints one JSON line per
policy. Attempts follow command-line order. It refuses mixed fixture or build
hashes, rehearsal and live profiles, different limits or images, reused sessions, missing metrics or ungraded evidence. Compare different
builds with **separate** reports. Do not remove failed trials to obtain a report.

- Compare correctness first. `logged_usd_per_success` divides total logged
  charges **including failed attempts** by passes, or is `null` for no passes.
- `logged_usd` uses Coder's journal, which can mix API-equivalent estimates and
  provider quotes (`provider_quotes` counts the latter). It is not an invoice.
- `cached_reads` and `writes` are recorded counters, not simulated reuse.
  Writes are totals, not inferred duration splits. For independent tier and
  duration checks use `cache_replay analyze --verify-lean` as documented in
  [offline replay](reports/TRAJECTORIES.md). Missing telemetry is not zero.
- `peak_input` is the largest submitted input in tokens; `provider_seconds`
  sums logged request latency, **not** end-to-end task wall time.

## Rust work-planner benchmark

[Architecture and research plan](../doc-for-agent/agent-plan.md) · [Protocol and width checks](planner/README.md) · [Example input](planner/example.json) · [CLI replay](work_planner.rs)

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example work_planner
./target/release/coder plan-work < benchmarks/planner/example.json
./target/release/examples/work_planner ./target/release/coder
```

This exercises the actual Rust CLI with a cleared environment, no API calls,
no dispatch and no Lean runtime. The numeric rows are synthetic conformance
cases, not speed measurements. `make benchmark` runs the driver; `make check`
independently compares all 48 observations in Lean and tests a free-merge mutation.
