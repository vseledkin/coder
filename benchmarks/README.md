# Coder context benchmarks

Run from the repository root with Rust and Cargo:

```sh
make benchmark
```

This runs the offline request replay, cache simulation tests, four-policy ACP
archive drill and usage-repair calibration. The drill starts real local Coder
processes against loopback responses. No provider credentials or paid requests
are needed. Cargo may need to fetch locked dependencies on a fresh checkout.
For just the calibration, with a single JSON result on stdout:

```sh
cargo run --quiet --locked --example usage_repair -- check
```

The existing [CI conformance job](../.github/workflows/verification.yml) runs
these checks on pushes and pull requests targeting `master`. Reproduce its
independent proof comparisons with `make lean-verify-model` and
`make lean-verify-implementation-conform-to-model`. Do not interpret synthetic
provider timings, charges or responses as evidence of autonomous performance.

## What lives here

| Tool | Purpose |
| --- | --- |
| [usage_repair](usage_repair.rs) | Create matched workspaces and grade the [repair task](usage-repair/prompt.txt). |
| [trajectory](trajectory.rs) | Register, seal, verify and compare [private ACP attempts](reports/TRAJECTORIES.md#private-four-policy-acp-benchmark-archive). |
| [cache_replay](cache_replay.rs) | Analyze a journal, reprice with Lean, or run [offline counterfactuals](../verification/README.md). |
| [context_bench](context_bench.rs) | Scripted unit replay against Coder's private request builder. |
| [context_once](context_once.rs) | [Single-decision](reports/ONE_CALL.md) and [structured](reports/STRUCTURED.md) trials; loopback unless `--live`. |
| [context_compare](context_compare.rs) | Older [five-policy selection trial](../doc-for-human/context.md#compare-the-five-policies). **Live requests** when invoked. |

Cargo example names are stable. `target/{debug,release}/examples/` contains
build outputs only. The production context controller stays in `src/`, its CLI
regression tests in `tests/cli/`, and proofs in the shared `verification/` package.

## Usage repair: reproduce a trial

The dependency-free [reference crate](usage-repair/reference/) uses Coder's
input partition algorithm, a synthetic two-tier rate card and a snapshot ledger.
The generator seeds five regressions: double billing reads, overlapping extended
writes, treating absent telemetry as cold, switching price at the threshold
and replaying an already settled payment. `check` compiles the reference,
broken starter and five individual mutants. The first five of 14 [held-out
observations](usage-repair/probe.rs) distinguish those defects independently.
The [Lean contract](../verification/Coder/UsageRepair.lean) uses the shared
cache pricing kernel. The numbers are microcredits, not a model tariff.

```sh
cargo build --locked --bin coder --example usage_repair --example trajectory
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
from untrusted code. This toolkit does not launch autonomous inference.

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

For the planned ACP pilot use `gpt-6.1-sol`, `medium`, one fresh session per
policy and repetition, identical settings, and no benchmark retries. Record
order, cache conditions, history availability and limits. Do not assume equal
cache warmth or that a fresh Adaptive session has learned from past work.
Follow the [capture protocol](reports/TRAJECTORIES.md#private-four-policy-acp-benchmark-archive)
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
hashes, reused sessions, missing metrics or ungraded evidence. Compare different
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
