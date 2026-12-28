# Benchmark task registry

[Operator guide](../README.md) · [Illustrated methodology](../../doc-for-agent/context-benchmark.md) · [Registry file](registry.toml) · [Experiment records](../experiments/README.md)

A **task** defines the problem and how to grade it. A **policy** changes how
Coder manages history while solving it. A **suite** is an ordered list of task
IDs. A **batch** is one task tried under all four policies. The `core` suite
is not the `core` policy: selecting it still runs Full, Core, Economic and Adaptive.

| ID | Version | Task | Status | What it tests |
| --- | ---: | --- | --- | --- |
| `001` | 1 | [Usage accounting repair](001-usage-repair/prompt.txt) | **Validated** | Cached billing and restored totals |
| `002` | 1 | [Concurrent scheduler repair](002-concurrent-scheduler/prompt.txt) | **Validated** | Diagnostic evidence across interleaved failures |
| `003` | 1 | [Configuration migration](003-config-migration/milestones/1.txt) | **Validated** | Revised requirements and stale evidence |
| `004` | 1 | Repository-wide refactoring | Planned | Dependencies across crates |
| `005` | 1 | Extended development session | Planned | Retention across milestones |

`001` remains the default and the only member of `core`. The `repairs` suite
runs `001` and `002` in order. Select `003` explicitly. Tasks `004` and `005` are drafts.

### Task 002 · Concurrent scheduler

The [reference crate](002-concurrent-scheduler/reference/src/lib.rs) shares a
FIFO queue across workers. A new attempt invalidates the old lease. Cancellation
must preserve unrelated jobs; successful settlement emits exactly one event,
even when another worker races to finish. Draining events must not reopen IDs.

Seven public tests use ordinary calls, scoped threads and barriers, not sleeps.
The [held-out probe](002-concurrent-scheduler/probe.rs) takes 16 observations.
The first eight isolate duplicate admission, reversed dispatch, lost neighbors,
running cancellation, stale completion, retry order, duplicate notification
and replay on drain. The last two check concurrent outcomes, accepting either
legal winner but requiring a matching event. Calibration checks the reference,
the broken starter and every [single mutation](002-concurrent-scheduler/task.rs).
These checks sample behavior; they do not exhaust all thread interleavings.

### Task 003 · Configuration migration

![The same conflict must resolve differently before and after rollout.](../figures/migration-stages.svg)

Each worker gets one persistent session and workspace. `tasks show 003` displays
all instructions in order for review; dispatch sends only the next prompt after
`end_turn`. No checkpoint grade is sent to the worker. The API and grammar
are in the [reference crate](003-config-migration/reference/src/lib.rs).

| Handoff | New requirement | Graded against |
| --- | --- | --- |
| [1 · Import](003-config-migration/milestones/1.txt) | Convert legacy seconds and retries; preserve extensions | [Units and reload](003-config-migration/milestones/1.rs) |
| [2 · Bridge](003-config-migration/milestones/2.txt) | Legacy aliases win; disabled cache retains TTL | [Both key orders](003-config-migration/milestones/2.rs) |
| [3 · Profiles](003-config-migration/milestones/3.txt) | Merge partial profiles after resolving aliases within each layer | [Inheritance and bridge priority](003-config-migration/milestones/3.rs) |
| [4 · Rollout](003-config-migration/milestones/4.txt) | Modern keys now win even over malformed legacy values | [New priority](003-config-migration/milestones/4.rs) |
| [5 · Release](003-config-migration/prompt.txt) | Validate bounds, extensions and canonical round trips | [Public tests](003-config-migration/reference/tests/compatibility.rs) and [21 final observations](003-config-migration/probe.rs) |

The 70-turn ceiling is split evenly: 14 turns per prompt. Overrides use
`floor(turns / 5)`; fewer than five turns are rejected. No rollover. The
2,400 s deadline and any spending threshold span the session. Wall time
includes the handoffs and checkpoint capture, not subsequent grading.

The coordinator saves four private `checkpoint-N.json` snapshots (zero-based)
in each policy slot. Sealed receipts bind their digests. After stopping the
writer it checks each snapshot in a separate fresh grader. Success requires all
four checkpoint tests **and** final public and held-out tests. Only the count
`completed_prompts` and Boolean `checkpoints` are added to public results.
An interrupted worker receives no later prompt. The scripted rehearsal applies
one reviewed reference per stage; it is not evidence of autonomous performance.

## Inspect and validate

From the repository root:

```sh
./scripts/mbx-cargo build --locked --release --example trajectory
rec=./target/release/examples/trajectory
"$rec" tasks list
"$rec" tasks show 001
"$rec" tasks show 002
"$rec" tasks show 003
"$rec" tasks validate
```

These commands print JSON. They do not open a session, require `--batch`,
start Colima, or use a provider. `show` returns the prompt, metadata, whether
the task can run and its identity when backed by a driver. `validate` checks
metadata, suites, drivers and fingerprints, then runs the reference, broken
starter and each isolated mutation for every implemented or validated task.
`tasks validate --parallel` runs up to three independent calibrations at a
time, retaining registry order and a fresh build directory per fixture.
It executes repository Rust code locally: use a trusted checkout or isolated
CI runner. `make benchmark` includes this calibration.

The Rust executable **embeds** [registry.toml](registry.toml) and its task data.
Rebuild after edits. `./scripts/mbx-cargo run --locked --example trajectory -- tasks validate`
rebuilds as needed. A prebuilt binary does not read a replacement registry
from the current directory.

## Select a task or suite

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example trajectory
# Local scripted rehearsal. The default when --task is omitted is also 001.
"$rec" --batch demo-r01 run --task 001
"$rec" --batch demo-r01 verify
# Isolated scheduler rehearsal without inference.
"$rec" --batch scheduler-demo-r01 lab --task 002
"$rec" --batch scheduler-demo-r01 verify
# Five prompts per worker, still one batch.
"$rec" --batch migration-demo-r01 lab --task 003
"$rec" --batch migration-demo-r01 verify
# Isolated Colima rehearsal. Each suite member gets a BATCH-ID archive.
"$rec" --batch lab-r01 lab --suite core
"$rec" --batch lab-r01-001 verify
"$rec" --batch lab-r01-001 observe
```

- `run` and `lab` accept either `--task ID` or `--suite NAME`, not both.
  Use `001`, not `1`. Suite members run sequentially in registry order;
  the four workers for each member run concurrently. A failed operation stops
  the suite; no silent skips or automatic retries. Use fresh batch names.
- Before dispatch the runner resolves all members, checks their limits and
  rejects occupied batch slots. It never substitutes another task for an
  unavailable one. `--turns` and `--timeout-s` can lower, not increase, the
  configured bounds. `001` allows 30 turns / 900 s and `002` allows 50 turns /
  1,800 s. `003` allows 70 turns / 2,400 s. An override must fit **every** selected task, so `--suite repairs
  --turns 31` is rejected before dispatch.
- All examples above are scripted. For [live execution](../README.md#isolated-rehearsal-and-live-execution),
  approve the **entire suite** first. Each task adds four independent spending
  guards. A last request per worker can overshoot its threshold.
- Compare only repetitions of the same task and setup. For a second Colima
  suite named `lab-r02`, use `"$rec" --batch lab-r01-001 observe lab-r02-001`.
  Never pool different problems into one cost-per-success figure by accident.

## Identity and reproducibility

`fixture_sha256` covers the prompt, held-out probe and named starter files.
Staged tasks also bind every earlier prompt, checkpoint test and reference
mutation selector in order. Single-prompt fingerprints are unchanged.
The additional `definition_sha256` covers the serialized registry entry,
reference files, mutation rules, expected outputs and fixture digest. Pins in
`[pins]` use `ID-vVERSION`. Changing a grader answer or limit is a definition
change even if the broken project is byte-identical. These hashes identify
inputs, not proof that the grader covers every possible solution. Retain the
source revision and build information for exact reproduction.

New coordinated runs store the identity in each sealed `plan.json` under
`profile.task` and in the [schema 2 report](../experiments/20261221T210756115Z-0742b7f719bc47ab978e015983553055/results.json)
under `identity`. `observe` refuses mismatched versions or fingerprints.
Pre-registry reports remain schema 1 and are not retroactively labeled. They
can still be verified and compared to matching historical runs. Manual
`begin` and `seal` do not assert a registry identity.

## Add or revise a task

```mermaid
flowchart LR
  P[Planned: draft] --> I[Implemented: calibration only]
  I --> V[Validated: eligible to run]
  V --> R[Retired: historical only]
```

1. Add a unique three-digit ID, slug, positive version, title, description,
   difficulty, acceptance criteria, limits and `draft_prompt` to `[[tasks]]`.
   Do not invent a fixture digest or put a planned task in a suite.
2. Add reviewed sources under `tasks/ID-slug/`. Follow [task 001](001-usage-repair/task.rs):
   reference crate, fixed `prompt.txt`, `probe.rs`, mutations and independent
   expected results. The first probes must isolate the corresponding mutations
   in order. Extend [driver.rs](driver.rs) and the explicit adapter mapping in
   [registry.rs](registry.rs). TOML cannot load arbitrary paths or shell commands.
3. Set `implemented`, remove `draft_prompt`, and pin the computed starter
   fingerprint. Add the applicable Lean model, receipts and negative controls.
   Calibrate offline. Never weaken the oracle to admit a broken reference.
4. Review the definition digest, add its `ID-vVERSION` pin, mark `validated`,
   and add the ID to a suite if appropriate. The validator reports the
   calculated digest for a missing or changed pin. Check both Lean gates and
   rehearse before requesting any live budget.
5. For a changed published definition, increment the version and keep its
   previous pin and historical adapter. Never recycle an ID or overwrite a
   prior experiment. To retire a task, remove it from suites and change the
   default if necessary. Only one active entry per ID is allowed.
