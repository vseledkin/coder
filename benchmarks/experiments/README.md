# Laboratory journal

The [lab runner](../trajectory/lab.rs) writes one directory per coordinated
experiment. The path `benchmark/experiments/` points here as well. Directory
names start with the UTC record creation time (`YYYYMMDDTHHMMSSmmmZ`) and a
random ID. Each attempt also carries its original start timestamp, so importing
a prior rehearsal does not change when the measurements were taken.

- `journal.jsonl` is an append-only sequence of timestamped lifecycle events.
  A blocked teardown leaves the originals in place. Repeated teardown appends
  events, never a replacement journal.
- `results.json` is a write-once numeric and categorical report. It identifies
  the task, model, effort, fixture, Coder build, image, limits, grades, public
  and held-out checks, usage, wall time and archive status. `live: false` means
  the provider replies and usage were scripted. Never rank policies from these
  measurements. Logged costs are not invoices.
- `pareto.svg` and `pareto.json` compare successful repairs within a verified
  live batch. The [offline generator](../README.md#pricetime-pareto-chart)
  also works on eligible historical reports without changing their journals.
- The private batch's `experiment.json` links back to this directory. Keep
  personal paths, raw sessions, logs, transcripts, candidate code, private notes
  and credentials out of this tree. Review reports before sharing. The runner
  never commits, uploads or expires records.

## 2026-12-21 — Colima isolation and retention

**Question:** Can an isolated rehearsal finish without leaving duplicate
workspaces, while preserving independently replayable sessions and grades?

**Setup:** macOS ARM64, Colima default Docker profile, Linux ARM64 Rust 1.100.1,
scripted loopback provider, four concurrent Coder ACP sessions per repetition.
A synthetic isolation probe checked that the worker had only loopback networking,
no effective capabilities, no provider credential or Docker socket, and could
not read the sibling workspace, archive or grader markers. Only the workspace
change survived between containers.

| UTC record | Condition | Outcome |
| --- | --- | --- |
| [18:31:59](20261221T183159045Z-6cb24397ee3a4918bbf93454c93b81b8/results.json) | Import and teardown of an existing rehearsal | Sealed evidence still verified after removing scratch. |
| [18:32:22](20261221T183222330Z-708b8698e47f447a8b57b0f068b2b02b/results.json) | Running Colima and cached image | Both borrowed resources remained available. |
| [18:33:02](20261221T183302585Z-12de3f434b1243e59d683b0f740bebe0/results.json) | Stopped Colima and missing native image | Bootstrap pulled the pinned image. Teardown released the image and stopped the VM. |

**Result:** 12 sealed attempts, 14/14 held-out checks on each scripted repair.
All three batches could be compared with Colima stopped. No paid requests.
This establishes workflow behavior, not autonomous repair quality or savings.

## 2026-12-21 21:07 UTC — Task registry rehearsal

The [first versioned report](20261221T210756115Z-0742b7f719bc47ab978e015983553055/results.json)
records task `001`, version 1, from `run --suite core`. All four local scripted
workers passed. The [lab journal](20261221T210756115Z-0742b7f719bc47ab978e015983553055/journal.jsonl)
records preservation and cleanup. The schema 2 identity matched `tasks show 001`;
comparison with an unversioned batch was refused. This exercised task selection,
not live inference. See the [registry](../tasks/README.md) for versioning rules.

## 2026-12-21 21:39 UTC — Local compiler reuse

[Measurements](20261221T213908963Z-e5b0cc71-9d30-46d0-9ed1-32d8c627efd8/results.json) · [Journal](20261221T213908963Z-e5b0cc71-9d30-46d0-9ed1-32d8c627efd8/journal.jsonl) · [Reproduce](../../doc-for-human/build-acceleration.md#reproduce-the-comparison)

`make mbx-benchmark` produces a separate `build-reuse-v1` schema, **not** a
policy batch. Its five phases record fresh-target wall time, individual worker
durations and selected MBX counters. The local warm pair took 7,470 ms versus
23,287 ms for the ordinary Cargo pair. Both workers reported 350 hits each.
The cold single build took longer than plain Cargo. No inference or grading
was timed. Preserve incomplete journals as well as completed trials.

## 2026-12-21 21:57 UTC — MBX default and Rust 1.100.1

The [first control](20261221T215711621Z-b5eba3ee-b64f-4c10-b515-487b82cde431/results.json)
failed. The standalone runner launched the selected Cargo directly but resolved
`rustc` in a dependency with its own Rust 1.83.0 pin. The runner now selects
the compiler alongside Cargo for both arms before changing directories. No
additional compiler was installed. In the [completed retry](20261221T215743795Z-4a39fba8-12cf-4803-b2ab-62bb89f63ad7/results.json),
Cargo and rustc were 1.100.1 and MBX was 2.5.1. Each warm worker reported
350 hits. Both [failed](20261221T215711621Z-b5eba3ee-b64f-4c10-b515-487b82cde431/journal.jsonl)
and [successful](20261221T215743795Z-4a39fba8-12cf-4803-b2ab-62bb89f63ad7/journal.jsonl)
trials retained their journals and removed temporary build storage.

## 2026-12-21 22:21 UTC — E001, first live Codex pilot

[Isolated rehearsal](20261221T221836958Z-2acfa0f86d774fbb9e3b8a3179545ca5/results.json) · [Live results](20261221T222112700Z-a83c6d87fb9f4f6f86c9a5a6978ab2a5/results.json) · [Live journal](20261221T222112700Z-a83c6d87fb9f4f6f86c9a5a6978ab2a5/journal.jsonl)

Usage Repair `001` v1, `gpt-6.1-sol`, medium reasoning, shared Codex
login. One independent attempt per policy, 30 turns or 900 seconds, no
benchmark retries. Each pre-request guard was $12.50 ($50 combined nominal,
not a hard cap). All four workers passed the public tests and 14/14 held-out
checks. All four archives verified after teardown.

| Policy | Requests | Input | Cached reads | Output | Wall time | Logged API-equivalent USD |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Full | 7 | 25,479 | 17,122 | 2,112 | 57.094 s | 0.039546 |
| Core | 7 | 20,405 | 11,183 | 3,308 | 80.129 s | 0.052642 |
| Economic | 8 | 25,995 | 17,192 | 2,119 | 55.394 s | 0.040516 |
| Adaptive | 8 | 28,758 | 18,413 | 2,520 | 67.017 s | 0.047732 |

![E001 price–time plot: Full and Economic form the observed frontier.](20261221T222112700Z-a83c6d87fb9f4f6f86c9a5a6978ab2a5/pareto.svg)

[Frontier data and source digest](20261221T222112700Z-a83c6d87fb9f4f6f86c9a5a6978ab2a5/pareto.json).
Full was the cheapest success; Economic was 1.700 s faster for $0.000970 more.
Both were faster and cheaper than Adaptive and Core in this single batch.

30 measured requests, 100,637 input tokens including 63,910 cached reads,
zero reported cache writes and 10,059 output tokens. No provider price quotes.
All requests were below the long-context tier. Lean `VerifyUsage.lean` replay
of the measured partitions at $2/$0.10/$10 per million uncached input/cached
read/output tokens returned $0.180435 before per-request rounding. The logged
total was $0.180436 ($0.045109 per success), not a Codex invoice.

**No history rewrites occurred.** The 7 Core, 8 Economic and 8 Adaptive
projection records all had empty changes, equal before/after token estimates
and no fallback. The timing and cost differences cannot establish savings
from rewriting context. Choose a longer validated task with naturally stale
or repeated evidence before ranking policies. Do not pad this task.

## 2026-12-21 22:57 UTC — Task 002 isolated rehearsal

[Results](20261221T225700462Z-05cc8a8edcdd4e20923a381dfdb6a9d0/results.json) · [Journal](20261221T225700462Z-05cc8a8edcdd4e20923a381dfdb6a9d0/journal.jsonl)

Four parallel ACP workers applied the scripted reference repair in Colima.
All passed the public tests and 16/16 held-out checks with the `002` v1
limits (50 turns / 1,800 seconds). The four sealed archives and accounting
verified after teardown. Scratch was removed and the owned runtime released.
No live inference or Pareto ranking: this checks the laboratory, not whether
a model solves the scheduler or changes its context.

## 2026-12-21 23:12 UTC — E002, live Concurrent Scheduler

[Results](20261221T231209140Z-80771d1aa5394ea78a645790657b5ea4/results.json) · [Journal](20261221T231209140Z-80771d1aa5394ea78a645790657b5ea4/journal.jsonl) · [Frontier data](20261221T231209140Z-80771d1aa5394ea78a645790657b5ea4/pareto.json)

Task `002` v1, four parallel ACP workers, `gpt-6.1-sol` with medium reasoning
and shared Codex authentication. Each worker had 50 turns, 1,800 seconds and
a $12.50 pre-request guard ($50 combined nominal, not a hard ceiling). No
benchmark retries. All four passed the public tests and 16/16 held-out checks.
All archives and accounting verified after teardown.

![Full was the only nondominated result in the E002 scheduler batch.](20261221T231209140Z-80771d1aa5394ea78a645790657b5ea4/pareto.svg)

| Policy | Requests | Input | Cached reads | Output | Wall time | Logged API-equivalent USD |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Full | 5 | 19,137 | 10,978 | 1,504 | 38.171 s | 0.032455 |
| Core | 6 | 27,434 | 18,279 | 2,332 | 55.584 s | 0.043458 |
| Economic | 6 | 26,850 | 18,001 | 2,319 | 54.213 s | 0.042687 |
| Adaptive | 5 | 19,530 | 11,204 | 1,543 | 40.551 s | 0.033203 |

22 requests, 92,951 input tokens including 58,462 cached reads (62.90%),
zero reported writes, 7,698 output tokens and no provider quotes. All requests
were below the long-context tier. Lean `VerifyUsage.lean` repriced the measured
partitions at $0.1518042 before per-request rounding. Logged total: $0.151803
($0.03795075 per success), not a Codex invoice.

**Full was cheaper and faster than the other three in this batch.** The task
needed only five or six calls per worker. All 17 projection records showed
unchanged token estimates, no edits, no fallback and no deferred changes
(14 `no_conflict`, three `no_evidence`). Neither E001 nor E002 demonstrated
history rewriting. Do not infer a policy advantage from single attempts or
pool different tasks. A future task should require revisiting earlier evidence
across multiple verification rounds, not merely allow more turns.

## 2026-12-21 23:26 UTC — Task 003 staged Colima rehearsal

[Results](20261221T232622992Z-75851180fe3f4966b78e0641d359f6e0/results.json) · [Journal](20261221T232622992Z-75851180fe3f4966b78e0641d359f6e0/journal.jsonl) · [Rollout contract](../tasks/README.md#task-003--configuration-migration)

All four scripted ACP workers completed five prompts in one session each,
including the change from legacy-first to modern-first alias precedence.
Each passed four historical checks, the public tests and 21/21 final checks.
The lab verified all four archives and retained 16 intermediate snapshots
privately. Runtime resources and duplicate workspaces were released. No live
provider requests or Pareto chart: these were scripted reference submissions,
not measurements of autonomous context savings.

## 2026-12-21 23:42 UTC — E003, live Configuration Migration

[Results](20261221T234252006Z-fc912faf37df4b24bb380ba50ac55c9a/results.json) · [Journal](20261221T234252006Z-fc912faf37df4b24bb380ba50ac55c9a/journal.jsonl) · [Frontier data](20261221T234252006Z-fc912faf37df4b24bb380ba50ac55c9a/pareto.json)

Task `003` v1, `gpt-6.1-sol`, medium reasoning, shared Codex login. Four
parallel ACP workers each used a single session across five prompts, up to
14 turns per prompt and 2,400 seconds total. One pre-request guard of $12.50
per session ($50 combined nominal, not a hard cap); no benchmark retries.
All four passed every historical checkpoint, the public tests and 21/21 final
checks. All archives and 16 private intermediate submissions verified after
teardown. The owned Colima runtime stopped and duplicate scratch was removed.

![Adaptive is the only nondominated result for E003.](20261221T234252006Z-fc912faf37df4b24bb380ba50ac55c9a/pareto.svg)

| Policy | Requests | Tools | Input | Cached reads | Output | Peak input | Wall time | Logged API-equivalent USD |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Full | 19 | 14 | 231,538 | 204,098 | 8,451 | 25,819 | 205.987 s | 0.159800 |
| Core | 19 | 14 | 244,867 | 215,537 | 8,953 | 27,675 | 213.859 s | 0.169744 |
| Economic | 21 | 16 | 292,014 | 261,999 | 9,113 | 28,209 | 218.465 s | 0.177361 |
| Adaptive | 18 | 13 | 196,943 | 171,019 | 7,683 | 24,292 | 184.222 s | 0.145778 |

77 requests, 965,362 input tokens including 852,653 cached reads (88.32%),
zero reported writes, 34,200 generated tokens and no provider price quotes.
All requests were below the long-context tier. Lean `VerifyUsage.lean` returned
$0.6526833 before per-request rounding. The ledger recorded $0.652683 total
($0.16317075 per success), not an invoice or a measure of plan quota.

**Adaptive alone was on the observed frontier:** $0.014022 cheaper and 21.765 s
faster than Full. It used one fewer request and generated 768 fewer tokens.
One attempt per policy does not establish a repeatable advantage.

**No history changes.** The 58 projection records (19 Core, 21 Economic,
18 Adaptive) had identical before/after estimates, no edits, no fallback and
no deferred changes (55 `no_conflict`, three `no_evidence`). The longer task
did not exercise rewriting. Across those three workers, all 43 tool commands
were distinct within their respective session. Of these, 24 contained
`cargo test`, all with shell separators or newlines. None of the 43 matched
the [standalone Cargo rule](../../src/agent/context/core.rs). This rules out
both exact-repeat opportunities and simple Cargo progress removal in this
sample, not the potential value of context projection in other tasks.

Before another live batch, test whether independently delimited build output
can be recognized safely on offline replay. Do not assume the exit status of
a compound shell command proves that an earlier build or test succeeded.
