# How Coder compares context policies

[Agent guides](README.md) · [Run a rehearsal](#run-a-rehearsal) · [Read the results](#read-the-results) · [Lab journal](../benchmarks/experiments/README.md)

**Can Coder spend less on a correct repair without making it slower?** We give
four independent workers the same broken Rust project. What changes is how
much of their earlier work they show the model on the next request.

![One prompt and one starter split into four separate sessions: Full, Core, Economic and Adaptive. Each completed repair faces the same public tests and 14 held-out checks.](../benchmarks/figures/matched-batch.svg)

> **First live pilot.** All four policies solved Usage Repair under Codex.
> None of the 23 projection decisions changed history. This short task verifies
> the live workflow but cannot establish a savings advantage. See the
> [measured results](../benchmarks/experiments/20261221T222112700Z-a83c6d87fb9f4f6f86c9a5a6978ab2a5/results.json)
> and [analysis](../benchmarks/experiments/README.md).

## Choose the task

The [versioned registry](../benchmarks/tasks/README.md) lists five tasks.
Three are validated. **001 · Usage accounting repair** is the default shown above.
**002 · Concurrent scheduler repair** asks workers to repair a shared queue,
including a race between cancellation and completion. It has seven public tests
and 16 held-out checks. **003 · Configuration migration** tests whether the
agent can replace a superseded requirement without forgetting unrelated ones.
The last two tasks are planned.
A draft prompt does not mean the task has a working grader.

```sh
./scripts/mbx-cargo build --locked --release --example trajectory
rec=./target/release/examples/trajectory
"$rec" tasks list
"$rec" tasks show 001
"$rec" tasks show 002
"$rec" tasks show 003
"$rec" tasks validate
```

These are offline commands. Check `runnable` in `show` and the task's version
and fingerprints under `identity`. A **task** is the problem; a **suite** is a
list of problems. Each problem still runs under all four policies. For example,
`--suite core` selects just `001`, not just the Core policy. `--suite repairs`
runs `001` and `002` separately, for eight attempts in total.

### What changes during a migration?

![One session advances through import, bridge, profiles, new UI and release. The same mixed file must give 8000 ms at the bridge and 7 ms after rollout.](../benchmarks/figures/migration-stages.svg)

In [Task 003](../benchmarks/tasks/README.md#task-003--configuration-migration),
each worker answers five prompts in the **same** session. The coordinator
saves the code after each answer. Milestone 4 reverses a rule from milestone 2,
but must preserve the profile behavior introduced in milestone 3. The grader
checks the four handoffs as well as the final public tests and 21 held-out
observations. Only a successful five-stage repair can enter the Pareto chart.

## What changes between workers?

Imagine that `cargo test` prints a long failure. The agent edits a file and the
next run passes. Should it keep sending the old failure on every request?

| Policy | How it handles the next request |
| --- | --- |
| **Full** · baseline | Send Coder's normal history, subject to its usual compaction rules. |
| **Core** | Shorten older, already-seen Bash output when a rule recognizes it as redundant or superseded. A later successful run can make an earlier failure eligible. |
| **Economic** | Compare keeping the reusable prefix with rewriting it. Under normal capacity, rewrite only if the next eight calls are forecast to cost strictly less. |
| **Adaptive** | Weigh the savings and the loss if work stops early. A fresh session starts with an eight-call assumption, so its first decisions may resemble Economic's. |

A shorter view does not erase the original evidence. The projection rules
protect user messages, tool ordering and fresh results. When space runs out,
capacity can override the economic preference. See the [policy rules and
limits](context-experiments.md#cache-first-and-economic-checkpoints).

### What stays fixed?

- **Task.** Every worker receives the same starter and prompt for the selected task.
  For example, the [Usage Repair prompt](../benchmarks/tasks/001-usage-repair/prompt.txt) asks for a repair
  without API or test changes. Each copy has the same five faults: double-billed
  cache reads, overlapping write durations, missing telemetry treated as zero,
  a price change at the wrong boundary and a payment counted twice after restart.
- **Worker.** One fresh Coder process, Agent Client Protocol (ACP) session, home
  and workspace per policy. The coordinator runs them in parallel. `team`
  carries lifecycle messages, not solutions. No benchmark retries.
- **Live configuration.** OpenAI Responses, `gpt-6.1-sol`, medium effort.
  Limits: 30 turns / 900 seconds for `001`; 50 turns / 1,800 seconds for `002`;
  five prompts of up to 14 turns sharing 2,400 seconds for `003`.
  The provider chooses what it
  actually caches. Matching settings does **not** guarantee equal cache hits.
- **Grading.** After the ACP writer stops, the grader checks the protected files
  and runs public tests and a [separate API probe](../benchmarks/tasks/001-usage-repair/probe.rs)
  on a fresh copy. The probe is public in this repository but absent from each
  worker's container. The grader checks behavior, not whether the patch looks
  like the reference solution.

## Why count cache hits?

Suppose the next request repeats a prefix the provider can reuse. Rewriting
that prefix might cut thousands of tokens and still raise the bill.

![Illustrative request: keeping 10,000 input tokens with 9,000 cached reads costs $0.0039. Rewriting to 6,000 uncached tokens costs $0.0130.](../benchmarks/figures/cache-cost.svg)

**Illustration, not a measured result.** At the [bundled base rates](../src/catalog/openai.json)
for `gpt-6.1-sol`, a million uncached input tokens cost $2, cached reads $0.10
and output $10. Both requests generate 100 tokens and have no writes.

| Choice | Uncached input | Cached reads | Output | Total |
| --- | ---: | ---: | ---: | ---: |
| Keep | 1,000 × $2/M | 9,000 × $0.10/M | 100 × $10/M | **$0.0039** |
| Rewrite | 6,000 × $2/M | 0 | 100 × $10/M | **$0.0130** |

The rewrite costs **$0.0091 more on this request**. It might still pay off if
many later requests reuse the shorter prefix. That is why the experiment
measures the whole task, including output, writes, recovery and any retries.
Use the applicable price tier for each request. A measured zero means a cold
read; absent telemetry means **unknown**. See [usage and pricing](../doc-for-human/pricing.md).

## Run a rehearsal

On macOS, use a non-root account, Rust and Cargo, `team`, the Docker CLI and
an existing default Colima profile with the Docker runtime. Docker Desktop is
not required. Run from the checkout root and choose a new batch label each time.

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example trajectory
rec=./target/release/examples/trajectory
batch=colima-demo-01
"$rec" --batch "$batch" lab --task 001
"$rec" --batch "$batch" verify
"$rec" --batch "$batch" observe
```

**No paid inference.** `lab` may download the pinned Rust image. It starts
Colima if needed and creates a private `team` hub. The host runs Coder. Each
Bash command runs in a disposable networkless container; only that worker's
candidate directory persists between commands. The grader uses a separate
read-only source snapshot. Neither needs the host's credentials or archive.

The lab releases resources it acquired and leaves borrowed resources alone.
For a fast local check without Colima, run `make benchmark`. For prerequisites,
manual operation and the separate **paid** mode, see the [operator guide](../benchmarks/README.md#colima-bootstrap-run-and-teardown).
A live spending guard applies to **each** worker before a request and can
overshoot on its final response.

### What the clock measures

![Two scripted lab batches. With Colima running the whole process took 14.21 seconds. With Colima stopped and the image missing it took 45.67 seconds, including 40.16 seconds before dispatch.](../benchmarks/figures/colima-timeline.svg)

These are two observations, one per setup, from the [running-profile journal](../benchmarks/experiments/20261221T183222330Z-708b8698e47f447a8b57b0f068b2b02b/journal.jsonl)
and the [stopped-profile journal](../benchmarks/experiments/20261221T183302585Z-12de3f434b1243e59d683b0f740bebe0/journal.jsonl).
The middle interval includes grading and runtime release. It is **not** a model
latency measurement. Use the right clock for the question:

| Question | Clock |
| --- | --- |
| How long did the whole lab take? | `experiment_started` → `scratch_removed` in the lab journal. The four workers overlap. |
| How long did one agent take? | `wall_ms` from prompt dispatch through the ACP reply, including tool use but excluding grading. |
| How long did provider requests take? | `usage.provider_seconds`, summed within that attempt. In a rehearsal this times the local server. |

## Read the results

Open a [sample versioned results file](../benchmarks/experiments/20261221T210756115Z-0742b7f719bc47ab978e015983553055/results.json).
Start with `live`. If it is `false`, even a nonzero `logged_usd` comes from
scripted usage, not a payment. Then ask three separate questions:

| Question | What to look for |
| --- | --- |
| Can I replay the work? | `recorded: true` means the archive passed the request, response, tool and terminal-event checks. |
| Can I account for it? | `accounted: true` means usage records match successful responses and have the required telemetry. Logged USD can mix estimates and provider quotes. It is not an invoice. |
| Did the repair work? | Only `grade: passed` counts. `failed` means a scored rejection. `interrupted` means the agent did not finish. `unscored` means grading could not establish an outcome and blocks comparison. |

A failed repair can have a perfectly valid archive. **A successful `verify`
command does not mean all four repairs passed.**

### Read the Pareto chart

![E001: Full was cheapest and Economic fastest. Each was both cheaper and faster than Adaptive and Core.](../benchmarks/experiments/20261221T222112700Z-a83c6d87fb9f4f6f86c9a5a6978ab2a5/pareto.svg)

**Look toward the lower left.** Moving left means less time; moving down means
lower API-equivalent cost. A successful repair is on the frontier if no other
success is at least as good on both axes and strictly better on one. Exact ties
share a marker. The steps connect observed choices, not extra measurements.

In E001, switching from Full to Economic bought **1.700 seconds** for an extra
**$0.000970**. Neither dominated the other. Both dominated Adaptive and Core.
This is one observation per policy, with no history rewrites. It is not evidence
that either policy usually wins. [Reproduce the chart](../benchmarks/README.md#pricetime-pareto-chart)
without provider access.

The chart excludes failed and interrupted attempts from the frontier, **not**
from spending. Use the calculation below for repeated experiments.

### Compare repetitions

Use a new batch for each repetition. Keep the fixture, Coder build, image,
limits and mode fixed. Once two batches exist, compare them without inference:

```sh
"$rec" --batch colima-demo-01 observe colima-demo-02
```

1. **Correctness first.** Report passes out of attempts, including interruptions.
   Investigate any lost obligation or context overflow before claiming savings.
2. **Cost per success.** For each policy, divide total logged charges across
   **all** attempts by the number that passed. For example, two passes at
   $0.40 and $0.50 plus a failed $0.30 attempt give **$1.20 ÷ 2 = $0.60**
   per success, not $0.45. With no passes the result is `null`.
3. **Speed and context.** Compare median `wall_ms` on matched successful
   attempts against Full. Report the number of pairs. Use `peak_input`, cache
   reads, writes, output and tool calls to explain differences, not as substitutes
   for cost. A projection event is not proof that anything was shortened.

Repeat across tasks before choosing a default. A two-request scripted repair
cannot tell us how a policy behaves on a long debugging session or whether
Adaptive benefits from prior completed tasks.

## What survives cleanup?

| Location | What it keeps |
| --- | --- |
| [Timestamped experiments](../benchmarks/experiments/README.md) | A sanitized `results.json` and append-only `journal.jsonl` per experiment. Review before sharing. |
| `${CODER_HOME:-$HOME/.coder}/benchmark-trajectories/<batch>/` | Private sealed trajectories, grader receipts, `submissions.json` and the `experiment.json` link to the timestamped record. Never publish this directory. |

Cleanup checks the sealed copies against the originals before removing the
batch's duplicate `work/` directory. If verification or persistence fails,
**keep the originals**. Follow the [recovery protocol](../benchmarks/reports/TRAJECTORIES.md#private-four-policy-acp-benchmark-archive)
after the writers stop. Do not delete an incomplete attempt to improve a result.
