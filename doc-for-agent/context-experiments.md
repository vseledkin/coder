# Context policy experiments and trace analysis

[Agent guides](README.md) · [Policy options](../doc-for-human/context.md#choose-a-context-policy) · [Benchmark methodology](context-benchmark.md)

## Build the comparison tools

Use the build that contains the feature, not an older installed `coder`:

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example context_compare
./target/release/coder --context-policy marked -p 'Review this approach: ...'
```

## Note handling

For the four note-based policies, the model can finish a reply with `⏮Tests pass. Preserve input order.⏭`.
Only one nonempty, non-nested suffix in completed **assistant** text is eligible.
User and tool text cannot supply an annotation. Coder does not request hidden
reasoning. Accepted notes are assistant messages, not instructions or grants.
Malformed, missing or oversized notes leave the original exchange in context.
The newest tool calls and results reach the model together before they can be
replaced. Parallel calls are one batch, not separate summarization requests.
With projection active, queued input is delivered between requests instead of
steering an in-flight response. Changing policy or editing a saved prefix
invalidates its projection. This is a lossy view, not a deletion mechanism:
transcript, journal and trace files may contain original content. Ordinary
compaction can still replace history for the original policies; recall does not recover older snapshots.

## Cache-first and economic checkpoints

These opt-in policies use the same narrow Bash evidence rules as Core, **not**
a model-written summary. They do not change `full`, the installed Coder, or
the configured provider. For example, in a trusted checkout:

```sh
./target/release/coder --context-policy adaptive --effort low --allow-bash
./target/release/coder memory | jq .cache
```

`--allow-bash` enables unsandboxed commands. A live session consumes provider
requests. The new modes leave user messages, calls, IDs, ordering, fresh
results and unknown evidence intact. A deterministic checkpoint changes only
eligible older result bodies. The original transcript is still sensitive.

* `cache-first` freezes the last validated request. It can project already
  consumed evidence in a new suffix before submission but will not shorten
  previously submitted history for an economic reason. Normally the newest
  result has not yet been consumed and passes through unchanged. Expect few
  reductions in a simple sequential session.
* `economic` compares eight demands including the next one. The first keep
  quote uses the previous measured reads and estimated new tail. Reset is
  cold. Seven repeats assume full reads on each branch. All calls use their
  own input tier and previous output length. These are scenarios, not promised
  hits. Nonzero writes, unknown reads, missing prices and ties defer voluntary
  rewrites. A deterministic checkpoint has no summary-generation charge.
* `adaptive` combines the Cache-First suffix rule with the same price model,
  using up to 128 recent successfully completed adaptive task lengths in this
  session, a prior of eight calls, and a cap of 32. It accepts a rewrite only
  when expected savings strictly exceed expected downside (risk weight 1).
  Each stopping time contributes its own loss. Without past samples this
  starts as an eight-call forecast. Task lengths are not correctness grades.

All three prefer a smaller eligible projection under input pressure. If no
safe view fits the configured limit they stop with `context_full` instead of
starting automatic summary generation. A provider overflow also stops. Explicit
manual compaction is separate. If the model needs omitted evidence, a standalone
`⏮RECALL⏭` without tools can restore the current canonical transcript for one
request, at most once per task, subject to limits. The extra call is billed
normally; the native forecast does not predict future recovery or retry costs.
Switch to `full` for a manual replay. A changed prefix, invalid anchor or route
mismatch cannot authorize a speculative rewrite.

`memory` shows the last completed projection and content-free `.cache` data.
`policy` identifies the mode. For a priced decision `samples` is the common
denominator and `additional_calls` is the sum of future calls over those samples.
`keep_sum_picousd`, `reset_sum_picousd` and `downside_sum_picousd` are forecast
**sums** including output. Divide by `samples` and by 10¹² for mean dollars.
`risk_weight` is 0 for economic and 1 for adaptive. `recall` identifies a
restored request. These fields are estimates, not ledger entries or invoices.

## Try Core on your own task

Use a trusted, preferably disposable checkout. `--allow-bash` grants **unsandboxed**
shell access as your user. These examples use your configured model and can incur
provider charges. The example is a review, not an instruction to edit files.

```sh
./target/release/coder --effort low --context-policy core --allow-bash \
  -p 'Review src/usage/partition.rs for overflow and double counting. Check the relevant tests, then reread the file to verify your conclusion. Do not modify files.'
./target/release/coder sessions list
./target/release/coder memory SESSION_ID
./target/release/coder trace SESSION_ID --verify
```

For interactive use omit `-p` and its argument. For another project run the
absolute path to the built binary from the target directory. Core does not add
model calls, but a tool-using task takes multiple model turns. A one-shot text
prompt without a tool history will not shrink. No shell access is needed for
`memory` or `trace`. For standalone tasks use `memory --task DIR`.

**What changes:** Core works from the current unprojected transcript before
each request. It keeps the native message structure, user constraints, assistant
text, calls, result IDs, and the most recent unconsumed batch. It can shorten
older Bash results when a replacement saves both characters and bytes:

- `duplicate`: identical successful output of the same literal command, apart
  from the final exit timing. The newest copy is the evidence.
- `superseded`: a later successful `cat path` of the same simple literal path
  returned different text. An edit command alone is not evidence of new contents.
- `resolved`: a later successful invocation of the same simple Cargo build,
  check, test or Clippy command replaces an earlier failure's detail, **not**
  its exit status. This is an observation, not proof that a bug is fixed.
- `progress`: remove recognized compilation progress and passing test lines in
  successful Cargo output, retaining other lines and the exit trailer.

No model notes, automatic file reads or hidden retrieval calls. These are
heuristics on editable observations, not verified filesystem state. A program
could print progress-like text; use Full for forensic work or if you need every
line. Dangling or ambiguous call IDs trigger full replay. Unrecognized, killed
or truncated results are not used as replacement evidence.

`memory` prints JSON for the **last completed host-projected request**, not a projection
of future inputs. `item` and `evidence` are one-based transcript positions at
that request, not provider call numbers. `original_tokens` and `projected_tokens`
are history estimates (roughly four characters/token), not billed usage.
`changes: []` is normal when there is no eligible evidence. `--json` includes
the report in `context_projection` events. Keep raw traces private. To recover
unprojected history on the next request, use
`./target/release/coder --resume SESSION_ID --context-policy full`.
Normal transcript edits, provider conversion and compaction still apply.


## Why Core may keep a longer prompt

A repeated prefix can be cheaper than a shorter cold prompt. Core keeps a
constant cache instruction in each normal request. Changing estimates stay
out of the prompt. Inspect `./target/release/coder memory SESSION_ID | jq .cache`.

- `previous_cached_tokens` and `previous_write_tokens` describe **previous**
  usage. `null` is unknown, not a measured zero.
- `keep_input_picousd` and `rewrite_input_picousd` are estimated input charges
  in trillionths of a dollar. Divide by 10¹² for USD. They are scenarios, not
  invoices or measured savings. The first assumes the previous reads recur;
  the second assumes a cold rewrite. Both use the relevant model price tiers
  and approximate new history size. No extra note generation is requested.
- `preserve` means the rewrite lost or tied. `unpriced` protects the reusable
  prefix when evidence is missing or writes need a separate forecast.
  `rewrite` means the estimated input charge was strictly lower. `capacity`
  allows shortening to fit the context budget. `deferred_changes` counts
  edits withheld from the prefix. `no_conflict` means no new edit there;
  `no_evidence` means no matching reusable snapshot was established.

The guard requires a matching session, route, instructions and reproducible
prior projection. Never assume a hit from matching text: the provider can
expire or reroute the request. The adapter compares native history, not final
token IDs. For total cost compare actual usage over the entire successful task,
including cache writes, retries, summaries, output and recovery.

## Inspect a trajectory

[Compare the five offline trajectories](../benchmarks/reports/TRAJECTORIES.md) before running a live trial.

```sh
./target/release/coder trace SESSION_ID
./target/release/coder trace SESSION_ID --request 3
./target/release/coder trace SESSION_ID --verify
```

Use `--task DIR` instead of `SESSION_ID` for `run-session`. The request is the
actual provider body, not a simulated prompt. `--json` tasks also report
`context_projection` (asked, accepted, range and size estimate) and
`context_recall` events. Keep raw sessions, requests and outputs private.

## Rehearse the four-policy benchmark

See the [illustrated experiment guide](context-benchmark.md) for the four-worker
setup, a cache-cost example and timing data from two Colima rehearsals.

Run `make benchmark` from the checkout for an offline check. To keep a
rehearsal for inspection, use a new batch name each time:

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example trajectory
rec=./target/release/examples/trajectory
"$rec" --batch rehearsal-r01 run
"$rec" --batch rehearsal-r01 verify
"$rec" --batch rehearsal-r01 observe
```

The coordinator starts Full, Core, Economic and Adaptive in separate Coder
sessions. A local server supplies a scripted Rust repair. No provider credentials
are needed. Expect four sealed archives with `recorded` and `accounted` true
and `grade` set to `passed`. Verification checks evidence, not task success.
The rehearsal tests the workflow, not which policy performs best.

On macOS with the default Colima Docker profile, use `"$rec" --batch colima-test-01 lab`
to bootstrap isolation and clean up owned resources automatically. Both commands
keep [timestamped results and a laboratory journal](../benchmarks/experiments/README.md).
[Teardown](../benchmarks/README.md#colima-bootstrap-run-and-teardown) preserves verified
archives and candidate submissions while removing duplicate workspaces.

Archives stay under `${CODER_HOME:-$HOME/.coder}/benchmark-trajectories/`.
Keep them private. For matched repetitions, Docker isolation and the separate
**paid** `--live` mode, see the [benchmark guide](../benchmarks/README.md).

## Compare the five policies

The [Rust runner](../benchmarks/context_compare.rs) invokes the specified Coder
binary with Bash disabled. It uses three messages in each of ten fresh sessions:
a requirement, repeated failure diagnostics, then a choice of Rust patches.
These are adaptations of HumanEval 26 and 158, not an official benchmark score.
No generated patch is executed. The diagnostics are user messages, not tool
calls; this measures retention and patch selection rather than autonomous coding.

**This command submits live requests.** Supply your chosen provider, model,
effort and per-session USD threshold. The threshold is checked before each
request; one response can overshoot it. The runner stops on incomplete trials.

```sh
./target/release/examples/context_compare --coder ./target/release/coder \
  --provider "$PROVIDER" --model "$MODEL" --effort "$EFFORT" \
  --max-cost-usd "$SESSION_LIMIT"
```

Each JSON line gives the policy, task, session ID, success, wall time including
CLI startup, and cumulative usage and price estimates. Missing evidence is
`null`, not free. Compare correctness first, and compare latency and costs on
successful paired runs. Repeat to assess variance; cache reuse can affect costs.
