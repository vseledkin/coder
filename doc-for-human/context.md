# Read the context ruler

[All guides](README.md)

The ruler shows input tokens in the latest request. Run `/usage` for cumulative session totals, including generated output.

## Choose a context policy

Use the build that contains the feature, not an older installed `coder`:

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example context_compare
./target/release/coder --context-policy marked -p 'Review this approach: ...'
```

The flag overrides `"context_policy"` in `config.json`. For `run-session`,
set it in the task config or pass the flag on every invocation. Policies
are experimental and use the **same configured provider and model**.

| Policy | What the next request sees |
| --- | --- |
| `full` (default) | Normal Coder history, including the existing compaction behavior. No annotations requested. |
| `marked` | One note per accepted exchange, in chronological order. |
| `rolling` | The latest accepted note replaces earlier notes. The model must restate any facts it still needs. |
| `hybrid` | Rolling notes plus original user input. A standalone `⏮RECALL⏭` without tools asks for one request with the unprojected session history, at most once per task. This consumes a model turn and can cost extra. |
| `selective` | Append notes only for new observations estimated at 256 tokens or more. The retained note must cost strictly less than half the removable exchange. Small observations remain unchanged. |
| `core` | Deterministic projection of older Bash results. No memory annotation or extra inference. |
| `cache-first` | Freeze the verified prefix and project only eligible new history, except under capacity pressure. |
| `economic` | Rebuild older Bash evidence only on a strict eight-call forecast win or capacity pressure. |
| `adaptive` | Cache-first plus continuation-weighted checkpoints with a downside penalty. |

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

### Cache-first and economic checkpoints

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

### Try Core on your own task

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


### Why Core may keep a longer prompt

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

### Inspect a trajectory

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

### Rehearse the four-policy benchmark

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

### Compare the five policies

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

## Read the markers

The context ruler shows how much of the model's window the last request
used. The used portion of the thin line turns amber at 70% and red at 90%.
A stronger background tint marks the reserve. By default, when input
gets more expensive inside the window, a thin vertical tick marks the price
boundary and the reserve ends there. Compaction starts at the beginning
of that reserve. The reserve label sits below the shaded cells. When the
reserve is close to the left edge, its label appears before the usage
count. A zero reserve hides the label.
After compaction or rewind, Coder estimates usage until the next
request. On small screens the ruler collapses to a percentage.

## Compare input rates

On models with two input rates, a soft green band marks request sizes
with the lower rate and a soft red band marks the higher rate. The filled
line still tracks usage. When space permits, the countdown also shows the
threshold, for example `2× input price >272k`. Crossing that threshold
changes the rate for the whole request. On ChatGPT plans the colors show
estimated API pricing. A flat rate, missing prices or a threshold outside
the full context window leaves the track neutral.

For GPT-6.3 Astra, the Standard API estimate uses the lower rate through
272,000 input tokens. At 272,001 tokens the higher rate applies to all
input in that request. When [Codex discovery](models.md#find-the-context-window-and-price-profile)
reports a 272k default and an 872k maximum, the ruler spans 872k and the
price changes about 31% across. The direct API’s 1.05M window puts the same
boundary at 26%. Both use the same [rate table](pricing.md#astra-rate-estimate).

```text
0▕──────────────────▏───────────────────────────────────────▏872k
                   │└─ 272,000 · price change and end of reserve
                   └── 255,616 · compaction threshold
```

Changing only the reserve moves its start and leaves the divider at 272k.
With an explicit earlier compaction threshold, the tick
marks the start of the reserve. For example, a threshold of 100,000
puts the reserve between 100,000 and 116,384. The color transition
stays at 272k. With early compaction disabled, the reserve ends at
the full window. Compact terminals shorten the price caption to
`2× above 272k` or `2× >272k` before hiding it.

## Why a greeting can use hundreds of tokens

An agent request includes Coder’s instructions, enabled tool schemas and
project context alongside your words. A recorded first turn illustrates
the difference.

| Request component | Tokens |
| --- | ---: |
| Coder instructions | 483 |
| Environment, project instructions and `hey` | 206 |
| Bash tool definition | 118 |
| Other input attributed to the response item | 2 |
| **Input shown on the ruler** | **809** |
| Generated answer | 13 |
| **Total for the call** | **822** |

These counts vary by model, project and settings. The reserve is space
set aside for generation. It does not count as input.

## Edit the transcript

In full-screen mode, `/context` opens the editable transcript and reports
whether it changed. Plain mode prints the transcript path. After an edit,
the ruler updates as soon as Coder loads the change. When a previous token
count is available, `/status` marks estimated context with `~` until the
provider reports usage again. Estimates never add to billed tokens. At 85%
of the context window Coder suggests trimming the transcript.

## Compact older messages

`/compact` asks the current provider for a structured summary of older
messages. **Summary requests consume tokens and can incur cost.** They use
the same credentials, cancellation and cost checks as the main task. They
have no tools and their text stays out of the displayed answer. The meter
counts summary calls separately from conversation turns. A completed
provider reply counts even when the model refuses or the returned content
cannot be used. A confirmed pre-send connection failure adds no model
call. If a summary may have reached the provider but no usage comes back,
Coder records an unknown charge rather than retrying it automatically.
A failed compaction still shows the expense of that attempt.
Silent summaries use the configured stream idle timeout. A rate-limit
error mentioning context size does not trigger a summary. Reordering
JSON object keys preserves saved usage estimates across clients. A
changed model or changed conversation invalidates the estimate.

## Configure automatic compaction

When the active input rate rises inside the window, Coder automatically
subtracts the reserve from the last lower-rate token count. For Astra,
272,000 − 16,384 = **255,616**. Above that estimate Coder tries to compact
before the next regular request. The ruler shows `256k to compact` in an
empty session. The full window stays visible. See
[all bundled thresholds](pricing.md#what-the-colored-bands-mean).

Without an increase inside the window, Coder uses the window minus the
reserve. Set `enabled` to `false` to use that fallback on any model.
Setting `threshold_tokens` selects a custom trigger unless `enabled` is
explicitly false. Coder caps the trigger at the window minus the reserve.
Add the following to `$CODER_HOME/config.json` before starting a session.

```json
{
  "compaction": {
    "enabled": true,
    "threshold_tokens": 100000,
    "reserve_tokens": 16384,
    "keep_recent_tokens": 20000,
    "model_overrides": {
      "openai-responses/gpt-6.3-astra": { "keep_recent_tokens": 30000 }
    }
  }
}
```

### Check your settings

Coder resolves overrides for the active `provider/model` before checking
the budget. A smaller window can change both the reserve and the trigger.

| Astra settings | Reserve | Compact above | End of reserve |
| --- | ---: | ---: | ---: |
| Direct API window of 1,050,000 tokens | 16,384 | 255,616 | 272,000 |
| Codex maximum of 872,000 tokens | 16,384 | 255,616 | 272,000 |
| `threshold_tokens` of 50,000 | 16,384 | 50,000 | 66,384 |
| `reserve_tokens` of 64,000 | 64,000 | 208,000 | 272,000 |
| `context_window` of 8,192 | 2,048 | 6,144 | 8,192 |
| `enabled` set to false | 16,384 | 1,033,616 | 1,050,000 |

- Set `context_window` to a positive integer or leave it unset for model
  discovery. All token settings must be whole numbers below 2⁵³.
- An active threshold must be positive and within the known window.
- The reserve must leave room for input. By default it is the smaller
  of 16,384 and one quarter of the active ceiling. The ceiling is the
  lower price boundary when automatic pricing applies and the full
  window otherwise.
- `keep_recent_tokens` must be below the effective compaction limit.
  Its default is the smaller of 20,000 and half that limit. Both the
  reserve and retained history can be zero.

If the window is unknown, Coder can still validate an explicit threshold
and retention budget. The ruler needs a known window to draw a scale.
Invalid settings report the field before Coder saves a new prompt.

### Can a request still reach the higher rate?

Yes. Coder uses the last matching provider input count and estimates new
text at four characters per token. With no matching count it estimates the
whole request. Automatic summaries split large histories into smaller
requests to fit the estimated lower rate. Actual tokenization, a large
recent turn, an unsafe cut or a failed summary can still put a request
over the boundary. Manual `/compact` uses the full model window.

## What a summary preserves

Coder preserves recent messages verbatim, keeps tool calls paired with
results and includes any prior summary in the next summary request.
A cut cannot separate parallel calls from their results or split consecutive
assistant output items. If tool IDs are missing or overlap, or a result
has no pending call, Coder skips compaction so you can inspect the history.
A split task can require a second summary. Coder checks the session total
before each part and again before continuing the conversation. If the
limit blocks a later part, Coder retains the original messages and the
charges already incurred. A successful summary archives the original in
`log/outputs/compaction-*.json`. Empty summaries, tool calls, summaries
that do not shorten the conversation and stale summaries after an edit
are discarded. If no safe cut exists outside the recent token budget,
shorten the input or reduce that budget. An overflow gets one recovery
attempt. If the summary fails, Coder keeps the original `context_full`
diagnostic and any recorded usage. A spending limit reached during
recovery still stops the task. A successful compaction saves the new
context estimate with the transcript. Coder validates compaction settings
before saving a prompt and treats `max_output_tokens` of zero as unset.

---

[Token usage and cost estimates](pricing.md) · [Models, gateways and request settings](models.md) · [Inspect a run and edit its transcript](transcripts.md)
