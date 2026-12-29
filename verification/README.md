# Coder’s executable design

Run either command from the project root. Elan selects the
[pinned Lean toolchain](lean-toolchain). The model depends only on Lean.

```sh
make lean-verify-model
make lean-verify-implementation-conform-to-model
```

| Command | What a pass establishes |
|---|---|
| `make lean-verify-model` | Lean builds the design, evaluates the product scenarios and audits the imported model theorems for unexpected axioms. This works without Cargo, tests or Rust sources. |
| `make lean-verify-implementation-conform-to-model` | The implementation passes the checked test plan. Lean checks the model proofs, the measured behavior, selected source files and the rejection of deliberate changes. This command works on its own. |

The implementation gate requires [MBX](../doc-for-agent/build-acceleration.md), Python 3.11+ and OpenSSH with `ssh-keygen -Y`.
[Release checks](../doc-for-agent/release.md) compare observed archive and detached
approval decisions against [the Lean policy](Coder/Release.lean). The fixtures use
synthetic executables and a temporary key; GitHub, Git tag and platform trust
responses are simulated. A passing fixture is not approval for a real draft.

`make prove` is an alias for the second command. `make check` adds rustfmt
and Clippy. `make test` runs the default Rust tests without Lean. Neither
entry point needs a provider account or Freehand checkout. When the checkout
exists, conformance also runs the reference tests using Python 3. The runner
reports their omission in a standalone build. Harbor trials require a separate
environment and remain optional.

The [CI workflow](../.github/workflows/verification.yml) runs both commands
independently on pull requests targeting `master` and on pushes to `master`.
The model job checks out the Makefile, verification directory and four JSON
data files in an Ubuntu container without Rust.
The macOS job includes the platform-specific clipboard case. It also builds
an unsigned native executable with the release flags and checks its Mach-O
architecture. It rejects local symbols and private path markers. This check
does not sign, upload or promote the CI build. The job summary reports whether
Freehand was present and confirms rejection of a changed prediction. A standard checkout omits the optional reference tree.

## Find a theorem or invariant

`make proof-index` writes `target/verification/proof-index.tsv` from Lean's
elaborated environment. Both gates also write their own copy alongside the
other evidence. See [scope levels and examples](system.md#abstraction-levels)
and [the quick feature workflow](../doc-for-agent/features.md).
The sibling `contract-index.tsv` reports [qualified Rust declarations and replay links](system.md#qualified-rust-contracts), including unreviewed rows. See [the continuation proof and interpreter probe](system.md#one-finalized-answer-one-continuation) for the distinction between model refinement and Rust observations.

Run `make coverage-matrix` in a full checkout for the [versioned inventory, exclusions and drift checks](system.md#versioned-coverage-matrix). Its `replay-link` rows identify test obligations, not proof of implementation refinement.

## Proof coverage and gaps

See [the system hierarchy and contract matrix](system.md) for model ownership,
Rust declaration drift checks, and the first multi-session composition proof.
Use `make -j2 check-system` to run the independent model audit and Rust lint
in parallel, then run the same implementation gate as `make check` once.

[Audit.lean](Audit.lean) checks that every `.lean` file below `Coder/` is
imported by the root model. It checks transitive axioms of all imported
model theorems, including private and generated theorems, in addition to
the explicit registration list. It rejects model axioms. This is a check
on the **Lean inventory**, not a claim that every Rust function is modeled.
The [component models](#component-models) and [replay boundary](#replay-and-trust-boundary)
describe the assumptions. For example:

| Boundary | Joined models | Not established by these proofs |
|---|---|---|
| CLI → interactive session → inference | `Product`, `Design`, `Agent`, `Transport`, `Interactive` | Every CLI combination, provider implementation or network schedule |
| Goal → request → next visit | `Goal`, `Sigil.Goal`, `Sigil.Activation`, `Sigil.Queue`, `Spending` | Quality of a model's work, truthful completion or eventual progress |
| Goal → tools → recovery | `Sigil.Goal`, `Sigil.Session`, `Sigil.TerminalAgent`, `Sigil.ToolCut`, `BashGrants` | Arbitrary process effects or crash-atomicity of the OS |
| Usage → compaction → billing | `ProviderCache`, `CachePricing`, `Accounting`, `Billing`, `Sigil.Compaction` | Actual provider tariffs, cache availability or future dollar charges |
| Credentials → connections → provider selection | `Login`, `Connection`, `Discovery`, `AgentPicker`, `Switch` | OAuth services or external ACP agent internals |
| Terminal → editor, voice and Scope | `Draft`, `Terminal`, `Voice`, `ScopeAttach`, `ScopeDispatch`, `ScopeWorkspace` | All event interleavings, native window behavior or speech recognition |

Source comparisons cover selected Rust files and graph fragments; integration
receipts are finite observations. An imported module, a compiler-generated
theorem, or a passing test alone is not a function-level correctness proof.

## Provider cache is part of every cost comparison

[ProviderCache](Coder/ProviderCache.lean) uses the [shared partition and pricing
kernel](Coder/CachePricing.lean) below accounting and spending. Every priced
trace consists of requests with explicit input, optional observed reads,
short/extended write counters, output, and the applicable five rates in one
common unit. `writes` includes `extended`. For each request:

```text
(input - reads - writes) × input_rate + reads × read_rate
  + (writes - extended) × short_write_rate + extended × extended_write_rate
  + output × output_rate
```

The checked split rejects overlapping counts. Missing reads are not zero:
`total` propagates unknown charges and `cheaper` requires two known totals and
a strict reduction. Zero reads is one explicit scenario. A separately reported
provider quote may still be authoritative for the ledger. Ledger, retry and
spending invariants quantify over already settled charges; they do not
reconstruct a provider price from token counts. For billing only, `meter` estimates a missing
read count as zero without changing the observation. `equal_reads` proves
that estimate exact for every valid split when read and plain rates coincide.

**Adding a price or savings comparison:** use `ProviderCache` and
`Pricing.estimate`, name the units at the call boundary and register the
calculation and its consumers in [`CacheAudit`](Audit.lean). Pin the source
in `priceUses` against the theorem statement or definition body. The gate
checks reachability, rejects new direct consumers with source positions and
flags multiplication at selected posting boundaries even beside a genuine
estimator call. Downstream scheduling and recovery consumers are not extra
savings proofs. A token-only result, a missing registration and a decoy
estimate beside raw arithmetic must fail. These checks support source
review; they cannot classify every possible encoding of a price or prove
that a provider implements its advertised cache policy.

For fixed rates, no change in write mix and a nonnegative read discount,
`ProviderCache.quote_break_even` gives an exact test for the modeled transition:

```text
removed_input × plain_rate > lost_hits × (plain_rate - read_rate) + extra_cost
```

Use per-request quotes, not this shortcut, across tier or write changes.
`first_change` describes the exact matching token prefix. `eligible` applies
scope, lifetime, minimum and block assumptions; eligibility never guarantees a
hit. `append_discount` relates eligible measured hits to a full cold quote
with writes in the new suffix. `quote_worst_case` extends a cold win to
valid discounted reads at the same tier. Neither predicts future hits.
[Per-request tiers](system.md#when-the-price-of-output-changes-the-decision)
explain why comparing only input can recommend the wrong checkpoint.
`cacheChoices` checks the Rust forecasts (including ties, writes, unavailable
rates and a tier transition). `cacheWire` checks the prefix, replacement and
decision on loopback CLI requests with warm, cold and missing counters.
The wire fixture uses a representative reduction inside the same decision
region, not a claim that the model is a tokenizer. A mutation changes a tie
and another drops a discounted prefix.

## Offline checkpoint replay

[CacheReplay](Coder/CacheReplay.lean) models a last-request cache. The next
request can read at most the previous reusable input, the shared prefix, and
input not reserved for writes. Different scopes and ages at or above the
lifetime miss. Apply the minimum before rounding down to full blocks. Each
request uses its own tier and can include short and extended writes. Splitting
a trajectory into segments preserves the result **only when carrying state**.
This is a scenario, not a provider routing or expiration guarantee.

`net_gain` compares two priced trajectories: add the signed difference
`keep − compact` for each matched call. Checkpointing wins exactly when the
sum exceeds the charges for all additional calls (summary, retries, recovery).
The requests must already reflect the actual schedule and cache state; moving
calls before simulation can change their prices. Missing charges cannot admit
a win. A tie preserves history. The first win need not persist to every later
horizon. `checkpointReplay` compares the [Rust simulator](../benchmarks/cache_replay.rs)
with Lean on synthetic expiration, scope, rounding, write, output, tier and
break-even cases. The gate also rejects an expired hit, a tie treated as a win,
and a price that ignores measured reads. No real journal belongs in CI.

Run from the repository root, after `make lean-verify-model`:

```sh
./scripts/mbx-cargo run --locked --example cache_replay -- fixture
./scripts/mbx-cargo run --locked --example cache_replay -- analyze \
  --journal "$CODER_SESSION/log/journal.jsonl" --model gpt-6.3-astra --verify-lean
```

Use `--limit N` to freeze the first N usage events. Add `--after K
--summary-tokens S --summary-overhead 128 --ttl 1800 --minimum 1024 --block 128`
to simulate replacing input after usage event K with S tokens. Choose a window
with at least one later call. Do not publish journal data. The analyzer reads
locally without modifying the source. `--verify-lean` pipes numeric counters,
selected rates and expected charges to [VerifyUsage](VerifyUsage.lean) via
stdin. Lean checks each partition, price and the aggregate, not the extraction,
selection of catalog rates, or authenticity of telemetry. `_nusd` means
nanodollars (one billion per dollar). Compare against logged estimates, not
an invoice. A provider quote count of zero means none was reported.

* **Observed:** requires a single requested model, the bundled OpenAI tariff,
  complete normalized counters and explicit read telemetry. Do not use mixed
  endpoints, custom tariffs or historical prices without checking compatibility.
  Nonzero writes without a normalized `cache_write_extended_tokens` split
  are indeterminate. Missing logged charges are not zero charges.
* **Simulated:** assumes one scope and append-only growth after K, with unchanged
  future outputs and timestamps. It rejects decreasing inputs, compaction events,
  reversed clocks and unmodeled writes. Increasing counts do not prove a common
  prefix. Completion-time gaps proxy request ages. The summary immediately reads
  the prior input plus instruction overhead, emits S paid tokens, then the new
  branch starts cold. No extra retries, recovery, latency or loss of task quality
  are assumed. This is not an automatic capacity or correctness decision.
* **Calibration:** compare predicted keep reads and price to the measured suffix
  before comparing the two simulated branches. Use different lifetimes and
  summary sizes to test sensitivity. A simulated win is not measured savings or
  evidence that the task still succeeds. A matched live trial must score task
  success, total spend per success, latency and context limits separately.

## Causal policy competition

[Adaptive](Coder/Adaptive.lean) separates the input available **before**
a decision from recorded outcomes used for scoring. `causal` proves that
extending any history cannot change decisions already made. `voluntary`,
`no_tie` and `unknown` require a strictly cheaper, known cache-aware forecast
before an optional reset. `capacity` and `safe_step` check feasibility, including
space for pinned evidence. Pinned tokens are copied outside the paid summary.
`evidence` preserves reachable facts, including pending obligations, on the
structured [SemanticMemory](Coder/SemanticMemory.lean) table; `immutable` keeps
its journal unchanged through any sequence of projections. This assumes the
host identified all dependencies. Token counts cannot certify this property
for natural-language answers or real summaries.

Run the [offline comparison](../benchmarks/cache_replay/adaptive.rs) from the
repository root. Choose K (`--after`) and N (`--limit`) as usage-event indices
in one monotone window. This example needs at least 40 complete usage events:

```sh
./scripts/mbx-cargo run --release --locked --example cache_replay -- compete \
  --journal "$CODER_SESSION/log/journal.jsonl" --model gpt-6.3-astra \
  --after 1 --limit 40 --horizon 32 --summary-tokens 4096 --ttl 1800
```

* **Full** keeps the anchor and appends every new delta. **Cache-First**
  removes only designated spare growth, never the submitted prefix.
  **Economic** can replace old unpinned input with a paid summary, retaining
  all new growth. **Hybrid** combines both actions. The default spare share
  is zero: a journal has no semantic redundancy labels. Run `--spare-percent 10`
  only as a hypothetical sensitivity case. Likewise `--pinned`, `--pin-percent`
  and `--recovery` model retained evidence and extra cold input per reset;
  their zero defaults are optimistic assumptions, not findings about the task.
* K is a common sunk cost. The policy knows the previous projected size and
  output, current input growth, and fixed settings. It forecasts a warm prefix
  and repeated demand at today's input size and yesterday's output length for
  a fixed horizon **including this call**, not truncated at N. It never sees
  the current outcome, gap to completion, end date, or future suffix. The
  forecast compares keeping now versus resetting now, not arbitrary future
  schedules. Decisions are recomputed every call, so an early reset may lose
  money. The evaluator uses recorded outputs and completion-time gaps only
  after choosing, assumes unchanged work, no writes, one cache scope and
  nondecreasing input. Decreases, explicit compactions, missing evidence and
  nonzero writes are rejected rather than guessed. `--capacity` is the input
  ceiling after output reservation. No safe action means stop: incomplete
  costs and regret are null; `spent_nusd` still records partial expenditure.
* All totals use the bundled catalog, not provider invoices. The summary reads
  prior input plus instruction overhead and emits the requested output. The
  next demand starts cold. Optional recovery runs in a separate cold scope,
  with no output or effect on subsequent prefix state. `peak_input` includes
  paid setup and recovery requests. `decision_ns` is local controller time,
  including timer overhead, not end-to-end latency. `complete` means every
  row was simulated, not that a user task succeeded.
* For each mode the hindsight optimizer considers only its legal actions,
  keeping the cheapest path per previous input size. At a given step pinned
  counts, scope, timing and outputs are path-independent. `oracle_nusd` is
  the minimum for those assumptions, not a forecast. `regret_nusd` subtracts
  it from the completed online cost. Compare only like settings. Lean's
  `lower_bound` applies to enumerated, priced schedules; the Rust state merge
  is checked against exhaustive short schedules, not proved in general.
  The `adaptiveReplay` receipt checks decisions, final costs and optima for
  all four modes plus ties, missing prices, recovery, and capacity. The gate
  rejects injecting hindsight into an online charge or resetting on unknown
  cache telemetry. No private journal is required by the gate.

## Continuation-weighted demand

Use `compete --continuation` to replace the fixed horizon with an online
estimate of calls remaining in the current attempt. This changes only the
experimental decision rule, not the scoring model, available actions or
production context policy. For example, for a suitable local window:

```sh
./scripts/mbx-cargo run --release --locked --example cache_replay -- compete \
  --journal "$CODER_SESSION/log/journal.jsonl" --model gpt-6.3-astra \
  --after 1 --limit 40 --continuation --prior-calls 8 --horizon 32
```

[Continuation.lean](Coder/Continuation.lean) and the [Rust estimator](../benchmarks/cache_replay/adaptive/continuation.rs)
use **request age**, not elapsed time, to condition on having reached the
current decision. If `a` calls have already occurred in this attempt, use
only earlier completed lengths `L > a`. Each contributes `min(H−1,L−a−1)`
possible **additional** calls. One pseudo-observation adds `min(H,P)−1`,
where `P` defaults to 8 and `H` is the horizon cap, normally 32. This prior
is a scenario setting, not measured demand. With `N` samples including the
prior and `M` additional calls summed across them, compare the integer scores:

```text
N × cost(current demand + setup + recovery) + M × cost(repeated demand)
```

The identical denominator cancels. No expected horizon is rounded. The
current demand is certain. Setup and recovery are separate, fully priced
requests on the reset branch. `tail_sum` proves that `M` is the sum of
survivor counts at each additional step. `expected` and `break_even` link
this sum to cache-priced requests under the repeated-demand assumption.
`strict_reset` and `safe` reuse the admission guard. `causal` proves that
appending usage or result events cannot change earlier actions. The
`continuationReplay` receipt covers survival cutoffs, fractional weights,
paid recovery, no future demand, ties, and censored attempts.

**Interpretation.** Start at the beginning of a single journal, not an
arbitrary excerpt. Each `result` closes one attempt. Only `done` and
`replied` with positive usage contribute lengths; other statuses reset
age without training. Interleaved user steering is not another boundary.
Before the anchor, calls inform age and earlier lengths only. Estimates
are updated in journal order. A result after the last included usage is
not read; unanswered or interrupted attempts are excluded from calibration.
`prior_only` counts calls without a surviving historical example. `mae_calls`
compares the forecast to the capped remaining length including the current
call, with fixed prior and cap forecasts scored on exactly the same subset.
`decision_ns` excludes preprocessing, estimation and offline scoring.

The duration sample is small, selected by completion, and may not transfer
across workloads. A result is not a correctness grade. The model does not
inspect raw evidence to infer task progress. Demand is estimated to the next
result, while the projected prefix can persist across results. A reset can
therefore lose money on short windows, and the best demand predictor need
not minimize spend after recovery and future resets. Compare costs within
the same simulation and check both short and long windows. Do not infer
provider savings per successful task from a replay alone.

## Risk-aware admission and native projections

[CheckpointRisk](Coder/CheckpointRisk.lean) charges both paths for each
possible remaining duration. For an integer risk weight `w`, accept iff

```text
sum(keep) > sum(reset) + w × sum(max(0, reset_i − keep_i))
```

A shared positive denominator cancels. The maximum is applied **before**
aggregation. `neutral` recovers the continuation decision at zero. `fewer`
proves monotonicity at a *fixed* input, state and duration distribution, not
across entire diverging trajectories. `voluntary`, `safe` and `capacity`
retain the strict-price and feasibility guards. `downside` and `accept` are
higher-order operations on already quoted amounts; the concrete `decision`,
`costs`, `native` and fixture declarations go through `CacheAudit`.

The [Rust scorer](../src/usage/checkpoint.rs) uses checked integers and
paired durations. The offline experiment accepts `compete --continuation
--risk 1` in addition to the window and model options above. Compare with
`--risk 0`, `2`, or `4` on identical inputs. Its paid summary and recovery
scenarios remain **distinct** from the native host projection. Do not use
an offline percentage as an estimate of measured native savings.

The [native controller](../src/agent/context/core/cache/controller.rs) prices
an eligible deterministic edit against a reconstructed, digest-checked prefix.
The host only projects recognized Core evidence. It does not implement a
semantic dependency oracle. The first forecast uses the last measured input,
reads, output and a locally estimated delta. Repeats assume full reads with
no writes. Repricing uses `usage::Input` for each branch, including output.
Unmodeled writes, invalid telemetry, unpublished read prices, arithmetic
failure or ties do not justify voluntary resets. See the [experiment guide](../doc-for-agent/context-experiments.md#cache-first-and-economic-checkpoints)
for capacity, recovery and estimator bounds.

`riskReplay` compares two distributions with identical means and different
losses. `nativePolicies` checks actual loopback request prefixes, edits,
user retention and fresh results for all three modes with warm, cold and
missing read evidence. Lean models representative sizes in the same decision
regions, not a provider tokenizer. Further CLI tests exercise a downside-only
veto, frozen references across repeated observations, resume, billed recall
and oversized pinned content. The gate rejects a risk-adjusted tie treated
as a win and a changed fresh-result receipt. This is finite conformance
evidence, not a proof of task success, future hit rates, or end-to-end cost.

## Experiment: marked context and decision state

[Five original policies](../doc-for-human/context.md#choose-a-context-policy) run in the Rust CLI.
`make lean-verify-model` checks the proofs; the implementation gate compares
[ContextPolicies](Coder/ContextPolicies.lean) with the third actual request after
two exchanges per policy in [CLI tests](../tests/cli/context_policy.rs). The
`policyReplay` receipt measures presence of user content and notes, not semantic
quality or costs. The protocol uses a suffix on completed assistant text; the
projection does not replace the underlying transcript.

[MarkedContext](Coder/MarkedContext.lean) compares full replay and a projection
of completed exchanges. The model sees the fresh user input or completed tool
call/result first. Its normal response can include a separate model-only field
such as `⏮Build passed; integration tests still pending⏭`. On the next request
only the body replaces that exchange, in order, if the field is well formed,
the native [boundary](Coder/Pairs.lean) is eligible and the replacement is
strictly smaller. Otherwise replay the original exchange. An outgoing call
awaiting its result isn't part of the completed exchange. The projection
neither rewrites the journal nor interprets markers in user or tool text.

`prompt_bound` bounds the replayed history, not the entire bill. `token_break_even`
proves a token-only criterion over any fixed trace with additive token sizes:

```text
sum(extra tokens generating notes and instructions)
  < sum((original size - retained size) × number of later requests)
```

For money use `MarkedContext.break_even` on separately priced traces. `cache_reversal` demonstrates that fewer tokens need not mean lower cost. The final note has
no reuse on this trace. With synthetic sizes of 60 per user exchange, 1,000
per tool exchange, 50 per retained note and 54 extra per generation:

| Sequence | Full replay | Note replay + generation |
| --- | ---: | ---: |
| user → tool → user | 1,120 | 150 + 162 = 312 |
| user → user | 60 | 50 + 108 = 158 |

These numbers omit identical fresh inputs and ordinary outputs. They are not
provider measurements. Real comparisons need serialized token counts, cache
hits and rates, extra calls, repeated work, and task success. The baseline
here is full replay, not Coder's existing threshold-based compaction.

[ContextState](Coder/ContextState.lean) asks a separate question: **what must
survive?** Imagine a railway signal that requires both a clear track and a
locked route. Red alone doesn't tell you whether locking the route will turn
it green. Likewise, “not ready” loses whether tests or review are missing.

In the one-object category of event lists, composition is concatenation.
Appending events to history and applying updates to memory are two actions.
`natural` proves that a summary commuting with each single update commutes
with any future sequence. `sufficient` adds the essential second condition:
the decision must be computable from the summary. `Gate.minimal` proves two
histories are interchangeable for every future gate decision **exactly when**
their test and review bits agree. An edit resets both. `Gate.note_collision`
shows why two identical accepted notes need not meet this standard.

Design implication: keep trusted facts in host-updated state, pin exact user
constraints, and use optional notes for bulky observations. Keep original
evidence retrievable. The two bits suffice only for this toy decision, not
for reconstructing a conversation or authorizing a real action.

### Native Core policy

[CoreContext](Coder/CoreContext.lean) models the policy used by the
[Rust request projection](../src/agent/context/core.rs). This is deliberately
narrower than the structured journal experiment: command equality and the latest
successful observation are the dependency relation, not a general-purpose
semantic classifier. `evidence` and `invalidation` require a later successful
match before collapsing a duplicate, file snapshot or previous failure.
`fresh`, `pinned`, `fallback`, `pairing`, and `bounded` cover unchanged pending
inputs, opaque non-result messages, native envelopes and total text size. The
adapter supplies command classification, uncertainty, completion, result content
and candidate sizes. These theorems do not establish that shell text is true,
that warnings cannot resemble progress, or that tokenizer costs never increase.

`coreReplay` checks actual outgoing requests to a loopback provider after real
file reads, a repeat, and a changed reread. The same CLI test verifies trace
reconstruction, the content-free report and switching back to Full. `coreEdges`
compares projected text in Responses, Chat and Anthropic formats for progress,
failed builds, later success, pending histories, tiny results and different
commands. Mutation checks remove a pinned requirement and hide an unresolved
failure. The [experiment guide](../doc-for-agent/context-experiments.md#try-core-on-your-own-task)
explains the available evidence and recovery boundary.

### Structured journal experiment

[SemanticMemory](Coder/SemanticMemory.lean) separates an append-only history,
a last-write-wins table, revision validity, dependency closure and request
projection. Only host-validated events enter the table. Filter revisions **after**
supersession: an invalid latest fact must not resurrect a previous value.
Constraints, objectives and pending work are roots. A fuel-limited search falls
back to all keys if closure has not been established. `collector_consistent`
proves equality of reachable sets; `query_consistent` preserves lookups of
reachable core IDs, including missing values. `future_consistent` replays new
events on the retained ledger, **not** on a lossy prompt. It presumes a complete
dependency declaration for the queried fields. These are not proofs that an LLM
identifies dependencies, that arbitrary logs are disposable, or that every
answer stays the same. `batching` compares full cache-priced requests in common units,
not response latency; `no_free_last_note` rules out savings at zero reuse.

[MemoryTrial](Coder/MemoryTrial.lean) checks the actual fixture projections and
predicts test results via [Pricing.split](Coder/CachePricing.lean). The [Rust
runner](../benchmarks/context_once/structured.rs) independently walks a worklist,
serializes chronological prompts, and checks their contents at the loopback
provider and in `coder trace`. During `make lean-verify-implementation-conform-to-model`,
`semanticReplay` compares ordered record IDs, detail flags, a cyclic graph with
a missing key, an empty journal, three calls to the production partition function
and two eligible quotes. A mutation drops the deadline from the compact view.
The numeric receipt does not verify the meaning of the fixture prose. The gate
never enables live inference. See the [trial report](../benchmarks/reports/STRUCTURED.md).

### Original two-policy microbenchmark (offline)

```sh
./scripts/mbx-cargo test --locked --release --bin coder agent::context_bench::marked_replay -- --exact --nocapture
```

[Two short Rust repairs](../benchmarks/context_bench.rs) adapt
[HumanEval](https://github.com/openai/human-eval/tree/b9453e8f1865df0a0057a1383767caa400acfbcf)
26 (remove all repeated integers, preserve order) and 158 (distinct Unicode
characters and a lexical tie-break). See the [license](../benchmarks/HumanEval.LICENSE).
This separate microbenchmark predates the CLI policies and uses its own fixtures,
not the production policy loop. Each task checks three failing cases and a reference fix. This is not an official
HumanEval score. The tool calls, replies, and notes are scripted. No command in
the fixture is dispatched to a shell. No account or model is used.

Both policies build four requests through Coder's Responses builder with its
Bash schema. Full keeps every exchange. Marked charges the extra instructions
and annotation output and retains a shorter valid note after the corresponding
input has been seen. The newest tool pair is always sent intact. No terminal
note is requested. The Lean receipt `markedProjection` checks the Rust gate on
one accepted and seven rejected fields, not the timing or agent's competence.

`bytes` sums serialized request sizes. `input~` and `output~` use Coder's rough
character-based compaction estimator on request bodies and scripted output,
not a provider tokenizer. In release builds `median_ns` covers construction and
serialization of a whole script, alternating policies in 31 batches of 20.
It excludes model inference, network, tool execution and grading. For price comparisons, supply separate cache and rate evidence for each request. Do not convert a token reduction directly to a
billing or end-to-end speed claim.

## Model catalog and external evidence

`make lean-verify-model` checks the [typed catalog](Coder/Catalog.lean)
offline. Rates use thousandths of a US dollar per million tokens. Each row
has a snapshot time. The checked time is absent for inherited data with
no independent price review. Kernel proofs check identifiers, rate shapes,
tier order, dates and capacity bounds. [CheckCatalog.lean](CheckCatalog.lean)
renders both model tables and compares the exact JSON used at build time.
It also validates the shape and inventory of 5,142 capability entries
and 7,853 provider effort sets.

`make lean-verify-implementation-conform-to-model` needs Python 3, curl
and HTTPS access. The [evidence collector](catalog_evidence.py) reads
OpenAI model pages, Codex documentation and the models.dev API. It saves
the original responses, UTC fetch times, SHA-256 digests, exact ID coverage
and the numeric Lean replay below the run's `catalog/` directory. All 11
reviewed API profiles are checked against both sources. The comparison
covers windows, reported input and output caps, Standard rates and long
tiers. The models.dev comparison includes input capacity derived from
the combined window and output. ID matches alone give no pricing assurance.

To include your linked account, run the same command with an environment
variable. This lists models without sending a conversation or making an
inference call. It requires at least one visible documented Codex profile.

```sh
CODER_VERIFY_CODEX=1 make lean-verify-implementation-conform-to-model
```

A successful run checks the recorded facts. It relies on HTTPS, the
publisher, the parser and the account used. It cannot prove future prices
or a subscription invoice. A missing page or unrecognized price format
fails the check. Inspect the captured files, review effective dates and
units, then update the relevant typed rows and their timestamps. Use the
rendered `.expected` files to review the Rust data changes. Never advance
a verified date solely because a fetch succeeded.

The `sourceTrust` receipt checks the three lifetimes in seconds, then compares
250 combinations of source availability,
expiry, clock errors and offline fallback with Rust. The `resolvedCatalog`
receipt compares Rust's operational limits, trigger, tiers, checked dates
and Codex limits with Lean. Mutation checks deliberately prefer stale
information over fresh documentation and substitute a wrong window.

## Product conformance

### Standalone task

```text
Product.journey     one task, 11 separate launches
├── Startup         observe a lock before and after a successful launch
├── Faults + Retry  stop on quota, retry overload once per model call
├── Design          apply turn limits, empty replies and Bash authorization
└── Saved           keep prompt order and cumulative counters across exits
    ├── Lean        predict a row for each launch
    └── Rust        run the CLI and measure the same fields independently
```

[Product](Coder/Product.lean) proves that a busy launch leaves the saved
state unchanged and makes no requests. A denied launch cannot increase the
execution count. Replies stay within budget. Across any list of launches,
the prompt history gains exactly the accepted messages in order. These are
properties of the model. The scenario also has a proof that all admitted
launches reach a terminal state.

[Scenarios.lean](Scenarios.lean) emits pairs of inputs and predictions.
The [process test](../tests/cli/product.rs) uses the versioned
[fixture](../tests/product-scenarios.json) so plain Cargo works offline.
Conformance regenerates it and requires an exact match before testing.
For an intentional design change, inspect the new `scenarios.txt` in the
reported evidence directory before copying it over the fixture.

Each input specifies lock state, Bash permission, turn limit and provider
events. An observation records the launch index, exit code, result and saved
statuses, HTTP attempts, retries, cumulative model, tool and Bash counts,
bytes actually appended by Bash and the ordered prompt IDs on disk. Each
request adds the observed Bash advertisement and ordered prompt IDs. Lists
of IDs include their lengths. Lean compares every row again with the fresh
`productRuns` observation. An extra write during a denied launch must fail
this comparison.

### Terminal conversation

[Terminal](Coder/Terminal.lean) proves that a successful stdout size query
wins over any inherited terminal size at every resize. A failed query keeps
Crossterm's fallback. The [PTY tests](../tests/cli/terminal.rs) record the
one-based footer row and input rule width before and after resizing the same
PTY (`ptyGeometry`). This observes the rendered frame, not the OS query.

[Scroll anchoring](Coder/Rendering.lean) proves that appending rows below a
scrolled viewport preserves the first visible row, upward input still moves
it, and returning to the bottom resumes following. `scrollAnchor` compares
first and last line IDs from eleven [rendered frames](../src/terminal/tests.rs)
with the model. `scrollNotices` checks a live reply through intervening
notices and completion, both with and without an intermediate redraw.
`scrollRetention` checks the first and last visible notes after the 10,000-entry
log drops one, five and 25 entries in total. The proofs assume distinct entry
IDs, a retained anchor and a valid row offset; they do not model Markdown
reflow or recovery of discarded text. A PTY test scrolls with the mouse wheel
during an HTTP stream and checks the same top line after completion.

[Prompt reload](Coder/PromptReload.lean) models idle edits in a Responses
agent session. It proves ordered expansion, preservation of the source
placeholders and zero or one generated progress section per edit.
`promptReload` compares three consecutive edits (on, on, off), the number
of progress headings in each HTTP request, and the Unicode scalar values of
both the expanded instructions before the heading and `prompt.md` read back
after the reply. The second edit preserves the inode, size and modification
time of both the prompt and configuration. `PromptReload.fresh` shows that
reusing a cached edit under the content check agrees with reloading the disk
edit even when those stamps match. It assumes matching fingerprints identify
the same source. Only the temporary directory is normalized to `<session>`.
The model assumes parsed placeholders and excludes progress prose; Rust
also checks the actual transcript path and exact saved text.

The [interactive model](Coder/Interactive.lean) uses the same product
history and call accounting, plus [draft recovery](Coder/Draft.lean).
It proves that the sequence of user messages in the terminal transcript
agrees with product history across arbitrary lists of modeled turns.
It also proves that interruption restores the queued text and leaves the
completed call count unchanged. Restart clears the unsent draft and
preserves the saved session.

```text
Process 1   hey → completed reply
            escaped screenshot path → partial reply → queue follow-up → Ctrl+C
            Enter on restored draft → completed reply → quit
Process 2   coder --allow-bash -c → another question in the same session
```

The [PTY test](../tests/cli/terminal_product.rs) drives the compiled CLI
against a loopback Responses provider. It overwrites the screenshot after
capture and verifies the original PNG bytes in requests and on disk.
It submits the recovered draft without retyping it. Titles, status lines
and mid-turn steering are disabled to isolate the conversation.

[Scenarios.lean](Scenarios.lean) writes `terminal.txt` for comparison with
the [terminal fixture](../tests/terminal-scenarios.json). Each input names
the restart flag, typed prompt, dropped image, reply and queued prompt.
Zero for the typed prompt means Enter on the existing draft. Each observed
row starts with completed call count and current draft ID. Then come the
outgoing and saved messages, each sequence prefixed by its length. Every
message records role, text ID and attachment ID. An interrupt has its own
role. A changed screenshot ID in the resumed request must fail replay.

Both journeys use scripted local services. ACP, authentication, compaction
and Harbor have separate evidence. A proof of
the complete compiled program would also need to connect the Rust semantics
and external effects to the model.

### Context ruler

The [settings guide](../doc-for-human/context.md#check-your-settings)
shows the expected budgets. Two models connect those numbers to the UI.

1. [Compaction.resolve](Coder/Compaction.lean) checks a known window
   after the provider and model overrides have been resolved. For a valid
   budget, the retained history is smaller than the trigger and the
   trigger plus reserve fits the window. With automatic pricing it also
   fits the lower rate. The defaults fit every positive supported window
   with a positive price ceiling.
2. [ContextUI](Coder/ContextUI.lean) maps those boundaries to terminal
   cells. The default divider meets the price change. A custom threshold
   moves the trigger and reserve together. The label proofs establish
   that a countdown which fits its slot stays within it and that the
   three accepted label slots do not overlap. `goal_visible` keeps the
   goal's name on the rule above the input at every drawn width.

The Rust tests read the actual Ratatui buffer. The `priceRuler` receipt
checks the horizontal stroke and the divider's leading edge in half cells.
`rulerLabels` checks regular weight and both label positions. `windowRuler`
checks alternative window sizes, current usage and invalid budgets. It
also covers a legacy Codex cache, discovery of a larger maximum, explicit
settings and gateway updates for the same model ID. `goalRule` reads the
goal's state and objective above the input for six states and six widths,
with and without the command menu, beside a full footer.
Run `./scripts/mbx-cargo test --locked ruler_` to exercise these cases quickly, then
use the two Lean commands above to check the proofs and compare receipts.

These comparisons cover terminal cells and style attributes. A terminal
emulator controls glyph rasterization and strikethrough rendering. The
proofs cover token budgets given the supplied counts. A provider can
tokenize a request differently from Coder's local estimate.

## Component models

```text
User prompt and connection settings
├── Invocation         reject conflicting tasks and commands before startup
├── Launch             pick a previous session or start a new one
├── Preferences        separate launch options from saved choices
├── Switch             branch, start fresh or change the turn budget
├── Terminal           separate appearance replies, keystrokes and pasted text
├── Paste              distinguish a folded message from an explicit or private command
├── ImageBoundary      distinguish a file name from a prefix or a URL suffix
├── Draft              keep attachments with the current prompt during recall and retries
├── Hooks              validate all blocking entries before the first call
├── Manual             authorize a shell command and decide whether its output can be shared
├── Attachments        preserve image numbers across deletions and rewinds
├── Choice             select the primary alternative before handling tools
├── Progress           reminder timing, budget and reset on visible text
├── Vim                multiply counts on both sides of an operator
├── Imports            count repeated usage snapshots and message revisions once
├── Worktree           check live registrations and protect ignored files
├── Retry              select a retry layer and enforce a shared wait limit
├── Trust              remember a folder choice without changing adjacent keys
├── Startup            lock the task before loading saved state
├── Discovery          scope model suggestions to the active connection and login
├── Binding            resolve an MCP name against the editor's saved history
├── TraceDelta         recover a request from retained and appended items
├── Selection          resolve explicit session IDs before reading their metadata
├── Retention          keep live checkpoints, busy session data and their traces
├── ToolResult         distinguish a valid tool failure from a malformed reply
├── Pagination         publish an MCP tool list only at a valid final page
├── Framing            read one request across delayed writes on a persistent MCP socket
├── Steering           accept, withdraw, deliver or recover queued follow-ups
├── Summary            bound the preview and keep the full first line for replay
├── Playback           associate journal output with a command and restore legacy text
├── Pairs              recover interrupted calls and keep tool groups together
├── Compaction         account for summaries before deciding whether to replace history
├── ContextUI          project token budgets onto price bands, the divider and labels
├── Pricing            partition cache counters and reject invalid rates
├── Accounting         accumulate subtotals and report token and price completeness separately
├── Spending           check the session total before a prompt can enter history
├── Followup           keep the current step budget or start a new prompt after an answer
├── Transcript         keep a completed exchange or remove provisional entries on retry
├── Effort.fit         choose an offered reasoning level
└── Design.step        handle one provider exchange
    ├── Transport      submit → WebSocket → optional HTTP fallback
    │   └── failure    return control, preserve the reply count
    └── Agent          account for a reply and decide whether to continue
        ├── answer     finish
        ├── empty      stop on the third consecutive empty reply
        ├── cutoff     continue within the turn limit
        └── tool       check completeness and Bash permission
            └── Journal    reserve → launch → record
                └── interrupted reservation → report interruption on resume
```

## What the kernel checks

[Design](Coder/Design.lean) composes the connection and turn models. Each
completed exchange starting with a ready connection returns it to ready.
Successful delivery has the same effect on the agent for any sequence of
upgrade rejections. A failed exchange leaves the reply count unchanged.
For an active step within budget, the change in the agent's Bash count
equals the number of executions of the corresponding journal slot.

| Model and contract | Rust evidence required by the replay |
|---|---|
| [SessionFiles](Coder/SessionFiles.lean) proves that an unsafe entry rejects the layout, refusal makes no request or branch, and a fork leaves the parent metadata unchanged. | [Reopen tests](../tests/cli/history/links.rs) check 28 task and fork outcomes with missing or regular logs, links, named pipes and a journal with two hard links. The model assumes correct filesystem classification. |
| [Connection](Coder/Connection.lean) proves that changing a used session requires consent and a ready, valid target. Across switch attempts the visible history, tool pairing, call count and draft survive. An old Bash grant cannot transfer to a new identity. Named credentials resolve against current sources. | [Terminal and CLI](../tests/cli/setup.rs) record cancellation, live login, draft recovery, same-API and cross-API switches, key rotation and environment precedence in `terminalSwitch` and `providerSwitch`. [Conversion](../src/conversion.rs) records native slots, inline image and text counts, and omitted reasoning for all nine protocol pairs in `conversionPairs`. `historyGuard` checks three round trips and deliberate loss of a summary, question, answer, call, result, result ID pairing or result text. The continuity model assumes exact fragments were identified, normalized slots and roles, correct identity checks and successful storage. It does not verify JSON codecs, arbitrary media, OS persistence or remote token acceptance. |
| [Login](Coder/Login.lean) proves that unrelated callbacks preserve the pending state and only a real registration and a matching nonce can save a new login under its stated assumptions. | [SSH sign-in](../tests/cli/oauth.rs) compares 12 real callback sequences with loopback authorization and token servers. The port is OS-assigned or occupied. The test checks the SSH hint against the redirect URI, HTTP responses, exchanges, exit and saved credentials. |
| [Codex sign-in](Coder/Login.lean) reuses an existing ChatGPT session, rejects API keys and leaves the profile unchanged on cancellation. The model assumes that a completed interactive login supplies a usable ChatGPT session. | [Codex CLI tests](../tests/cli/codex.rs) compare eight outcomes using a local sign-in and app-server fixture. Separate tests exercise the terminal menu, Coder's own prompts and tools, independent credentials and rejection of changed workspaces or unrelated endpoints. |
| [Codex account management](Coder/Login.lean) proves that adoption requires matching both user and workspace. Disconnection is sticky and deleting the private cache preserves a shared link. | [Lifecycle tests](../tests/cli/codex.rs) compare 12 combinations of four external states and three cleanup actions. They check source selection, the private file, external bytes and native accounts in isolated homes. Live OAuth, the OS keyring and the remote service are outside this model. |
| [Faults](Coder/Faults.lean) proves code uniqueness, terminal precedence and bounds on retry waits. | Lean renders the [classifier](../src/transport/faults.rs). [Gateway tests](../tests/cli/gateway.rs) compare 24 error and delay observations. |
| [Summary](Coder/Summary.lean) proves the preview length, its stability after 100 characters and preservation of the suffix in full mode. In titles mode the last heading survives body chunks and part boundaries. | `thinkingFrames` checks the rendered title, note count and repaint request for 11 events in each display mode, including retry. `summaryModes` checks five Unicode line lengths across hidden, title and full modes. `summaryText` observes print output, the journal and live full output. [Terminal replay](../tests/cli/summaries.rs) checks the same suffix on screen. |
| [Pricing](Coder/Pricing.lean) proves that cache categories conserve input, flat prices are independent of the split, and invalid estimates without a quote block capped requests. | [Spending](../tests/cli/spending.rs) records the price, flags, second request and transcript in 20 sessions across three APIs. [Catalog sync](../tests/cli/catalog.rs) checks four proposed price tables. |
| [Accounting](Coder/Accounting.lean) proves that unknown prices persist and a higher provider quote remains part of the spending limit. It distinguishes a known zero from a missing value. | [CLI usage](../tests/cli/options.rs) covers a partial total across resume, two provider quotes and a positive charge below the displayed precision. [Harbor](check-harbor.sh) separately checks seven Docker trials, including both controlled stops. |
| [ImageBoundary](Coder/ImageBoundary.lean) checks the rest of an unquoted name, excludes embedded path starts and preserves a candidate across a two-way split. | [Interactive requests](../tests/cli/runtime.rs) cover 26 messages, seven terminal cases and eight file completions or drops. [Busy drafts](../src/terminal/tests.rs) exercise bracketed paste, single keystrokes and six batch widths. |
| [Rendering](Coder/Rendering.lean) models the four-line preview slot and its 200 ms release deadline. Turn notices keep a four-cell margin; standalone text has none. Copying drops the marker, and the interruption receipt replaces only the bare duplicate diagnostic. For an append-only reply with independent blocks, retaining completed block results and replacing the tail agrees with a fresh render. A width, theme or reply change discards the cache. | `contextGutter` and `noticeRows` check marker placement, visible widths and copy offsets across resizes. [Summary PTY tests](../tests/cli/summaries.rs) check the single interruption, restored draft and full replayed title. `previewHold` observes 52 rendered layouts across two commands at four heights. `streamCache` checks byte counts, retained prefixes and row counts across nine draws. [Differential tests](../src/terminal/transcript/stream.rs) compare styles, links and copy metadata with a whole Markdown parse at every character of example replies. The parser and independence of the selected blocks are not proved in Lean. |
| [Terminal](Coder/Terminal.lean) bounds discarded input at the recognized prefix and any earlier pause. It separates replies from paste and key events and tracks ownership of appearance notifications. The busy status stays above the composer as command previews change. Progress requires 200 ms of live activity. Identical cells and cursor require no frame write. Link activation requires an enabled, stationary click with an unchanged target and no word selection. | `activityRows` measures 16 layouts across four heights. `activityDelay` checks 22 timed observations including early completion and expanded tools. `frameWrites` checks eight backend outputs for cursor movement, visibility, repeated frames and cumulative counts with a synthetic draw duration. The PTY test checks opt-in totals against captured frame bytes; wall-clock performance is not a theorem. [Reader](../src/terminal/vt.rs) checks 64 splits, 93 paste chunk sizes and mixed keyboard and mouse events. [Process tests](../tests/cli/terminal.rs) check 11 first prompts and six notification modes. [Rendered link tests](../src/terminal/tests/wrapping.rs) compare 16 simulated press/release cases with Lean; OS browser launch is outside the model. |
| [Playback](Coder/Playback.lean) consumes each matched result once and rejects ambiguous legacy endings. | [Replay](../tests/cli/playback.rs) checks 18 ID and tool combinations, 11 boundaries, two terminal histories and seven sets of clipped prefixes. [Imported output](../tests/cli/runtime.rs) covers a moved file, an unreadable link and an interrupted command. |
| [Pairs](Coder/Pairs.lean) accounts for every result exactly once, proves that a second resume preserves recovered slots and selects the latest eligible cut with no open call. | [Tool histories](../tests/cli/pairs.rs) compare 48 two-resume histories, 15 compaction cases, three mid-turn edits and three duplicate replies. The [legacy checkpoint test](../tests/cli/runtime.rs) checks preservation of prior usage and absence of execution. |
| [Context ruler](Coder/ContextUI.lean) places the default divider at the price change and the reserve immediately before it. An earlier explicit threshold moves the divider and the start of the reserve together, independently of the color transition. | [Terminal tests](../src/terminal/tests.rs) compare 44 rendered rows with Lean across eleven settings and four widths. They read the marker column, its leading edge in half cells, the first red cell, the tinted interval and the number of horizontal strokes from the terminal buffer. Another 32 cases check label positions and regular usage weight. The [window matrix](../src/terminal/tests/context.rs) compares 60 rows across eight context windows and four rejected combinations. |
| [Summary retry and goal recovery](system.md#summary-retries-and-recovery) preserves one stamp across retry, settlement and restart. | `summaryAttempts` checks four retry histories. `summaryGoalRecovery` checks three saved objectives after interruption and two reopens each. |
| [Billing](Coder/Billing.lean) connects submission evidence to cap admission, proves pending debit and merge idempotence, and deduplicates inherited receipts across arbitrary intervening entries. | `summaryAdmission` checks 13 HTTP, connection and SDK failures. `pendingBilling` checks two opens at each of four interruption points. `forkBilling` reads statistics before and after recovering both branches, including a one-day cutoff. |
| [SessionEconomics](Coder/SessionEconomics.lean) proves cache aggregation and rounding bounds, summary charge accounting and preservation of charges and counts when installing a compaction. | `sessionEconomics` compares normalized input, reads, removed tokens, session and summary charges, full compaction notices and the rendered footer. `economicRecovery` checks stale and duplicate responses, quoted summaries without read counts, model changes, seven damaged snapshots, unpriced attempts and successive compactions. `summaryRecovery` compares two restarts after an interrupted send and on both sides of journal append. [Terminal tests](../tests/cli/terminal.rs) also exercise `/compact`, exit, replay, `/usage` and export with a local provider. |
| [Compaction](Coder/Compaction.lean) proves the default limit leaves the reserve below the higher rate when it fits. An explicit limit takes priority. Summary batches leave the main turn count and context unchanged. A failed batch retains charges and cannot replace history. | [CLI tests](../tests/cli/compaction.rs) compare 22 price boundary decisions, exercise 36 compaction paths across three APIs and check nine unusable replies followed by a capped resume. [Runtime tests](../tests/cli/runtime.rs) capture the message order after overflow, a concurrent edit, an unexpected tool, a cutoff or an oversized summary. |
| [Spending](Coder/Spending.lean) characterizes admission and proves that a blocked session stays unchanged under a fixed cap. A charge can cross the limit once. Missing usage stops further submissions. | [Process tests](../tests/cli/spending.rs) compare 21 ACP, task and print cases plus ten cases with invalid settings, damaged totals or missing counters. They check requests, results, model call counts, the transcript, the journal, saved messages and image files. |
| [Steering](Coder/Steering.lean) assigns each send a position, consumes each position at most once and restores unconsumed positions in order. Up takes the newest draft while retaining shell results. | [WebSocket tests](../tests/cli/steering.rs) check thirteen histories covering all eight acknowledgement patterns for three messages, a tool call, failed HTTP fallback, two continuations, Escape and refusal. They compare visible replies with the journal and check resubmission of restored drafts. [Editor tests](../src/terminal/tests.rs) check sixteen interleavings of messages and shell results. |
| [Transcript](Coder/Transcript.lean) proves the ordered deletion algorithm keeps exactly the durable rows, preserves command positions after reindexing and shifts pending indices correctly when the oldest entry expires. | The [retry test](../src/terminal/tests.rs) records 32 outcomes at the 10,000-entry limit. Each case updates both running commands after committing or discarding a mix of provisional and durable rows. |
| [TraceDelta](Coder/TraceDelta.lean) proves that applying a request delta reconstructs every item in order, retries append no duplicate items and accepted deltas agree with the recorded size. | [Standalone task tests](../tests/cli/task_trace.rs) capture two real submissions across three interruption cases. Each test rebuilds the provider inputs independently from the stored blobs. The model also proves that per-item counts balance across edits. [A live edit](../tests/cli/trace_listing.rs) records removed, added and resulting item IDs in `traceEdits`. |
| [Selection](Coder/Selection.lean) proves the streaming scan accepts exactly one matching directory and requires valid matching metadata and confirmation for deletion. It also models format overrides and publication of completed exports. | [CLI tests](../tests/cli/history.rs) check ten deletion attempts, six export formats and three publication outcomes. [Link tests](../tests/cli/history/links.rs) exercise linked directories, locks, traces and data files. |
| [Retention](Coder/Retention.lean) proves lossless marker decoding, protection of live paths and locked data, and agreement between preview and apply for a fixed state. | [Snapshot tests](../tests/cli/snapshots.rs) check real Git undo and 24 age and lock combinations before and after release. [Trace tests](../tests/cli/runtime.rs) check an active session, recoverable trash and an orphan over three cleanup steps. |
| [ToolResult](Coder/ToolResult.lean) proves the success conditions, suppresses all output for an invalid block or flag, and rules out file writes in JSON mode. | [CLI tests](../tests/cli/runtime.rs) exercise 106 combinations of content, flags and output mode. The test also reads saved image and audio bytes and checks private permissions. |
| [Pagination](Coder/Pagination.lean) bounds the request count and proves that a successful list contains exactly the named tools in page order, through a valid final page with no repeated cursor. | [CLI tests](../tests/cli/mcp.rs) run 17 sequences against real stdio workers, including four outcomes on page 50. [Shared workers](../tests/mcp_interop.py) check the first request omits parameters and the next echoes the opaque cursor. |
| [Framing](Coder/Framing.lean) proves that splitting one line into timely chunks preserves its contents and identifies waits that expire. | [Persistent worker tests](../tests/cli/runtime.rs) send a real ping at once, after 120 ms, partly before a delay and with just the newline delayed. They verify that the same worker handles two tool calls across these probes. |
| [Followup](Coder/Followup.lean) preserves pending message order and gives a new budget only after a completed answer with pending input. A blocked session restores all pending input. | [Terminal budget tests](../tests/cli/limits.rs) compare model calls, saved checkpoints, restored drafts, answers and the number of user messages per request across twelve histories. They exercise three turn limits, tools, cutoffs, final answers and capped sessions at, above or without a known total. |
| [Hooks](Coder/Hooks.lean) proves that a malformed gate runs nothing, the first refusal stops the list, every entry must pass, and observers continue independently. | [CLI hook lists](../tests/cli/hook_parity.rs) record the invocation order and whether Bash ran for all 27 triples of successful, refusing or invalid entries in each of two modes. |
| [Bash grants](Coder/BashGrants.lean) proves restoration requires a matching terminal grant, revocation persists, other session keys are preserved, headless runs use explicit permission only, and recovered tool slots cannot be relaunched. | `bashGrants` measures provider tool availability and the terminal indicator across twelve selections. `toolsMenu` compares the same signals, actual foreground shell execution and saved grant presence across cancellation, enablement, resume, revocation and `--no-bash`. The menu model also proves failed storage cannot enable execution; PTY tests exercise invalid grant storage on both enable and revoke. [PTY tests](../tests/cli/terminal.rs) exercise both pickers, the manual shell, forks, redirected input, revocation, fabricated preferences, changed connection and folder identity. The model assumes reliable storage, identity matching and terminal detection. |
| [Manual](Coder/Manual.lean) requires a grant and an available session. Only an exited, shared command that escaped cancellation and timeout contributes context. Any history of private commands contributes none. The interpreter model proves Bash preference, the exact sh fallback condition and agreement with the availability check. | [Interpreter tests](../tests/cli/hook_parity.rs) run all eight combinations of Bash, sh and environment filtering. They measure doctor status, executed interpreter, login flags, inherited environment and exit status. [Shell policy](../src/shell/policy.rs) is checked against the Lean rendering. `shellReadiness` checks the visible editor and footer hints while a private command outlives the model turn, through its exit and successful `/quit`. [Terminal tests](../tests/cli/terminal.rs) hold a request open across ten combinations including permission, private mode, interruption, late completion, recovery and rewind of a mixed prompt. They record execution, copies of output in requests and transcripts, and attached image counts. |
| [Switch](Coder/Switch.lean) handles empty and populated forks, a fresh chat and the next prompt's turn budget. It composes the preference history and agent bounds. | [Branch tests](../tests/cli/options.rs) drive eight combinations of command, history and launch flags. They observe session creation, prior input, active settings and saved settings. [Budget tests](../tests/cli/limits.rs) count calls and stops across nine switches with a cutoff followed by a possible answer. |
| [Draft](Coder/Draft.lean) preserves drafts across retries and navigation. Recovered command output cannot change image selection. Recall excludes clipboard captures and command output while retaining file order. | [Terminal tests](../src/terminal/tests/attachments.rs) drive 32 combinations of file drops, clipboard images, busy turns, command output and recovery through the editor, session writer and replay. Another 32 cases submit after four Up or Down keys, starting with or without a capture. |
| [Preferences](Coder/Preferences.lean) projects any sequence of resumed runs, messages, explicit selections and external updates onto the saved settings. An unflagged resume sees exactly those settings. | [Options](../tests/cli/options.rs) compares provider requests, saved JSON and the next unflagged request for eight combinations of mode, model and effort. Two command cases check independent changes. A terminal case adds a concurrent writer and checks the refreshed transcript and route. |
| [Launch](Coder/Launch.lean) selects the first eligible record in any newest-first list. The default picker and terminal `-c` agree, both print flags agree, and a new session is needed exactly when no row qualifies. | [Launch tests](../tests/cli/history.rs) check which session file receives a submitted message across 16 cases. They drive terminal `-c`, the default picker, and both print forms with and without local chat and task history. A newer session in another directory is always present. |
| [Binding](Coder/Binding.lean) keeps an editor-owned server name reserved across arbitrary reconnect histories. An invalid marker requires reconnection. | [Editor matrix](../tests/cli/acp.rs) resolves the same name through the real CLI and a live ACP broker. Three session histories and five marker states yield 15 cases. The test checks which process answered, whether the global worker started and which failures the CLI reported. |
| [Attachments](Coder/Attachments.lean) proves that legacy image ranges are disjoint and earlier numbers stay reserved after a rewind. | [ACP session replay](../tests/cli/image_parity.rs) records `imageOwners` across a missing file, a rewind, a named attachment and a legacy handoff. The model assumes decoded numbers and excludes ambiguous files. Filesystem operations remain outside the proof. |
| [Invocation](Coder/Invocation.lean) proves that rejected launches leave the modeled home unchanged, ordinary chats stay available and both positions of the runner JSON flag agree. | Lean renders the [Rust dispatch decision](../src/invocation.rs). `launchConflicts` measures eleven [process invocations](../tests/cli/invocation.rs), including the exit code, unchanged home and presence of a result line. Clap and the filesystem remain outside the proof. |
| [Choice](Coder/Choice.lean) proves that a valid indexed packet selects a position exactly when it contains a unique primary, and that a missing index is allowed only in a singleton. | Lean renders the [Rust selector](../src/chat/choice.rs). `choicePackets` compares 85 arrays of zero to three choices. `primaryChoice` captures [real commands and replies](../tests/cli/limits.rs) from JSON and streamed alternatives, including billing and saved history. JSON decoding and the HTTP stack remain outside the proof. |
| [Progress](Coder/Progress.lean) proves when a note is due, the budget bound, rearming, visible reset and saturation. | Lean renders the [Rust scheduler](../src/progress/reminder.rs). `timedNotes` captures clock boundaries. `progressNotes` measures notes on twelve requests and their journal indexes in a [CLI run](../tests/cli/progress.rs). The model takes visibility as an input. Rust tests exercise ANSI stripping and Unicode widths. |
| [Vim](Coder/Vim.lean) proves bounds, multiplication before saturation and invariance under swapping counts. | [Composer tests](../src/terminal/tests.rs) capture remaining and restored word counts in `vimCounts`. Lean renders the [count functions](../src/terminal/vi/count.rs). The deletion examples start at the first word. Grapheme segmentation, folded content and input decoding are tested separately. |
| [Imports](Coder/Imports.lean) proves snapshot idempotence, conservation for nondecreasing totals and selection of the last complete usage across a revision history. | [Local usage logs](../tests/cli/stats_parity.rs) check per-model calls and totals with `uniqueUsage`. Lean renders the [duplicate decisions](../src/stats/duplicates.rs). Decoding, grouping by identity and reading files remain outside these proofs. |
| [Worktree](Coder/Worktree.lean) proves that incomplete listings and isolated stale records fail, successful merges exclude both directions of a path collision, and ignored files prevent removal. | [Git tests](../tests/cli/git_parity.rs) compare eight merge decisions, branch movements, file contents and removal outcomes in `ignoredPaths`. Lean renders the [registration predicate](../src/git/registration.rs). Git output, parsing, case folding, the Rust path index and filesystem operations are outside the proofs. |
| [Retry](Coder/Retry.lean) proves when a provider failure permits a request batch, network recovery or fallback and bounds accumulated waits. | [Loopback trials](../tests/cli/gateway.rs) compare ordered retry layers, attempt numbers, calls and outcomes for 11 failure schedules. `heartbeatDeadlines` compares the production stream timer at five fixed instants after pings, keepalives and reply deltas. `Heartbeat.stall` and `Heartbeat.reset` cover expiry and renewal of the four-interval grace period. `heartbeatRecovery` compares the stream layer, attempt and zero-wait flag after an expired HTTP date and a heartbeat-only stream. The live server schedules pulses from one monotone origin; late wakeups do not shift later deadlines. The kernel checks the [retry decision module](../src/transport/retry/plan.rs). Parsing headers, converting seconds to durations and operating system timers remain outside the model. |
| [Trust](Coder/Trust.lean) accepts only explicit grants, remembers refusals and preserves every other folder's decision over a sequence of writes. The model assumes canonical path keys and JSON decoding. | [CLI and terminal](../tests/cli/setup.rs) check malformed settings, refusal on restart and 16 choices across adjacent repositories with similar names. Lean also checks the [complete decision and update module](../src/project/trust.rs). |
| [Startup](Coder/Startup.lean) preserves saved contents across any sequence of busy and failed loads. A busy session retains its previous diagnostic. | [Standalone CLI](../tests/cli/history.rs) checks eight combinations of lock ownership, valid or malformed metadata, and text or JSON reporting. It checks exit codes, diagnostic creation and byte-for-byte preservation on failure. [Startup retries](../tests/cli/task_start.rs) compare crash counts and initial prompt delivery across lock contention, failed setup and recovery in both output modes. |
| [Discovery](Coder/Discovery.lean) keeps the gateway list route independent of the inference protocol. Only a named credential can produce an authentication header. Only direct Messages discovery uses the native key header. | [Discovery](../tests/cli/gateway.rs) checks the URL and headers at a loopback service for 18 combinations of direct or gateway routing, three protocols and three key settings. The model covers custom endpoints with a fixture key, a missing key name or explicitly disabled authentication. |
| [Agent picker](Coder/AgentPicker.lean) distinguishes duplicate IDs by login, requires consent and a fresh selection, and keeps native history separate. | `agentPicker` compares [a terminal and local ACP server](../tests/cli/antigravity.rs) with the model using screen labels, session counts, permission responses and actual requests on both connections. |
| [Picker](Coder/Discovery.lean) proves that each live row comes from its own connection and current login revision. [Selection](Coder/Connection.lean) rejects stale or unauthorized switches and commits the selected pair without changing the home model. | [Picker](../src/terminal/picker.rs) records loading and result counts for 12 combinations of connection change, login change and provider outcome. [Terminal tests](../tests/cli/setup.rs) cover errors, empty lists, hidden models, retries and matching custom profiles. `modelSwitch` observes duplicate IDs, cancellation, key rotation, consent and the next requests before and after restart with two loopback providers. |
| [Transport](Coder/Transport.lean) preserves an installed TLS backend and excludes the modeled crash over arbitrary event histories. Eligible upgrade rejection disables further upgrades for that connection. | [Terminal](../tests/cli/terminal.rs) launches `coder --allow-bash`, sends `hey`, rejects two TLS ClientHellos, runs `/status`, checks zero model calls and quits normally. [Runtime](../tests/cli/runtime.rs) independently observes GET, POST, POST across two prompts after a rejected upgrade. |
| [Agent](Coder/Agent.lean) bounds model calls, tool requests and executions for arbitrary reply lists. Incomplete calls cannot increment executions. Terminal states are stable. | [CLI histories](../tests/cli/design.rs) record the scripted inputs, final status, persisted model and tool counts, and bytes appended by Bash. Cases include refused permission, incomplete arguments marked by the provider, a cutoff, empty replies and a reset of the empty-reply count. |
| [Journal](Coder/Journal.lean) bounds each reserved slot to one launch, preserves completed counts and ignores stale checkpoints. | [Crash recovery](../tests/cli/pairs.rs) kills a real process during its second Bash command on three APIs. Twelve observations cover legacy and current forks, parent recovery and a stale checkpoint. They include tool availability, interrupted results, appended bytes and tool, Bash and model counts. |
| [Effort](Coder/Effort.lean) preserves the exact reported list for the matching connection and model, including explicit empty lists and IDs outside the fitting ranks. Wrong scopes, model IDs and invalid dates cannot supply levels. | [Source cases](../src/catalog/tests.rs) compare 12 scoped cache scenarios against Lean. [Terminal tests](../tests/cli/catalog.rs) capture three provider menus and the effort actually sent to a loopback Responses server. These check the resolution mechanism, not live account entitlements. |
| [Effort fitting](Coder/Effort.lean) minimizes distance for ranks 0 through 8, breaks ties upward and prefers a positive choice to off. | [Catalog](../src/catalog/tests.rs) exercises the production lookup and fit for 512 subsets and nine requested levels. [Freehand comparison](../src/agent/conformance.rs) checks the source catalog separately with `make parity`. |

## What each test contributes

[Suite.lean](Suite.lean) compares [the test plan](rust-tests.txt) to
libtest discovery, then checks the name and outcome of each test in
the fresh reports. Rust unit-test UI messages go through libtest's per-test
capture instead of writing into concurrent result lines. The CLI under test
still uses its real stdout and stderr. The first column is `core`, `macos`, `editor` or `reference`.
The second column names the Rust test. The optional third column names
its semantic observation file and matching definition in [Coder.lean](Coder.lean).
The [Rust writer](../src/receipts.rs) checks that the libtest thread owns
the observation in the plan and opens a new file exclusively. A second
writer fails before changing the first result. The Lean runner checks the
exact sets of compiled tests, outcomes and observation files.
The primary run ignores reference tests, checked separately when Freehand
is present. The `editor` case must pass if the pinned Neovim fixture was
provisioned before the run; otherwise it must be reported as ignored. The
runner records that prerequisite in `neovim-ready` independently of the
Cargo output. See [editor setup](../doc-for-agent/parity-tests.md#neovim).

The inventory check is a Lean program that reads Cargo reports. It trusts
the assertions in each ordinary Rust test. Semantic replay additionally
compares measured behavior to an independent model with a kernel-checked
theorem. Preserve process, I/O and integration coverage when consolidating
tests. Remove a redundant scenario only when the remaining harness still
exercises its inputs and observes its effects.

## Parallel evidence collection

After the Rust inventory and minimal TLS check, [check.sh](check.sh) runs the
example tests and batches locked MBX builds by package. No two workspace
builds run at once. The [collector](evidence.py) then runs 14 offline commands
from the verification target. They reuse binaries, **not receipts**. The
release witness, viewer receipts, test-owned trajectory observations and MBX
reuse control stay outside the pool. It never requests live provider access.

Five concurrent producers reserve one slot each. Sigil reserves three more
for its four groups of comparisons, and registry validation reserves two more
for three independent calibrations: at most ten scheduled slots. This is a
worker budget, not OS CPU affinity. Each calibration uses one Cargo job and
one test thread in a new offline fixture tree without an inherited cache.
Candidate grading is unchanged. The [Rust pool](../benchmarks/fixture_pool.rs)
joins contiguous groups in input order. Sigil shares one frozen program,
keeps its dependent loopback cases together and excludes timed sample runs
from parallel comparisons.

Each command gets a fresh subdirectory under `producers/`. Only after every
command succeeds and every expected file is present and nonempty does the
parent link the files into the fresh run, without overwriting existing files.
The shell independently lists the observations for replay. `task-registry.json`
is the calibration report, not a numeric Lean observation. Per-command and
pool wall times are printed separately and never enter the proof.

[EvidencePool](Coder/EvidencePool.lean) proves the slot bound and ordered
serial equivalence given the same indexed results. `evidencePool` records the
slot reservations and actual file counts. `fixtureOrder` exercises serial,
three-way and four-way collection with repeated values and delayed completion.
[The probe](control_probe.py) also rejects duplicate, stale, missing, empty,
over-budget and failed producers. These checks do not prove OS isolation or
determinism for arbitrary commands.

Use `CODER_EVIDENCE_SERIAL=1 make check` to run just the evidence producers
(including nested comparisons) serially, or `make check-serial` to serialize
both producers and mutation checks. Both collect fresh evidence and run the
full gate; neither disables normal Cargo or Rust test parallelism.

## Parallel negative controls

After successful replay, `check.sh` writes the source and observation changes
in declaration order to `controls.plan` (six NUL-delimited fields per job).
[The runner](controls.py) resolves Lean through one `lake env` invocation and
runs a fresh `lean -j1` per change. The pool defaults to 10 workers, and
other Lean stages default to 10 threads. Set `CODER_VERIFY_JOBS` to
an integer from 1 to 32 to override it. `make check-serial` runs with one
mutation worker and serial evidence producers.
Use fewer workers on memory-constrained hosts.

Each job reads the verified equation and writes only inside its own indexed
directory under `controls.*/`. Several jobs may mutate the same theorem.
A no-op edit, a worker exception, a crash or an unrelated Lean error fails
the run. Acceptance requires Lean's single `decide` refutation of the intended
equation at the expected location. Messages are reported in plan order.
Do not rebuild the imported Lean modules during the run.

[ControlPool](Coder/ControlPool.lean) proves agreement with serial evaluation
for a permutation of the same job verdicts, given an ordered report. It also
proves that acceptance requires all indices exactly once and no false verdicts.
[The probe](control_probe.py) checks out-of-order work, exception propagation
and diagnostic classification. The `controlPool` receipt covers complete,
missing, duplicate, reordered, extra, failed and empty reports. The model does
not prove Python scheduling, subprocess execution or Lean's diagnostic format.

To time **only** the negative controls, use an unchanged, trusted local
implementation evidence directory from a passing run. Substitute its absolute
path for `EVIDENCE`. This writes new isolated outputs, not a new verification
receipt. It cannot replace the full gate.

```sh
cd verification
for jobs in 1 10; do
  CODER_VERIFY_JOBS=$jobs mise exec -- lake env python3 controls.py "$EVIDENCE" || exit 1
done
```

## Replay and trust boundary

[The runner](check.sh) builds the proofs, runs the complete locked all-feature
Rust suite, then repeats the TLS witness without default features. The two
TLS captures must match. Each run writes fresh numeric arrays, revision,
working-tree status, toolchain information, proof source and logs under
`target/verification/implementation.*/`. A missing receipt fails the check.
[The case inventory](Coder.lean) computes the expected rows independently.
Generated theorems use `by decide` on exact list equality, including order and
multiplicity. For source files, `check_source` composes proofs for the rendered
fragments using `String.ofList_append`. This avoids repeatedly encoding long
prefixes as UTF-8. The kernel checks the original equality of the `include_str`
literal and the complete model rendering. Source mutations still require
`decide` to report the changed equality as false, independently of the tactic.
[The audit](Audit.lean) checks transitive dependencies against
`propext`, `Classical.choice` and `Quot.sound`. Model logs and predictions are under
`target/verification/model.*/`. The negative controls require Lean to reject
duplicate debits on recovery, a replay of an ambiguous gateway request, double-counting an inherited receipt,
overlapping labels, a one-token default budget, an impossible reserve, a misplaced reserve label, bold usage, a half-cell shift or a gap at the price divider, a custom reserve stranded at the end of the window, a misplaced default divider at the start of the reserve, delayed compaction for Astra, automatic adoption of another Codex user, a cancelled Codex login replacing the active connection,
a substituted screenshot in the resumed terminal request,
a filtered sh starting a login profile, a forwarding instruction using the wrong port, a fork following a linked prompt,
an extra Bash write during a denied launch, a terminal fault marked retryable,
lost retry advice, a reversed hook policy, an early hook invocation before a
malformed entry, a subcommand overriding a task, a changed home on rejection,
selecting an alternate choice, accepting two primary choices,
executing an alternate tool, a fourth reminder, an early reminder, suppression by invisible text,
reassignment of a missing image, addition of Vim counts,
deletion of too many words, an incomplete record replacing complete counts, a duplicated
charge, an edit losing repeated items, a stale worktree registration, a merge overwriting an
ignored file, an extra request after a zero wait budget, a new batch
without server advice, an unknown setting granting trust, a refusal changing another
folder’s trust, a missing test, a busy runner writing a diagnostic, an inverted Rust privacy check, a dead composer
after TLS failure, continuation of the wrong session, a clipboard marker
leaking into recall, a discarded reply remaining visible after disconnect,
an image selected by a recovered command, a follow-up charged to the
completed turn, an inclusive spending comparison, a rejected ACP prompt
in the transcript, a tool override, an uncharged refusal followed by a main
request, a stale summary that replaces a concurrent edit, a cut before
all results have arrived, a previous result masking an interrupted call,
an inverted checkpoint generation check, lost counters after recovery,
an inverted call ID comparison, a late result after an interrupt, a
conflicting command suffix, a lock surviving its last owner, deletion
of a busy session, an inverted terminal prefix bound, an unexpected editor
launch, a split report leaking into a prompt, a weakened filename check,
a URL selecting a local file, a backup name attaching a different image,
a file reusing a clipboard number, a subtotal reported as complete, a
discarded provider quote, a positive charge lost to rounding, an absent
counter treated as zero, a quote treated as a token count, a negative
price in an export, overlapping reads accepted as free input, a negative
rate authorizing a request, a negative rate imported from a catalog,
a long summary missing its ending, a reversed private paste guard, an
expanded paste becoming a command, a partial deletion of a folded block,
a private command reaching the provider after resume, a write shutdown
before the reply read, a queued reply lost on peer close, a malformed
MCP page treated as final, a partial list published on failure, a
malformed tool result accepted as successful and a media file written
before rejecting an invalid content block, trimming a live folder name,
ignoring a snapshot lock, prematurely deleting a trace, deleting a
live snapshot after preview, admitting a blank session ID, removing an
ambiguous session, publishing an incomplete export, accepting an
oversized trace prefix and duplicating an item after a crash.

[Paste](Coder/Paste.lean) uses the same ordered checks for its prefix
decision and the Rust it renders in [paste.rs](../src/terminal/paste.rs).
It proves the size boundary, protection of leading blocks, explicit
prefix handling, preservation on recall and the private route through
the manual shell policy. It also proves cut and yank restore the block
and checks numbering across refresh and session switch. The model assumes
normalized scalar counts, line counts and a matching leading block.
[Editor tests](../src/terminal/tests/attachments.rs) measure 48 combinations
of prefix, size, typing and expansion and six edit sequences. A
[terminal test](../tests/cli/terminal.rs) checks real queued and resumed
requests against a loopback provider. Parsing, keyboard input, shell
execution and persistence are tested at those boundaries.

[Pricing](Coder/Pricing.lean) interprets the subtraction expressions and
renders them into [partition.rs](../src/usage/partition.rs). The source
comparison also checks the rate validation and weighted sum against the
Rust template. The model uses signed integer microdollars per token.
`cachePrices` and `catalogRates` compare observations with the expected
behavior after normalization. Decoding provider fields, selecting a price
tier and evaluating the floating-point sum are tested at the process
boundary. Their general correctness remains outside the proof.

[Accounting](Coder/Accounting.lean) measures prices in billionths of a
dollar and rounds the displayed total to millionths. The `partialUsage`,
`usageQuotes` and `roundedUsage` observations read saved Rust metadata.
The history theorems prove that saving and reading the modeled flags
preserves the completeness of each total for arbitrary call lists.
Lean interprets the required fields and renders the same checks for
[evidence.rs](../src/usage/evidence.rs). The runner checks the entire file.
The `usageReports` and `savedUsage` observations compare the availability of
counts and prices in Markdown, HTML, statistics, status, usage and the exit
summary for five provider replies and nine saved records. The model uses
integer amounts and classifies fields as absent, valid or invalid. JSON
decoding, floating point conversion, formatting and the Rust compiler
remain outside the proof.

With [Harbor and Docker](../doc-for-agent/harbor.md) installed,
`make prove-harbor` runs seven trials. [The exporter](../tests/harbor_results.py)
compares saved metadata with Harbor's published results and writes one
numeric row per trial. Each optional total uses zero for absence and the
successor of a known amount, including a measured zero. Lean checks the
exact rows, including the stop reason and request count, and rejects both an
invented zero cost and a turn cap reported as normal completion. This extra check trusts
Harbor, the adapter's environment and the exporter for measurement.
With Harbor installed, `make prove-harbor-native` uses the same exporter,
provider and Lean comparison against a [native run](../tests/harbor_native.py).
It measures the adapter context directly. Only Docker checks the Harbor
verifier reward. The ordinary `make prove` checks the accounting theorems
without the optional Harbor dependency.

[Draft.lean](Coder/Draft.lean) proves that searching through an available
number yields the first number free of visible markers. It also proves
the error bounds for truncated KB sizes and rounded MB sizes with ties
going to the even digit. The `attachmentLabels` observation compares the
rendered size characters with the model at eight file sizes. Each case
checks a clipboard capture followed by a dropped file removed before
submission. The [test](../src/terminal/tests/attachments.rs) compares the
saved bytes, displayed numbers and provider message separately. The model
uses integer arithmetic. The Rust decimal formatter is exercised by the
observations and remains outside the proof.

[ImageBoundary.lean](Coder/ImageBoundary.lean) renders the [filename rules](../src/images/boundary.rs).
It treats whitespace classification and path resolution as inputs. In the
model, two reads of a path with at least three characters always contain
one burst of two or more characters. A run of individual keystrokes stays
ordinary text. The proof assumes a contiguous edit and a complete path.
The regex, event dispatch, filesystem, renderer and compiler remain trusted.
`finder` checks actual request text, attachment counts and original PNG
retention through a file replacement. `imageMentions` checks image counts,
`fileCompletion` checks quoted characters and image delivery, and
`busyDrops` checks queueing and capture identity through recall.

[Terminal.lean](Coder/Terminal.lean) renders the [recovery rule](../src/terminal/vt/reports/policy.rs).
The proof takes the recognized length, pause and boundary flags as inputs.
It trusts the byte recognizer, timing, Rust renderer and compiler.
The `splitReports`, `pastedReports`, `terminalKeys`, `firstMessage` and
`terminalModes` observations check those interfaces on concrete inputs.
Split tests inject a timeout only after at least three bytes. A lone Escape
can be a key. Without a pause, digits in the draft can also be part of an
unfinished value. The recognizer takes the longest valid prefix in that case.

[Startup.lean](Coder/Startup.lean) also models ownership during a locked
operation. A refresh retains a managed reference while replacing the
session. The last owner explicitly unlocks, regardless of unrelated copies
of the file descriptor. The proof assumes successful operating system calls
and that the reference count matches the session owners. It excludes the
explicit release at the idle prompt. The [lock test](../src/history.rs)
tries a second real lock as each owner leaves, for one to four owners and
zero to three duplicate descriptors. The [picker test](../src/terminal/tests.rs)
compares the visible choices and trash marker with the model for both
confirmation keys, with and without a competing lock.

[Playback.lean](Coder/Playback.lean) models the serial execution journal.
Its rules render [playback.rs](../src/history/playback.rs). The model
assumes validated identifiers and one active tool. It proves a bound on
matched outputs for every event sequence. The legacy scan retains a count
and a possible common value. Its fold equals the full-list specification
and remains ambiguous after a conflict. These proofs assume correct event
parsing, argument escaping and extraction of candidate prefixes. File
access, UI rendering and the mapping from JSON to the model are tested by
running Coder. [Six handoffs](../tests/cli/pairs.rs) repeat real process
loss across three APIs, switching between ACP and standalone tasks in both
orders. The observations include editor status, the next provider request,
file effects and session counts.

[Journal.lean](Coder/Journal.lean) models the saved prefix as a list of
completed results. A Boolean records whether each result has a shell exit
code. The model proves the totals for arbitrary prefixes, restoration with
the matching generation, rejection of stale data, preservation of totals
for older files and idempotence for repeated recovery. It renders the same
ordered rules as [recovery.rs](../src/session/recovery.rs). The source check
trusts the renderer and Rust pattern matching. The model assumes the counts
fit in 64 bits and each successful commit advances the generation. File
replacement, process death, serializer correctness, external side effects
and construction of native result blocks remain outside this proof.

[Pairs.lean](Coder/Pairs.lean) projects the reverse history scan onto a
single ID. Calls consume later results one at a time. A user prompt clears
the available results. The proof for repeated IDs covers any number of
exchanges with one occurrence of that ID in each. The model uses the
journal's resume transition for saved and interrupted slots. It renders
the Boolean expression for [boundary.rs](../src/compaction/boundary.rs)
and assumes a chronological list of candidates inside the token budget.
Extracting IDs from native messages, computing the budget, merging result
blocks and persisting recovered rows remain process-tested boundaries.

[Compaction.lean](Coder/Compaction.lean) renders both lists of reserved
keys and the predicate in [options.rs](../src/agent/options.rs). This
comparison trusts Rust string equality, slice membership and the renderer.
The model uses the spending policy before each part. Its inputs distinguish
transport failure from a returned reply, and include the charge, retry count
and whether the reply is usable. It assumes the caller correctly determines
whether the transcript changed and whether the replacement is smaller.
Provider parsing, token estimation, the choice of cut point and file writes
are exercised by the process tests.

[Spending.lean](Coder/Spending.lean) interprets an ordered list of decision
rules and renders it as [admission.rs](../src/agent/admission.rs). The kernel
checks the full file. The history model assumes one successful call per
accepted prompt, nonnegative charges in a common unit and a fixed cap.
The comparison assumes the same ordering for Rust's floating-point amounts.
Decimal parsing, rounding, pricing, session I/O, the renderer and the Rust
compiler remain outside this proof. The process cases exercise those
boundaries with a local provider.

[SessionEconomics.lean](Coder/SessionEconomics.lean) takes normalized
counts and nonnegative integer prices as inputs. Rust converts rates to
picodollars, declining unsupported precision or overflow. Existing journal
costs and spending limits keep their own rounding. The lifecycle model
rejects repeated tickets and shows that an unknown summary charge stays
unknown across arbitrary event sequences. It models snapshot integrity as
a validation result; the Rust tests exercise serialization, version checks
and the checksum. The checksum detects mixed or damaged state, not forgery.
`upgrade_history` applies to verified version 1 ledgers: upgrading, saving and
reopening on another route preserves the durable result for the same future
events. `legacyLedger` compares the loaded counts, cache evidence, charges and
compaction history before and after a JSON round trip, and checks rendered
notices for the old savings, extra-cost and break-even variants. `compactionTotals`
compares the PTY footer metrics after a split summary, restart and continuation,
then the saved charges and token counts before and after a model change.
`sessionEconomics` also compares complete footer rows at 12, 40, 60, 61 and 100
columns with Bash off and on. These samples do not prove every terminal layout.

The recovery proofs assume stable unique billing IDs, atomic metadata
replacement, a journal membership check and a single writer per session.
They do not establish filesystem durability or remote provider billing.
The process tests kill a running request and reconstruct committed receipt
states with and without a journal row. [Billing.lean](Coder/Billing.lean)
classifies request evidence and follows the debit, journal append and
transcript merge separately. Rust tests exercise HTTP responses, an idle
Copilot adapter and its synthetic 400, a refused connection, pending
checkpoints, fork recovery and original timestamps in `stats --days`.
The model checks arithmetic, not the accuracy of provider usage reports.
No charge can be reconstructed for a transport failure with no usage evidence.

[Hooks.lean](Coder/Hooks.lean) models a hook by its position, validity and
return status. It renders the two branches of [plan.rs](../src/hooks/plan.rs).
The proof assumes a fixed sequence of validation and command outcomes.
It trusts the renderer, Rust iterator and Result semantics, configuration
parsing, and the shell. The CLI comparison uses files written by real
commands to check the invocation order and the effect on Bash.

For the two pure shell predicates, [Manual.lean](Coder/Manual.lean) defines
the semantics of conjunctions over immutable Boolean parameters and renders
them as Rust. The kernel checks the entire policy file against that rendering
on every run, including the parameter names and negations. This link trusts
the small renderer and Rust's implementation of the Boolean operations.
Argument construction, parsing, queue scheduling, shell execution and the
compiler remain outside that source check. The PTY cases exercise those
boundaries with a loopback provider.

[Steering.lean](Coder/Steering.lean) also renders the four predicates and
the follow-up constructor in [origin.rs](../src/terminal/origin.rs). The
kernel checks the whole file, including the original spellings used for
display and the expanded prompts used on the wire. This trusts the renderer,
the Rust enum, `matches!`, iteration order, `Input::prompt` and string joining.
The delivery model assumes ordered
acknowledgements, one per send, with no consumption until a continuation
starts. The model counts positions even when two prompts have the same
text. The terminal comparisons exercise that case independently.

The follow-up model starts with the pending positions at a response
boundary. It composes the agent's per-turn bound with the decision to
continue, restore input or open one new turn. Cost admission uses amounts
in a common unit. Pricing, floating-point accounting, lock acquisition
and terminal scheduling are outside that proof.

The transcript proof starts with an ordered log tagged by ownership. It
assumes commands are durable, the removal list contains exactly the
provisional positions and the Rust operations on indices implement the
modeled arithmetic. The tests exercise tagging, terminal rendering, queue
recovery and persistence. The proof does not cover those effects or
retract text already written to plain stdout.

The trace model works with sequences of item identifiers. Its validity
checks render the Rust conditions in [delta.rs](../src/trace/delta.rs).
The kernel compares that file, including the iterator expression for the
common prefix. The theorems cover mathematical lists and natural numbers.
Tests exercise Rust iterator behavior, files, JSON, hashing
and transport. The paired runtime fixture also compares the rebuilt request
to every byte received by its local HTTP server.

The selection model assumes a fixed directory listing, valid string names
and Rust’s blank-input classification. It renders the directory checks
in [selection.rs](../src/history/selection.rs). The proof relates a streaming
scan to filtering the entire list before checking metadata. Publication
models an occupied destination and the result of rendering. Tests exercise
actual argument parsing, temporary files, permissions and link handling.
The model does not address concurrent filesystem changes.

The retention proof assumes reported filesystem states and lock outcomes.
It renders the path checks and compares the [lock helper](../src/maintenance/retention.rs)
to its Rust template. The process tests exercise real advisory locks,
modification times and filesystem deletions. The model does not prove
atomicity against simultaneous changes by other processes.

The tool outcome model starts with decoded content and flag categories.
It renders the [result check](../src/mcp/outcome.rs) and models whether
valid, printable or media-bearing results produce output. The block check
requires a type and checks the string in text blocks. Other typed blocks
remain extensible. Media decoding, file I/O, permissions, terminal formatting
and process exit codes are exercised by the Rust test.

The pagination model starts with decoded pages, named items and opaque
cursor identities. Its cursor rules and limit render the matching Rust
branches in [pagination.rs](../src/mcp/pagination.rs). JSON decoding,
filtering items without usable names and cursor string comparison are
exercised by process tests. The proof assumes the server reports an
accurate end of the list.

The framing proof starts with chunks of a valid request through its first
newline and a per-read timeout. The client model renders its send and
receive operations into [framing.rs](../src/mcp/persistent/framing.rs).
It proves a queued valid reply survives either peer state, shows how an
intervening write shutdown can lose it and counts one send in this exchange.
It assumes successful writes and a classified reply. The [Unix socket
test](../src/mcp/persistent.rs) forces an early close with a success,
a server error, empty input and truncated JSON. OS scheduling, socket
flags and parsing remain outside the proof.

The draft model starts with resolved text, file, clipboard and command
output parts. It assumes capture identity has already been resolved and
expansion produces an opaque text part. It
models one submission at a time and navigation through submitted rows.
The editor tests inject PNG fixture bytes at the clipboard boundary and
simulate recovery with a restore event. They check persisted image bytes
and both session and cross-session recall. Native clipboard access, parsing
and recovery of a draft cleared with Ctrl+C lie outside these proofs.

The launch model starts with decoded records in recency order. It assumes
valid IDs, stable storage and a fixed project during selection. It covers
implicit continuation and accepting the first picker entry. Explicit IDs,
picker edits and the plain line prompt have separate Rust coverage.

The switch model uses transcript occupancy to decide whether a fork can
proceed. It abstracts away file contents and locks. The terminal comparisons
also check that the parent transcript and configuration stay unchanged.
For an uncapped interactive run, the Rust agent uses the largest unsigned
32-bit integer. The budget proof uses that same upper bound.

The preferences model assumes a stable API protocol and supported choices
that require no change to the other setting. Model-specific defaults,
catalog fitting, transcript conversion and authentication are separate
operations. The concurrent test uses one completed turn between prompts.

The Rust harness, fixture setup, observation encoding, compiler and OS are
trusted. The TLS fixture observes ClientHello bytes before encryption. HTTP
methods come from a separate loopback fixture. The main agent model assumes ordinary
storage and scheduling, a fixed permission per prompt, distinct tool slots,
one tool at most per reply, no compaction or concurrent steering, and no
transport retries beyond the modeled fallback. It describes the dual-provider
startup hazard explicitly. It makes no claim about every possible Rust panic,
a remote service, or every path in Coder. The universal results apply to the
Lean definitions. Agreement with Rust covers the captured inputs and effects.

Register new Rust tests in `rust-tests.txt`. To extend semantic replay, specify
the rule and prove it, register the theorem in `Audit.lean`, add cases to
`Coder.lean` and collect observations through the real Rust entry point.
Add the observation name to the test's row in `rust-tests.txt` and verify
that changing a captured outcome fails replay.

## Usage repair benchmark

The [Rust benchmark](../benchmarks/README.md) checks the public API of a
standalone accounting fixture. [UsageRepair.lean](Coder/UsageRepair.lean)
models missing reads, cache-aware tier selection, and restoring a settled
ledger prefix exactly once. The gate compares `usageRepair` with 14 actual
reference observations, checks the broken starter and each of five mutations,
and rejects a receipt that duplicates a settled payment. This is a synthetic
calibration, not a provider run or a proof of arbitrary candidate code.

## Benchmark trajectory evidence

[Trajectory](Coder/Trajectory.lean) separates archive integrity, ordered
request/response and tool/result coverage, measured accounting and grading.
The [archive adapter](../benchmarks/trajectory/evidence.rs) checks content hashes,
model and effort, links successful provider responses to usage by request
number, and invokes Coder's native request reconstruction on the copy. It
trusts local capture and the supplied grade. Integrity does not imply success,
and a failed grade does not remove usage. `trajectoryEvidence` compares a
synthetic matrix including failed, censored, gapped and unmeasured evidence.
The gate rejects counting unknown telemetry as measured. A separate loopback
ACP drill creates all four policy sessions with a tool call, removes the
original disposable sessions and traces, verifies the copies and detects
journal corruption. It does not use a live provider or real session material.
See the [capture protocol](../benchmarks/reports/TRAJECTORIES.md#private-four-policy-acp-benchmark-archive).

`coordinatorDecisions` checks all 32 combinations of registration, ACP completion,
public tests, probe results and score availability. Lean rejects a changed
receipt that passes an ungraded completion. The [Rust coordinator](../benchmarks/trajectory/coordinator.rs)
is also exercised end to end in two loopback batches: four scripted repairs
and four one-turn interruptions. This tests real ACP dispatch, grading and
sealing, not the external Docker isolation boundary or provider billing.

`cleanupDecisions` covers all 32 combinations of workspace ownership, verified
archives, matching source evidence, saved results and journal persistence. Lean
rejects deleting before journal persistence. The matched drill also changes an
original journal, adds an unowned entry, checks both block cleanup, and verifies
completed and interrupted archives after successful, repeatable teardown.
This is not a filesystem crash-safety or container isolation proof.

## Benchmark task admission

[TaskRegistry.lean](Coder/TaskRegistry.lean) requires validated status, a
compiled driver, matching inputs and bounded requests. It proves that admission
requires all four and that every member of an accepted nonempty suite qualifies.
`taskAdmission` checks the [Rust decision](../benchmarks/tasks/registry.rs)
across 32 combinations and rejects a mutation that admits a planned task.
Separate Rust tests cover invalid TOML, duplicates, stale fingerprints, limits,
selector conflicts and incomplete suites. The conformance gate runs `tasks
validate` against the embedded registry, including reference and mutation
calibration. The model does not prove the TOML decoder or hash implementation.

## Scheduler and Pareto observations

[SchedulerRepair.lean](Coder/SchedulerRepair.lean) models atomic queue operations,
proving that stale leases have no effect, settlement prevents a second finish,
and draining does not make a retired ID reusable. `schedulerRepair` compares 16
predictions with the [Rust probe](../benchmarks/tasks/002-concurrent-scheduler/probe.rs).
Two concurrent scenarios check winner-independent invariants. The negative
control lets a stale worker finish a reissued job. This is not a proof of thread
scheduling, lock correctness or every possible interleaving.

[Pareto.lean](Coder/Pareto.lean) proves successful eligibility, absence of a
strictly better alternative and tie behavior for already accounted coordinates.
`paretoFront` compares the [Rust classifier](../benchmarks/trajectory/pareto.rs)
with seven cache-priced examples, including same-axis improvements and a failed
attempt cheaper and faster than all successes. Lean rejects promoting that
failure. Rendering uses recorded ledger amounts, not the synthetic example
prices. Rust checks the pilot, report validation, ties and an empty frontier.

## Staged configuration migration

[ConfigMigration.lean](Coder/ConfigMigration.lean) proves canonical stability,
idempotence, modern alias precedence, cross-layer overrides and rejection of
invalid bases for parsed numeric settings. `configMigration` compares 21 rows
with the [concrete migration probe](../benchmarks/tasks/003-config-migration/probe.rs).
Concrete grammar, extensions, byte stability and the temporary legacy-first
bridge are tested in Rust, not proved by the numeric model.

`milestoneBudget` compares 20 turn allocations. Lean proves the sum of equal
per-prompt caps cannot exceed the selected total. `milestoneGrades` checks 19
checkpoint vectors, including the wrong lengths. Negative controls reverse
alias precedence, renew the entire turn limit, and ignore a failed handoff.
The ACP drill also exercises a changed private checkpoint and interruption
before follow-ups. This is not a proof of Docker or filesystem isolation.

## Local build reuse

[BuildReuse.lean](Coder/BuildReuse.lean) models when one observed build can
count as local reuse. The normal implementation gate checks 24 combinations of
success, hit count, transfer and divergence against the [Rust predicate](../benchmarks/build_reuse.rs),
tests both transfer directions and rejects a zero-hit mutation. This tests the
interpretation of counters, not the correctness of MBX itself. `make prove` always runs Rust through the MBX adapter. The model-only gate
still runs without Rust or MBX. See the
[build guide](../doc-for-agent/build-acceleration.md) for trust boundaries.

## Live benchmark authentication

`Trajectory.liveReady` requires a positive guard and the selected credential
route. For shared Codex, an unrelated API key never substitutes for Coder's
account link or the model/effort preflight. The `liveRoutes` receipt covers
all 32 combinations; the negative control admits a missing link. The Rust
adapter tests separately check the link-only worker file, malformed and
private-only inputs and exact model selection. Live authentication and provider
availability are external checks, not assumptions verified by the fixture.

## Goal conformance

[Goal](Coder/Goal.lean) defines status transitions and computes token units
from the checked cache partition. [Sigil.Goal](Coder/Sigil/Goal.lean) joins
that state to the finalized session ticket, queued input, cancellation, fresh
activation, cumulative spending policy, and independent shell authority.
The graph check compares the finalization and queue edges in `coder.sgl`.
`goalRuns`, `goalControls`, `goalWorkspace`, `goalBatch`, `goalSpending` and
`sigilGoalDenied` come from [CLI tests](../tests/cli/goal.rs), not generated
Lean input tables. The observations include HTTP payloads, saved usage, real
PTY interrupts and [ordered shell markers](system.md#ordered-goal-batches). `pending_recovery_replays_only_unfinished_work`
checks once-only goal charges across four interruption points and two reopens.
[Goal recovery](system.md#durable-goal-recovery) checks `goalRecovery` against actual
process exits on both sides of the billing commit, including a second exit
during journal repair. A saved completion preview does not commit a status.
Negative controls include a direct jump to `ask`, double-counted cache reads,
a late shell action after completion and a spending reset after resume.

The model uses natural-number counters within the Rust counter range. It
assumes one lock owner, validated provider usage and successful persistence
except at modeled recovery cuts. The host checks the minimum turn count for
`blocked`; only the model can assess whether the same obstacle persisted.
A tool reports its status, not a proof of the requested objective.

## Sigil and Coder consistency

[Sigil](../doc-for-agent/sigil.md#lean-contract-for-sigil-and-coder) uses `.sgl`
source. [Sigil.lean](Coder/Sigil.lean) defines permitted guarded transitions
and proves equivalence to an evaluator that rejects ambiguous routes, even
with a fallback. [SigilCoder.lean](Coder/SigilCoder.lean) projects one reply
to a modeled transition using the journal for tool launches. It proves equality
with [Agent.lean](Coder/Agent.lean) at each step and over arbitrary finite
reply histories, and connects this observation to [Design.lean](Coder/Design.lean).
The assumptions are a single prompt, fixed permission, at most one tool per
reply and no steering, recall, queued work or compaction.

The implementation gate checks the two `finish.empty` source lines from
[the design fixture](../benchmarks/sigil/coder.sgl) and requires rejection
of an edited threshold. This checks source text, not the semantics of a full
file. [Replay](Coder/Sigil/Replay.lean) separately predicts `sigilGraph`
(the normalized Retry transitions) and `sigilReplay` (nine traces and six
invalid programs). The [driver](../benchmarks/sigil_replay.rs) invokes the
real CLI without a usable home or PATH. The gate mutates an edge, a count
and a terminal status independently. It verifies the observed rows, not the
whole Rust interpreter; four structural error codes are fixture expectations,
not derivations from a Lean parser.

The [Sigil 0 specification](../doc-for-agent/sigil-language-specification.md)
uses hybrid execution. [Guards](Coder/Sigil/Guards.lean) proves that the
finite endpoint test for one natural-valued selector covers the entire domain.
[Activation](Coder/Sigil/Activation.lean) models readiness from control plus
producer-keyed data, and conservation of distinct activation tickets over
finite poll histories. [Consistency](Coder/Sigil/Consistency.lean) bridges the
retry guard and host turn limit, including arbitrary input after a third blank.
The gate compares the two `finish.empty` lines from both `coder.sgl` and
`retry.sgl`. A [standalone fixture replay](../benchmarks/sigil/README.md#reproduce-the-lean-reply-projections)
checks the five granted text-reply scripts. These are not parser or
whole-program correctness claims.

[Frames](Coder/Sigil/Frames.lean) covers synchronous entry and return, shared
fuel, local bindings, grant attenuation, pending-part blocking and the conditions
for committing a fully preflighted nonempty batch. `sigilFrames` compares six
nested frame sequences and nine automatic compaction paths captured by [an
external CLI driver](../benchmarks/sigil/frames.rs). The gate rejects reused
child IDs, a send before a pending later part, and an erased report for an
invalid summary. These are counts of synthetic events, not prices. The probe
appends a test parent to `coder.sgl` without changing the actual child graph.

[Sigil compaction](Coder/Sigil/Compaction.lean) models eligibility, forced
recovery, pending summary prompts, and conditional preservation of history.
The implementation gate checks six overflow edges in the proposed coding
profile and rejects a second forced recovery. [The parity audit](../doc-for-agent/sigil-parity.md)
distinguishes Rust tests, Lean decision models and the scripted Coding subset.

[Full](Coder/Sigil/Full.lean) projects text-turn observations from `Agent.run`
and `SigilCoder.advance`. [The driver](../benchmarks/sigil_full.rs) measures
current default and explicit Full via loopback and the supplied `coder.sgl` via
synthetic replies. `sigilFull` records three (exit, call count) pairs and graph
probe/recheck counts. These six cases and two negative controls are independent
of the [optional historical rebuild](../benchmarks/sigil/README.md#full-comparison).

[Loopback](Coder/Sigil/Loopback.lean) proves one outstanding receipt at most,
idempotent settlement and the request-history length invariant. The driver
also runs the graph with local HTTP, separately from the script. `sigilLoopback`
rows contain exit class, physical requests, cumulative accounted calls, ordered
request input lengths and persisted transcript length. Six text cases are
followed by fresh-process resume, refusal, malformed content, unsolicited tool,
two broken envelopes and a graph mutation exiting immediately after receipt.
Both broken envelopes fail at `ask` without a graph return or transcript addition.
Only the one reporting 40 input and 2 output tokens (8 cached) must leave a
usage entry. The driver compares both against Full. Mutations drop resumed
history, erase a charge or fabricate usage or transcript growth.
The driver compares normalized request JSON and durable transcripts directly;
Lean checks the bounded projections, not arbitrary HTTP, storage or prices.

[Recovery](Coder/Sigil/Recovery.lean) and the [local HTTP driver](../benchmarks/sigil/compact.rs)
add `sigilRecovery`. Each row records exit (answer, context full, turn limit,
spending limit = 0–3), main sends, summary sends, reported summaries, archives,
settled main turns, automatic skips and post-probe checks. Child site IDs use
the `sigilFrames` order. The suffix is `0` for unknown cost or `1` and a
synthetic microdollar total. `ProviderCache.total` uses the measured read count,
short/extended writes, generated output and the fixture's low tariff for each
40-input request. A rising price threshold triggers the two- and three-chunk
cases; it does not determine the tier of the provider-reported usage.

The 20 bounded cases compare actual Full and graph I/O, with a seeded restart
intent, not a proof of storage atomicity. Four mutations introduce an early
send, allow a repeated forced replacement, ignore a cap or remove the cache
discount. The historical comparison is opt-in and uses the original master CLI.

## Work planner

[WorkPlanner.lean](Coder/WorkPlanner.lean) specifies a bounded checkpoint
controller. It proves admissibility, weighted minimum and Pareto efficiency
on supplied forecasts, team capacity, cache-aware billing including the merge,
measured resource deductions, verdict gating and decreasing rank. See the
[claim boundaries and roadmap](../doc-for-agent/agent-plan.md).
The [independent Rust driver](../benchmarks/work_planner.rs) runs the actual
`coder plan-work` process with its environment cleared. `workPlanner` covers
48 numeric observations including admission, routing, a per-call tariff
boundary, short and extended writes, missing reads, slots, settlement, stale
tickets and retries. The mutation removes 28 price units from a four-worker
wave by ignoring its merge. These are synthetic inputs; the model does not
verify the statistical calibration or the behavior of real workers.

[Sigil tool batches](Coder/Sigil/Tools.lean) check permission, duplicate
rejection, incomplete calls and once-only prefix recovery. `sigilTools`
compares [actual processes](../benchmarks/sigil/tools.rs): terminal class,
HTTP and durable call counts, recorded tools and exits, observed output logs,
recoveries and ordered output codes. Mutations launch a skipped call, release
a duplicate or repeat an interrupted effect. This tests selected kill points,
not arbitrary filesystem failures.

[SigilRepair](Coder/Sigil/Repair.lean) distinguishes same-turn resends,
rollback, removal and refusal. `sigilRepair` compares physical requests,
reported replies, model-call journal entries, repair events and saved slots.
[SigilProjection](Coder/Sigil/Projection.lean) reuses note and compaction
models and checks one-shot recall and pinned limits. `sigilProjection`
compares five replay rows and nine fit/recall/overflow rows; four additional
short resumes compare native and graph outputs directly. Two additional
Hybrid cases check both engines at the original 1,800-token threshold:
the marker is paid but the unprojected request cannot be sent. At 8,000
tokens, the replay fits. A repeated marker is empty output, so the turn
cap applies even though no further note is requested. SIGINT in `sigilTools`
retains a physical effect without inventing a process exit. See the [fixture
contracts](../benchmarks/sigil/README.md#repair-and-projection).

[Steered](Coder/Sigil/Steered.lean) uses the existing steering chain to
predict receipt counts and message order across a completed refusal and
resume. [Manual](Coder/Sigil/Manual.lean) proves that unresolved work needs
both explicit caller authority and admission. `sigilSteered` and `sigilManual`
are compared with the [caller fixtures](../benchmarks/sigil/README.md#trusted-caller-fixtures).
The gate rejects dropped inputs, duplicate charges, erased uncertainty and
manual retry despite denied admission. No price is inferred from these counts.

[SigilCheckpoint](Coder/Sigil/Checkpoint.lean) models when a stored positive
measurement may be extended with a short tail. `sigilCheckpoint` compares
four [seeded CLI histories](../benchmarks/sigil/README.md#usage-checkpoints)
by summary sends, reported replies, archives and child visits. Pinned projection
observations also count actual archive files. The gate mutates a matched and
a stale decision and invents a pinned archive without a summary request.


### Sigil queue and disconnect

[Queue](Coder/Sigil/Queue.lean) derives accepted and returned wire positions
from `Steering`, even with duplicate text. `sigilQueue` checks WebSocket
requests, receipts, steered and ordinary inputs, post-answer deliveries and
pre-request drain visits followed by any pending notes (A = 3, B = 4). A first-turn visit leaves the queue untouched. A
cutoff defers ordinary delivery until the next turn; at the cap a completed
answer stands. The model proves the outer bound for this two-turn schedule.

[Disconnect](Coder/Sigil/Disconnect.lean) checks the provisional continuation
and proves that failed exchanges return every sent position without duplication.
`sigilDisconnect` separates socket and HTTP counts, then compares receipts,
steered and ordinary inputs, the two graph-site counts and the order on the
second HTTP request (A = 3, B = 4). The [CLI driver](../benchmarks/sigil/steering.rs)
also checks complete request history, receipt identity and journal order.
[PaidCut](Coder/System/PaidCut.lean) adds two failed continuations with a
reported predecessor. Both retain its charge, prevent HTTP fallback and
return both notes in order. `socketHeld` checks the [earlier cut](system.md#can-a-reply-disappear-and-still-count-toward-usage)
before acknowledgement against the real interactive terminal. The two
producers compare 62 and 66 fields respectively.
Mutations omit delivery, cross the cap, route a cutoff through the final-answer
site, bill a lost continuation or reorder the recovered queue. These are
bounded graph comparisons, not a proof of general editor or network behavior.

The implementation gate explicitly runs `cargo test -p sigil-runtime` through
MBX because the default workspace member is the CLI. These four regression
tests are separate from the independently enumerated root Rust inventory.
They include a modified graph that attempts delivery with an earlier budget
after an exhausted `BeginTurn` and must stop with `SG103` before delivery.

### Sigil archive failures

[Storage](Coder/Sigil/Storage.lean) models the ordering of settlement, archive,
replacement and retry. `sigilStorage` compares automatic then forced recovery:
nonzero exit, main sends, summary sends, completed summary receipts, ordinary
receipts, archives, failure events, commit events and original prefix retained.
The model has a successful archive branch as well as a blocked one. Mutations
lose the original prefix, mask a forced error or erase a settled summary.
The [driver](../benchmarks/sigil/README.md#archive-write-failure) checks cache
telemetry and charges directly across controls. The model does not derive a
price from these counters. The frozen master's differing forced status is
checked in the optional historical run, not used as the Lean oracle.


### Sigil persistence

[Persistence](Coder/Sigil/Persistence.lean) models a single interrupted
submission and a matching checkpoint, followed by any number of successful
ordinary turns. Recovery clears transient state and is idempotent. The
proofs pin the complete ordered receipt list, including the original summary
ID, and the exact transcript and archive. They assume fresh main IDs, no
concurrent edits, and repaired storage before reopening. The [driver](../benchmarks/sigil/README.md#persistence-and-restart)
compares two resumes per failure schedule, including raw IDs within each task.

Both `sigilBilling` and `sigilReplacement` start with physical summary and
main requests, postings for the original submission, all journaled usage rows
and the model-call counter. Billing then checks summary calls, matching
uncertainty, active intent, outbox, original prefix and receipt completeness.
Replacement checks archive count, checkpoint presence, compacted prefix,
original archive and receipt completeness. The initial overflow counts as a
physical request, not a delivered reply. These projections do not price calls.

[Intent](Coder/Sigil/Intent.lean) independently checks `sigilIntent` and
`sigilPublication` against tests of the shared Rust session. A failed intent
must not introduce a pending ID, send or debit. Reopen cannot publish a
missing result. The [tool rows](Coder/Sigil/Tools.lean) include a real failed
checkpoint write; the final row appends the failing exit flag and usage rows
posted before restart. Mutations also test losing older IDs, duplicate outbox
posting, false usage completeness and repeated archive creation.


### Sigil progress

[SigilProgress](Coder/Sigil/Progress.lean) reuses `Coder.Progress` to model
polling, visibility, resets, bounded reminders and same-turn retries. The
visible/silent schedule agrees with `Progress.requests`. `sigilProgress`
compares four [CLI scenarios](../benchmarks/sigil/README.md#progress-reminders).
Each row starts with progress visits, physical requests, usage events, completed
tools and reminder count, then contains cumulative notes in each request and
individual reminder numbers in journal order. `sigilClock` separately checks
the host helper at controlled instants: `0,1,0,2,0,0,1`. Zero means no note.
After delivery at 122 and a silent response at 123, the old deadline at 180
must not trigger a reminder. The new deadline at 182 does.
Mutations test premature emission, lost resets, missing or disabled notes,
resend polling and an extra turn past the cap. No live-provider timing or
joint steering-and-shell session is inferred from these separate tests.


### Sigil measurement workload

[Overhead](Coder/Sigil/Overhead.lean) counts an initial open, 17 visits per
consumed text reply (including the nested measurement), one tail per cutoff,
two finalization visits for an answer and an extra BeginTurn for exhaustion.
`sigilOverhead` compares independently executed status, calls, visit count,
progress polls and summary submissions for the six `SigilFull.scenarios`.
The latter three counts distinguish skipped child work, another request on
exhaustion and a fabricated summary. The [measurement report](../benchmarks/sigil/README.md#measuring-overhead)
is empirical; conformance checks the work performed, not a performance bound.


### Sigil lease contention

[Lease](Coder/Sigil/Lease.lean) uses `Startup.openTask` and one pending owner.
Any number of busy contenders leave the abstract state unchanged. With
successful writes and direct answers, release and resume add exactly the two
owner exchanges and two postings. `sigilLease` is the [held-request observation](../benchmarks/sigil/README.md#task-ownership-and-resume):
contender exit, busy diagnostic, file change flag, extra request flag, owner
calls, cumulative calls after resume and resumed wire input length. Mutations
exercise a generic error, disk change, surplus send and missing prior answer.
The Rust comparison observes one contender; it is not a proof about OS locks.

### Sigil publication and persistent hosts

Run `make lean-verify-model` and `make lean-verify-implementation-conform-to-model`.
The observations below are from disposable local sessions. No live-provider
access is needed. They do not increase the historical benchmark case count.

- [PublishCut](Coder/Sigil/PublishCut.lean) separates committing an exchange
  from publishing its result. `sigilPublishCut` reports child exit, committed
  calls, saved items and results at interruption, then total sends, resumed
  input length, original ID postings, usage events, results and final items.
  The [test process](../src/session/publication.rs) exits at the start of
  `Session::result` without unwinding. Reopen cannot publish the first answer.
  This is a bounded process interruption, not a power-loss guarantee.
- [Session](Coder/Sigil/Session.lean) checks explicit controller selection,
  authority and text behavior. `sigilAdmission` records rejection, session
  creation and HTTP traffic for fourteen invalid launches or editor opens.
  `sigilPrint` compares status, sends, completed calls and controller events
  with four [print scripts](../tests/cli/sigil.rs). `sigilGrants` reuses
  [BashGrants](Coder/BashGrants.lean): advertised Bash tool and terminal
  indicator for a native grant, graph suppression, native resume, explicit
  graph revocation and native resume. Suppression alone cannot change consent.
- [Hosts](Coder/Sigil/Hosts.lean) projects a sequence of editor events onto
  sessions by identity. Its native and graph reply steps use separate turn
  models. `sigilTerminal` reports sends, interrupts, resumed partials and
  interruption notes, usage events, results, graph exits, successful exits,
  restored draft count and discarded drafts in the next request. The [PTY
  test](../tests/cli/sigil_terminal.rs) checks the composer and journal as
  well as the wire. `sigilAcp` reports sends, A cancellations, B completions,
  A partials on replay, resume and export, A completions, A and B postings,
  graph exits and successful exits. [Real editor pipes](../tests/cli/acp.rs)
  distinguish an interrupted session from its concurrently running neighbor.

These projections assume successful local writes and synthetic replies. They
model existing usage records, not a new tariff. The publication probe checks
measured cache reads of eight then zero. Interrupted host streams have no
completed usage receipt; the tests infer neither a free call nor a price.
See the [acceptance gaps](../doc-for-agent/sigil-parity.md#host-acceptance-gaps).

### Sigil session spending

[SigilSpending](Coder/Sigil/Spending.lean) uses the shared [admission
policy](Coder/Spending.lean) on supplied amounts in cents, not a new price
estimate. A completed blank can require another request in the same prompt.
A fresh process can accept another prompt only if the same ledger allows it.
The model proves that a blocked ledger admits neither, that a capped retry
requires a known total below the limit, and that blocked pending text returns
to the composer in order.

- `sigilSpending` compares [twelve native and graph print histories](../tests/cli/sigil_spending.rs).
  Columns: initial and resumed decisions (0 successful, 1 cap, 2 unknown),
  sends before and after reopen, total calls, recorded prompts, known cost,
  complete usage, first cache measurement present and cumulative cached tokens.
  Each scenario runs with a direct answer and with an initial blank. The first
  priced call reports 40 input, eight cached, zero writes and two output;
  subsequent calls report measured zero reads. The tests check provider quotes,
  journal entries and normalized requests before emitting the graph rows.
- `sigilDeferred` compares PTY user entries, usage events, results, restored
  drafts and unwanted transcript copies after the first answer consumes the cap.
- [ACP and startup](../tests/cli/spending.rs) compare the graph with existing
  native `spending` editor rows (including an image on the next prompt) and
  check the five invalid settings from `spendingData` before any request.

No aggregate price is inferred from an incomplete ledger. The budget checks
use quotes as inputs. They do not prove a cache saving or price a live model.

### Sigil provider and edited history

[Provider](Coder/Sigil/Provider.lean) and the [print processes](../tests/cli/sigil_provider.rs)
cover 17 local Responses schedules. `sigilProvider` records status (done,
error, refusal), physical sends, request retries, stream retries, postings,
graph events, successful graph events and measured reads. The attempts and
ordered retry labels are observed separately on the wire and in JSON output.
A cutoff starts another outer turn. Invalid and refused completed envelopes
still have one receipt. Refused text is absent from assistant history, output,
metadata and the result file. No price is inferred from transport failures.

The first model put 429 and 503 in the same request batch. Rust's two
controllers both reported a **stream** retry on advised 429. The shared
[Retry](Coder/Retry.lean) policy excludes stream causes from the batch rule.
`throttle_budget` bounds these retries separately. An unadvised, generic 429
without a rate-limit marker stops. An advised 503 can consume a request retry
and then a stream retry to open another batch. `wait_limit` covers the shared
wait budget across batches. The model uses milliseconds for the prescribed
waits, not wall time or a prediction of random jitter. Mutation checks reject
swapped layers, double posting, ignored wait limits and a missing cutoff turn.

[History](Coder/Sigil/History.lean) uses the existing repair decision on a
saved exchange, a rejected follow-up and a third process. `sigilHistory`
records the middle status (success, error, turn limit), total physical sends,
outer model calls, usage postings, reasoning recoveries, restores, image
removals and copies of the prior answer, follow-up and repaired answer before
the third prompt. The [CLI comparison](../tests/cli/sigil_history.rs) checks
normalized request bodies, unique billing IDs, stable cache key and exact
resumed input. The local null assistant ID is not sent on Responses. The
first completed reply reports eight cached tokens, later ones measured zero;
all report 40 input, two output, no writes and unknown cost.

### Sigil tool process cuts

[ToolCut](Coder/Sigil/ToolCut.lean) projects the ordered journal and single
reserved slot through the shared [Journal](Coder/Journal.lean) model. The
[process test](../src/agent/tool_cut.rs) dispatches a single `printf alpha`
through native Full and the fixed Sigil fixture. Each cut is a fresh child
of the test executable, not a crash flag in the shipped CLI. Each follow-up
runs in another process. The observer checks the physical output file, the
reserved stamp, transcript, request, ledger and journal. A saved result is
not deduced from a `tool_start` or from a visible effect.

| Cut after | Start / end events | Physical output | Resumed slot | Original debit already posted | Pending tail |
| --- | --- | --- | --- | --- | --- |
| Reservation | 0 / 0 | No | Interrupted | No | Merge |
| Start event | 1 / 0 | No | Interrupted | No | Merge |
| Shell return | 1 / 0 | Yes | Interrupted | No | Merge |
| Saved result | 1 / 0 | Yes | Confirmed | No | Merge |
| End event | 1 / 1 | Yes | Confirmed | No | Merge |
| Usage posting | 1 / 1 | Yes | Confirmed | Yes | Merge without another debit |
| Transcript commit | 1 / 1 | Yes | Confirmed | Yes | Discard stale checkpoint |

`sigilToolCut` records cut index and exit, starts, ends and physical logs at
the cut, confirmed and interrupted slots on reopen, total original-ID postings,
final start, end and physical counts, postings before reopen, stale generation
and recovery events. The interrupted exchange has one original posting; the
follow-up has its own. This is not proof of arbitrary shell idempotence or
power-loss durability. The test neither grants real session tools nor claims
that an interrupted external effect can always be diagnosed after the fact.

### Manual compaction of an open Sigil session

[ManualSession](Coder/Sigil/ManualSession.lean) applies the shared spending
rule and the caller-only manual retry rule to a lost automatic submission.
The [plain console test](../tests/cli/sigil_manual.rs) uses three fresh
processes per path: `/compact` on empty input and a first exchange, another
prompt with an ambiguous automatic summary, then `/compact` with or without
a spending limit. An admitted replacement must be smaller; the model assumes
successful validation and writes, which the test observes through the archive
and transcript. A spending denial leaves both untouched. The original
unresolved billing identity survives in both cases.

`sigilManualSession` counts manual graph entries, unchanged outcomes,
physical summary requests, total postings (including one uncertain posting),
archives, compaction failures and user prompts. Native and graph requests,
normalized events and saved data must agree before checking the graph rows.
The historical D15 cases remain separate: they test the marked fixture,
not this ordinary session binding. The comparison uses a synthetic local
provider, not a real account or tariff.

### Joint steering and tool progress

[Joint](Coder/Sigil/Joint.lean) composes the positional steering model with
`SigilQueue.drain` and the progress scheduler. When the first turn ends in a
tool, only positions consumed by a continuation count as steered. For these
three socket patterns at least one ordinary note reaches the second drain.
The proof resets the interval there and derives the cumulative reminder count
for any further silent tool run, bounded by the existing reminder budget.
Elapsed time is held at zero in the model; the [benchmark](../benchmarks/sigil/joint.rs)
uses short exchanges, not a wall-clock proof.

`sigilJoint` columns are graph progress visits, physical creates, usage
postings, completed tools, steered notes, ordinary queued notes, persisted
reminders and the cumulative reminder count in each actual request. See the
[four schedules](../benchmarks/sigil/README.md#joint-steering-and-tool-reminders).
The [capture](../benchmarks/sigil/joint_capture.rs) checks positions and
history, not just totals. A continuation owns a separate posting; it is
not a new outer turn. Price remains unknown.

### Sigil authority and native handoff

[Authority](Coder/Sigil/Authority.lean) applies the grant menu, session
admission and host history models. It proves that a blocked choice preserves
grant state, rejected editor loads have no replay or binding, and changing
controllers does not turn checkpoint recovery into shell authority.

- [Terminal and ACP](../tests/cli/sigil_authority.rs): `sigilAuthority` counts
  terminal denials, advertised tools, saved grant, successful graph exits,
  rejected editor load, premature updates, server binding and clean reload
  updates. An otherwise identical reload without the server must succeed.
- [Print recovery](../src/agent/tool_cut.rs): `sigilHandoff` extends each
  [tool cut](#sigil-tool-process-cuts) row with the resumed tool count and
  graph marker count. Start with native `--allow-bash` under a temporary home
  and a local server returning only the fixed call. Resume without that flag,
  comparing native Full with `--session-program` in independent processes.
  Check original cache identity, measured eight then zero reads, unknown
  price, billing ID, physical logs and full requests before comparing rows.
  Resumed print publishes `replied` and leaves the session `idle`. The new
  controller does not relaunch the old call, even when a log exists without
  a durable result. This test does not grant shell or MCP access to Sigil.

### Sigil workspace print

[Workspace](Coder/Sigil/Workspace.lean) models grant attenuation, ordered
slots and the print controller. [WorkspaceGuard](Coder/Sigil/WorkspaceGuard.lean)
uses the journal, lease and interrupted batch models for adverse observations.
An optional shell declaration preserves the host choice; it cannot create a
grant or upgrade a fixture. The workspace offer and live permission must both
agree. A tool-free restart retains the session key and ordered history without
relaunching prior work. These are model theorems, not a filesystem sandbox.

The [workspace tests](../tests/cli/sigil_workspace.rs) compare fresh native
Full and reviewed graph print processes using synthetic localhost Responses
and disposable directories. An append followed by a read detects reordering
and replay. Compare normalized requests, saved history, ordered journals,
physical output files, graph markers, billing IDs and cache identity across a
tool-free restart. Each completed call reports 40 input, two output, eight
cached tokens on the first request and measured zero thereafter, zero cache
writes and unknown price. No tariff or live-provider cost is inferred.

| Receipt | Observed columns |
| --- | --- |
| `sigilWorkspace` | First print exit, requests, starts, ends, shell exits, file written, postings, tools after reopen, total postings, graph markers, cached tokens. Cases: ordered, mixed unknown, malformed then valid, incomplete write and turn cap. `stopped_max_turns` is print exit 1, not symbolic status code 2. |
| `sigilAgentAdmission` | Case index, rejected, session opened, request sent. See the [CLI guard tests](../tests/cli/sigil_guard.rs) for the ordered inputs. |
| `sigilMoved` | Advertised tools, starts, proof writes, usage postings and graph markers after directory replacement during inference. |
| `sigilAgentCancel` | SIGINT exit, competing print exit (1, unlike the task CLI's 2), starts, ends, postings, results and retained slots. The started command and never-launched suffix have different interruption text. |
| `sigilAgentClip` | Original character count, retained head, omitted middle and retained tail. The complete Unicode log remains local; this case is below the byte limit. |
| `sigilAgentDuplicate` | Exit, starts, ends, postings and results for a rejected duplicate batch. Both controllers must report `Duplicate tool call ID`. |
| `sigilAgentCut` | [Tool cut](#sigil-tool-process-cuts) row plus tools offered initially, tools offered on resume and graph markers. The initial agent process exits before publication; only the resumed graph emits a marker. |

These tests grant Bash only to new print tasks in isolated temporary homes.
They do not establish safe execution of arbitrary commands, atomic directory
checks, idempotence of external effects, MCP permission or ACP grant isolation.

### Sigil editor agents

[Editor](Coder/Sigil/Editor.lean) projects one chat from an interleaving of
editor events. It proves isolation from another key, owner-only actions,
settlement on cancellation, replay without execution, live counter reuse,
refresh and accounting for completed requests. Controller agreement is for
the modeled Full replies, not a general equivalence proof for the CLI.
[EditorGuard](Coder/Sigil/EditorGuard.lean) separates connection consent,
valid registration and live identity from the optional graph declaration.
It uses [Binding](Coder/Binding.lean) for removed names and [Hooks](Coder/Hooks.lean)
for a pre-command refusal. Project and session identity and the published
marker are host observations. The proof does not assume atomic path checks,
model arbitrary shell effects or establish broker authenticity against an
attacker with the user's permissions.

The tests use real ACP pipes, disposable projects and synthetic localhost
Responses. The [concurrent test](../tests/cli/sigil_editor.rs) compares
normalized requests with native Full and checks the session ID on each
update. A writes before cancellation; B answers while A is still running.
A's failed completion replays without another write. The [MCP test](../tests/cli/sigil_mcp.rs)
uses a private stdio counter and a new public label on reconnect. The tool
output precedes a developer status note, not vice versa. No private launch
configuration is expected in model requests or saved settings. That check
is for the fixture values, not arbitrary tool outputs. Each reply reports
40 input, two output, eight measured cached reads on the first request per
chat and measured zero thereafter, zero writes and unknown price. Replay is
not a new inference. No savings or live-provider charges are inferred.

| Receipt | Observed columns |
| --- | --- |
| `sigilEditor` | Requests A/B, starts and ends A then B, postings A/B, A cancellations, total successful prompts, tools on authorized reload, graph markers, cached reads across both chats. |
| `sigilEditorMcp` | Three counter values, busy lease rejection, requests, completed tools, successful results, postings and graph markers. |
| `sigilEditorReset` | Counter values before and after cancellation, cancelled prompt, socket rotated, requests, postings and graph markers. The same owner resumes without a load; the new worker starts at one. |
| `sigilEditorSelection` | [Guard case](../tests/cli/sigil_editor_guard.rs) index, rejection, request sent. Nine CLI failures then two rejected `session/new` calls. |
| `sigilEditorReopen` | Initial tools, denied registration, unreadable marker rejection, premature updates, replay updates, resumed tools, removed names, cumulative usage postings. Failed clients remain open during the successful tool-free load. |
| `sigilEditorChanged` | Project replacement (0) or a different live socket for the same name (1), current failure, next prompt rejection, starts, writes, postings and graph markers. Replacement occurs after the request, before the reply. |
| `sigilEditorHook` | Starts, ends, failed completions, writes, successful answers, postings and graph markers. Native and graph both report the hook refusal to the model, then answer. |

The selection, restricted recovery and identity-loss cases check reviewed
host policy directly. They do not assert that native Full enforces the new
Sigil selectors. None of these seven receipts increases the historical count.

### Sigil terminal agents

[TerminalAgent](Coder/Sigil/TerminalAgent.lean) reuses the native consent,
manual shell, draft, Full and accounting models. It proves that arbitrary
sequences of temporary menu choices do not modify the native grant store,
that a private command does not add context, and that cancellation cannot
settle the running tool twice. Native agreement is for the modeled schedules,
not persisted consent. [TerminalGuard](Coder/Sigil/TerminalGuard.lean) proves
that a changed selection cannot inherit launch permission, a stale identity
blocks manual and model writes, and summary sections receive no tools.
The host supplies identity observations. No proof establishes atomic file
operations or confidentiality of side effects from arbitrary shell programs.

The [transition](../tests/cli/sigil_tty.rs), [cancellation](../tests/cli/sigil_tty_cancel.rs)
and [guard](../tests/cli/sigil_tty_guard.rs) tests run the real binary under
pseudo-terminals in disposable directories with synthetic localhost Responses.
Each measured reply reports 40 input and two output tokens. The differential
histories start with eight measured cached reads and then measured zero, no
cache writes and an unknown tariff. This is not an estimate of real cost.

| Receipt | Observed columns |
| --- | --- |
| `sigilTty` | Tools on four requests (initial, follow-up, off, on), shared and private context present, starts, ends, successful write, usage postings, cached reads, main and manual graph markers, persistent permission. Native Full remembers the grant; Sigil does not. |
| `sigilTtyCancel` | Initial tools, restored drafts, starts, ends, physical marker writes, interrupted results, resumed tools, draft submissions, cumulative postings, cached reads, graph markers. The original pending billing ID settles once. |
| `sigilTtyAdmission` | Index, rejected, session opened, HTTP sent for one piped and 17 PTY attempts. |
| `sigilTtySwitch` | New, fork or resume index; native and initial graph offers, switched offer, foreground writes, saved native grant unchanged, native offer on restart. |
| `sigilTtyMoved` | Replacement of project (0) or connection ID (1), initial offer, starts, model writes, manual writes, postings, graph markers. Both lose authority after the request but before reservation. |
| `sigilTtyCompact` | Bash offers on two main, two summary and one resumed main request, user items, postings, compactions, total graph markers and completed manual entries. The Rust comparison also checks the post-compaction estimate against native Full. |

These are current-host checks, not extra cases against historical master.
The cancellation case clears the restored draft before quitting; it does
not claim that an unsent draft survives process loss. A private `!!` command
is omitted from the model input and session journal in the tested scenario,
not sandboxed. No actual project, provider account or paid trial is involved.

### Sigil standalone tasks

[Standalone](Coder/Sigil/Standalone.lean) models a trusted directory under an
exclusive lease. It distinguishes saved input from a live launch, physical
requests from completed replies and the last headless result from the JSON
status of a new message. It proves busy exclusion, result preservation,
input reconstruction, restart after lease release and agreement on the two
modeled histories except for graph markers. [StandaloneGuard](Coder/Sigil/StandaloneGuard.lean)
models CLI versus leased startup failures, absence of tool authority and the
spending check before a follow-up. Billing inputs are quotes or unknowns,
not a tariff derived from token counts.

`make check` runs the CLI in temporary directories with localhost Responses.
The [lifecycle](../tests/cli/sigil_task.rs) comparison reconstructs each traced
request, checks JSON and journal events, harness starts and finishes, and
compares normalized provider input against native Full. The [lease test](../tests/cli/sigil_task_lease.rs)
starts with `--message` and no `task.md`. It holds the provider request, checks
a competing runner, kills the owner, then restarts without a message. Two
requests reached the fixture; only the second produced a response. This is
not an exactly-once delivery or real provider billing guarantee.

| Receipt | Observed columns |
| --- | --- |
| `sigilTask` | Phase (headless, selected message, native message), cumulative requests, copies of each of three prompts in current input, offered tools, cumulative graph markers, postings and cached reads, JSON `replied`, metadata `idle`, first headless result still present. |
| `sigilTaskLease` | Busy exit, snapshot unchanged, attempts, owner and loser copies on restart, tools, postings, cached reads, graph markers, published `done` file. |
| `sigilTaskAdmission` | [Selection](../tests/cli/sigil_task_guard.rs) index, exit code, task diagnostic, transcript saved, request sent. Cases: changed bytes, two Bash placements, two competing selectors, CLI policy and limit, task provider, task policy and zero limit. |
| `sigilTaskStops` | Unsolicited Bash rather than an empty reply, graph markers, exit code, turn-cap status, tool starts, physical marker writes, usage postings. Native then selected for each reply. |
| `sigilTaskSpending` | Same columns and predictions as [session spending](#sigil-session-spending), independently captured by [twelve task schedules](../tests/cli/sigil_spending.rs). Even a blocked message produces a task result event; it adds no input and does not replace `log/result.md`. |

The one-turn denial test includes a fixture marker and task-supplied Bash
settings. Native records a skipped slot and reports `stopped_max_turns`
(exit 0); the reviewed tool-free profile reports `InvalidReply` and `error`
(exit 1) without reserving the call. Both post one usage record, execute
nothing and publish the corresponding status. This is a deliberate boundary,
not a match on all observables. The empty reply reaches the cap on both.

Measured replies use 40 input, two output and zero cache writes. Lifecycle
and lease cases report eight cached reads on the first completion, measured
zero thereafter. Stop cases report measured zero. Prices are unknown outside
the quoted spending fixtures. A missing usage report is not a measured zero.
These current-host checks do not extend the historical benchmark, simulate
all storage failures or exercise live credentials, hooks or provider billing.

### Sigil protocol and recovery

[Protocol](Coder/Sigil/Protocol.lean) checks that explicit direct route
selection cannot silently switch protocols and that a capped session has no
live socket. It reuses the steering acknowledgment chain, cumulative spending
policy and follow-up dispatch. [Wire](Coder/Sigil/Wire.lean) models completed
provider replies, role order, known cache counters, durable reservation slots,
quoted spending and restart. It proves that neither slot can relaunch after
cancellation, that a blocked restart leaves modeled state unchanged, and that
the raised cap admits the new prompt without granting tools. The stream
parser and OS are tested boundaries, not verified by the functional model.

| Receipt | Observed columns and scope |
| --- | --- |
| `sigilProtocol` | [Case](../tests/cli/sigil_task_guard.rs), exit code, task diagnostic, saved transcript, send. Missing graph, invalid protocol, Bash, three protocol mismatches, Google mode, gateway and non-Full policy. |
| `sigilWire` | [Protocol](../tests/cli/sigil_wire.rs) (0 Chat, 1 Anthropic), schedule (restart, blank, refusal, invalid), physical sends, postings, input, reads, writes, output, graph exits, status (done, replied, stopped refusal, error), tool count. The native comparison checks actual request bodies, journal, result and trace reconstruction. |
| `sigilWireStreams` | Same columns for restart and blank with streamed text. Chat ends with a usage-only chunk. Messages splits usage across start and delta. This does not cover arbitrary stream interruptions. |
| `sigilWireSummaries` | The 36 [compaction](../tests/cli/compaction.rs) rows use the same independent predictions as `compaction`, with separate native and graph tool-free runs. Protocol, scenario, summary attempts, main sends, summary postings, archives, status, turns, calls, context, known price and subtotal in cents. Includes refusal, retry, rejected and ambiguous submission, split summary and resuming the main request. |
| `sigilSteerBudget` | [Cap](../tests/cli/steering.rs) in cents (0 means uncapped), creates or POSTs, postings, live notes, ordinary deliveries, restored drafts, marker writes, capped result. The first socket consumes only the accepted note; the rejected one follows the tool output. A two-cent quote blocks delivery at two cents but permits it at three. |
| `sigilTtyCap` | [Restored draft](../tests/cli/sigil_tty_cancel.rs), starts, ends, writes for each tool, sends on denied then admitted restart, resumed tools, draft leakage, recovered output slots, postings, cached reads and graph markers. The active command is interrupted after its marker. The second pending slot retains its interruption notice. Neither command is replayed. |

The Chat fixture's 40 prompt tokens already include eight cached reads.
Messages reports 28 uncached, eight read and four created (one five-minute,
three one-hour). Creation details partition writes; they are not extra input.
Each has two output tokens. Subsequent receipts report measured zero reads
and writes. The tariff is unknown. The separate cap tests use supplied
quotes, not derived prices. All comparisons are local, synthetic, current-host
evidence and do not count as additional historical cases.

### Scope replay

[Scope.lean](Coder/Scope.lean) specifies cursor visibility, causality,
selection, ordered dependencies, acceptance, retry separation and display
pause independently of [the Rust schema](../crates/coder-observe/src/lib.rs).
A successful parent starts strictly earlier and finishes by the child start.
A retry instead references an earlier unsuccessful attempt at the same site
and lane. Pause does not stop the modeled live clock. There is no live host
attached to the viewer yet.

`check.sh` tests the observation and GUI packages separately from the exact
CLI test inventory, checks that normal and build edges of `coder` exclude
the desktop stack, then runs the [Rust replay example](../crates/coder-observe/examples/scope_replay.rs).
It round-trips each synthetic fixture through bounded JSON before observing
it. `scopeReplay` has 19 rows of nine integers:

- Pass (0) and fail (1): scenario, cursor in ms, visible count, linked analyst
  count, completion order, join input order, returned writers, verified and
  failed counts. Orders encode these single-digit IDs as decimal digits only
  for this comparison. At 3,600 ms the writer has returned but acceptance
  is unknown. The two cases diverge at 4,200 ms.
- Interrupted (2): scenario, cursor, visible count, analyst count, retry
  target or zero, denied, waiting, canceled and verified counts. The denied
  attempt is not a successful parent. The retry is invisible before 1,000 ms.

The mutation gate changes sibling count, finish order, join order, premature
acceptance, failed validation, future retry and canceled acceptance. The
headless rendering tests independently exercise both pane arrangements and
all five examples, wheel/pinch isolation, keyboard focus and fit, layout,
selection and pause. They use CPU tessellation without creating an OS window.
These are bounded fixture checks, not a proof about pixels, socket security,
execution speed, a pricing model or general graph equivalence.

### Scope synchronization

[ScopeStream.lean](Coder/ScopeStream.lean) describes a reader for a single
site and lane, with at most one active visit at a time. It checks atomic
commit on contiguous ticks, foreign-run rejection, the resnapshot floor,
disconnect, duplicate suppression, gaps and a valid initial cursor of zero.
The product theorem preserves an arbitrary execution component across any
list of modeled display updates. This is separation by construction, **not**
a security or timing guarantee about a real socket or Coder. Framing,
notification of an exact duplicate and external authorization are abstract
inputs to the model. No provider request, pricing or tool authority is involved.

[scope_stream.rs](../crates/coder-observe/examples/scope_stream.rs) independently
constructs length-prefixed JSON and feeds the [Rust reader](../crates/coder-observe/src/stream.rs).
`scopeStream` records 20 rows: run alias, status (0 disconnected, 1 snapshot
required, 2 current), visible history loss, committed cursor, largest issued
activation ID, active count and waiting count. Cases include a repeated batch,
a valid prefix followed by a missing sequence number, cursor expiry, stale
and truncated snapshots, recovery, a foreign response, restart, interleaved
readers and reconnect from zero. Six adverse changes target those boundaries.
[Separate tests](../crates/coder-observe/tests/stream.rs) challenge every
truncation point of a snapshot, size limits, duplicate and forbidden fields,
changed graph aliases, ID reuse, invalid transitions and sequence overflow.
The [v1 specification](../doc-for-agent/scope-protocol.md) also defines
future producer and negotiation obligations outside these tests.

### Scope publication and dispatch

[ScopeProducer.lean](Coder/ScopeProducer.lean) specifies suffix retention
by repeated append and eviction. For a reachable producer, the retained
sequences are exactly the final `min(capacity, through)` entries. The oldest
readable *exclusive* cursor is `through - retained`. Reads do not consume
messages; a gap is required outside that interval. The fanout and execution
lemmas are statements about the model, not OS isolation or timing guarantees.
The [Rust receipt](../crates/coder-observe/examples/scope_producer.rs) decodes
the actual encoder's length-prefixed responses for three capacities, four
publication boundaries, five cursors and limit two. Each of 60 `scopeProducer`
rows records capacity, through, after, history-loss bit, gap bit, next, count,
first and last sequence. Gap tails and absent sequence fields use zero.
Six mutations challenge expiry, idle reads, future cursors and retention.

[ScopeDispatch.lean](Coder/ScopeDispatch.lean) independently specifies the
reviewed cutoff → answer and cutoff → send error schedules in declaration
order. It brackets each dispatch, including the nested automatic summary
probe. It proves the enclosing boundaries and balanced event count for the
modeled successful paths; it does not prove every Sigil program terminates.
The [harness](../crates/coder-scope/examples/scope_live.rs) drives real
`text::execute_observed` calls with synthetic host effects and no tools.
It checks serialized reports against `text::execute` with the observer
absent, attached, dropped or stalled. It takes the 138 `scopeDispatch` rows
from the reader's validated batches, not the report or a precomputed trace:
fixture, sequence, visit, declaration alias, phase (1 running, 2 returned,
3 failed) and lane. Four mutations target nested ordering, run identity and
false success. Focused tests exercise queue exhaustion, invalid names,
forbidden acceptance, unwinding callbacks, display-only pause, resnapshot,
and CPU painting of two independent views. No authorization, provider,
transport, cache pricing or desktop presentation result is inferred.


`scopeEdges` compares the local graph's actual incoming links against a
separate prediction over the two `ScopeDispatch` schedules. The 69 rows
contain run, target visit, source visit (zero for a root) and kind (0 root,
1 control, 2 call). The model preserves the caller across a measurement,
never adds edges on completion, and checks forward IDs on both paths.
The viewer instead receives an interpreter frame ID, validates the source
and destination against the checked graph and resolves the link only after
the reader commits a start. No link is inferred from adjacent event numbers.
Four mutations change the call type, resume source, repeated caller or failed
send edge. Tests cover missing frame metadata, invalid routes, active calls
across polls and clearing stale predecessors after a resnapshot. This is a
local synchronous fixture, not a causal-link extension to the v1 protocol.

### Scope terminal attachment

[ScopeAttach](Coder/ScopeAttach.lean) models explicit terminal eligibility,
peer checks and a synchronous two-level stack over decoded events. Proofs
cover exact closes, rejection without mutation, stack depth, monotone IDs
and final closure. `scopeAttach` compares ten guard combinations and fifteen
record admissions from [Rust](../crates/scope-window/src/pair.rs), including
crossed returns, wrong frames, skipped IDs and premature end. Mutations change
PID, challenge, nesting and finality decisions. The model assumes credential
and challenge evidence; it does not prove OS security, byte decoding or
finite counter limits. Additional Rust tests cover malformed bytes and overflow.

`scopeGrant` compares the twelve combinations of the Bash launch flag,
current terminal binding and already-validated grant through `Tap::permits`.
Only the initial bound terminal can observe workspace dispatch. Toggling
Bash off retains that observation, whereas a changed session ends it. Four
mutations challenge grant transfer, missing consent and toggling. This does
not prove isolation: commands run as the user without a sandbox.

[ScopeTelemetry](Coder/ScopeTelemetry.lean) independently checks event depth,
monotonic timestamps and calls, idle-only totals and cache evidence validity.
The Rust codec and validator supply 21 decisions, including measured zero,
unknown values, regressed timestamps and impossible cache totals. The model
consumes no dollar amounts and does not compute prices. Scope displays the
existing meter's known price or unknown; it introduces no new pricing rule.
[ScopeHub](Coder/ScopeHub.lean) models active-slot reservation, recovery and
capacity. Seven observations come from actual desktop slot decisions. Seven
mutations across these comparisons change ordering, evidence and ownership.
These models assume valid peer evidence. Rust tests also exercise socket
home and revision mismatches, retention of complete root groups, replay
validation, and pause boundaries. They do not prove platform isolation.

[Session tests](../src/coderscope/terminal/tests.rs) use a separate headless
reader process and localhost Responses provider. They compare two actual
Sigil turns off, connected and dropped mid-send, checking the session cache
key before normalizing it, the request bodies, answers, measured reads and
unknown price. They exercise pairing and the turn path, not installed binary
lookup. PTY tests check refusals; manual macOS evidence uses a disposable
installation prefix. No provider traffic outside localhost or cost claim.

### Scope desktop controls

[ScopeActivity](Coder/ScopeActivity.lean) models manual-only focus and
balanced replay. `scopeActivity` clicks the real off-screen jump widget in
both camera modes and checks the active ID, button, focus and magnification.
`scopeResume` disconnects a socket twice and compares the actual cursor,
iteration count, current ID, reconnect state and history flag after overlapping
replays. `scopeLate` attaches during a nested dispatch and replaces the relay,
checking the open stack, absolute IDs and frames. Mutations probe automatic
movement, changed zoom, duplicate iteration, stale spinner and lost parent.
A separate headless test clicks **Reconnect**, authenticates a replacement
socket, and completes a retained visit without duplication.
These checks assume authentication and a retained ordered suffix. They do not
prove OS liveness, pixel placement or recovery beyond the retention bound.

[ScopeInspector](Coder/ScopeInspector.lean) models visit provenance by forward
replacement of frame-local handles. The viewer instead walks retained causal
links. `scopeInspector` clicks two `Coder.ask` cards separated by reasoning
repair and reads the context producer and attempt consumers from rendered
text. Clicking the definition must show the corresponding source line.
Mutations swap a producer, add a consumer to the wrong attempt and shift the
line. Separate tests check pause, eviction, calls, missing links and the
bundled declarations. This does not attest to private artifact values or to
execution outside the observed trace.

[ScopeWorkspace](Coder/ScopeWorkspace.lean) models appearance resolution
and session selection independently of rendering. [Headless clicks](../crates/coder-scope/src/browser/interaction.rs)
exercise the actual desktop widgets. `scopeSessions` checks the visible surface
(empty, saved or terminal), number of terminal rows and absence of demo labels
before and after an authenticated local feed connects. Mutations add an
unrequested replay, insert a row and lose the terminal during inspection.
`scopeFooter` checks nine rendered
states at minimum window size: sidebar visibility after click and shortcut,
connection label, and availability of Reconnect. The proofs separate panel
visibility from connectivity and prohibit live status over saved metadata.
`scopeLayout` compares the selected theme, rendered pane arrangement and theme
focus across layout and theme clicks. An arrow-key test checks that intentional
keyboard navigation still works. `scopeAppearance` records nine triples:
preference (1 light, 2 dark, 3 system), OS tone (0 unknown, 1 light, 2 dark),
and observed panel tone. `scopeSelection` records step, one-based terminal slot
and saved ID suffix (0 no detail) across row clicks, reordering and removal.
Five mutations challenge explicit and automatic appearance, saved ID changes,
return to a live graph and stale details. These checks do not establish
pixel-perfect rendering, OS delivery of theme changes or access to a live feed.

The separate [background selection replay](system.md#desktop-selection-and-missing-history) checks two live feeds, saved metadata, overlapping reconnects and expired history using headless widgets. It does not require a native window.

[ScopeCatalog](Coder/ScopeCatalog.lean) specifies a metadata-only projection,
ordering by descending update time and ID, top-100 retention and the three
window activation results. The model sorts a full eligible list recursively;
Rust uses incremental bounded insertion and descriptor-relative reads.
`scopeCatalog` combines observed lock outcomes, four accepted rows from nine
synthetic candidates and the count from 101 records. Mutations challenge
repeated launch, a redirected lock, ranking and the cap. The file-safety and
lock outcomes are model inputs, not a proof of OS security. The catalog is
not a list of authorized live connections.

[ScopeNavigation](Coder/ScopeNavigation.lean) checks relative limits, a
position-only reset and combined reset. `scopeNavigation` compares eight
camera states: HUD percent, actual scale times 100, and signed horizontal and
vertical offsets rounded to points (zigzag encoded to keep the receipt
unsigned). Tests drive a separate egui click sequence through expand, zoom,
`0` and Escape. Mutations change the zoom step, reset semantics, 10% floor and 1000% ceiling.
The model covers these discrete observations, not all floating-point inputs,
native window focus or pixel-perfect rendering.
