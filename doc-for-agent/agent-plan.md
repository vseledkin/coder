# Coder work planner: design and delivery plan

[Agent guides](README.md) · [Sigil 0 specification](sigil-language-specification.md) · [Numbered implementation checklist](implementation-plan.md) · [Rust machine](../src/agent/planner.rs) · [Lean model](../verification/Coder/WorkPlanner.lean) · [Benchmark driver](../benchmarks/work_planner.rs) · [Live evidence](../benchmarks/experiments/README.md)

**Decision:** build a Rust supervisor that uses the least expensive acceptable
way to reach a verified checkpoint within a deadline. Start with one writer.
Add paid advice or parallel work only when it can justify the extra calls.
Require the [safety kernel](#5-safety-kernel-before-autonomous-dispatch) before
autonomous dispatch. Keep the normal coding loop unchanged until matched trials
support a change.

**Current boundary:** `coder plan-work` is an offline Rust simulator. It reads
numeric plans and outcomes, not natural-language tasks. It does not call a
provider, execute a tool, enforce permissions, run a grader or dispatch agents.
The guarded selection and transition logic is executable today. The evidence
tracker, learned forecasts, live scheduler and policy rollout below are proposals.

### Sigil: the graph is the program

**Decision:** Sigil (`.sgl`) is a high-level symbolic language. Coder will
interpret the graph in Rust. Nodes are instances of registered Rust primitives
or other Sigil agents. Named outcomes and guarded edges specify transitions;
typed ports carry data. Express behavior in Sigil whenever composition is
enough. Add a native primitive only for a missing mechanism or host capability.
[Sigil and Coder Scope](sigil.md) defines the proposed contracts, examples,
Rust packages, observation protocol, desktop design and delivery gates.
The [offline interpreter](../benchmarks/sigil/README.md) runs the first scripted examples. The Coding text path runs offline; live Coding and the viewer remain open.

1. **Express the existing agent.** Validate and interpret a supplied `.sgl`
   graph directly, without generating Rust. Compare the [Coder graph](../benchmarks/sigil/coder.sgl)
   with the current loop using identical scripted observations. Use the
   [parity audit](sigil-parity.md) before optimizing context, routing or teams. Preserve
   the existing default until parity is demonstrated. The graph controls
   behavior; task text is input data.
2. **Generalize beyond coding.** Support nested agents, bounded parallel
   groups, typed messages, joins and explicit economic choices. The
   [research graph](../benchmarks/sigil/brief.sgl) needs no shell or Git.
   The host grants authority; a graph can only request or narrow it.
3. **Observe both graphs.** Build a separate `coder-scope` Rust crate using
   pure egui. Detect a trusted installation on interactive desktops and use
   a private local socket. One infinite canvas shows the program, the other
   shows actual visits and causal links. Selection works in both directions.
   Running without the viewer must remain fully supported.

Guards must not spend money. A paid decision is a visible node, not an edge
condition. The economic planner ranks alternatives only when requested. The
safety kernel can refuse any protected effect. Scope displays a sanitized
projection and cannot approve actions or modify the running graph.

**Lean is required for both sides of the design.** Specify Sigil's graph rules
and Coder's host behavior separately. Prove consistency on their shared
observations, then check actual Rust traces against Lean. The first
[consistency proof](sigil.md#lean-contract-for-sigil-and-coder) covers a
single-prompt reply loop. Every new primitive, interpreter rule and host
binding needs its own explicit verification boundary. Lean stays off the
production execution path.

## 1. What “optimal” can mean

We know tariffs and cache semantics. We do **not** know in advance how long a
model will think, whether it will solve this task, what it will generate or
which prefixes the provider will reuse. Two providers with the same rate card
could have opposite reliability on the same task. No rule observing only their
prices can choose the better one in both cases. Even with known outcomes, the
cheapest and fastest alternatives can be different.

1. Exclude unauthorized actions, invalid measurements, plans below a required
   quality floor and plans whose quoted cost or time exceeds remaining limits.
2. Compare plans for **the same checkpoint**, on total price, elapsed time and
   risk. Never let an agent substitute a weaker definition of success.
3. Present the Pareto frontier to the operator. In automation, choose a point
   by a declared preference, not a hidden ranking of model names.
4. Accept the resulting artifact only with an independent, current verdict.
   Forecasts are for routing; a prediction of success is not success.

For example, spending $0.01 with a 10% success probability is not necessarily
cheaper than spending $0.04 with a 90% success probability. Even the familiar
cost/probability calculation assumes repeatable attempts. Correlated retries
and finite horizons need an explicit model. Measure actual total cost per
success including failures; do not optimize the price of the next token alone.

### Architecture and trust boundaries

```mermaid
flowchart TD
  T[Task + immutable acceptance contract] --> E[Rust evidence ledger]
  E --> M[Metrics and deterministic proposals]
  E -. optional paid question .-> A[Adviser or specialist]
  A --> P[Typed proposals only]
  M --> P
  P --> D[Policy preview + economic selection]
  D -->|no safe option| H[Pause or request clarification]
  D -->|requested effect| R[Rust reference monitor + reservation]
  R -->|deny or unknown| H
  R -->|allow bound action| W[Isolated execution]
  W --> J[Single writer joins and validates work]
  J --> S[Settle actual usage and elapsed time]
  S --> V[Independent checks on current artifact]
  V -->|pass| F[Complete checkpoint]
  V -->|failed and retry permitted| E
  V -->|incomplete or exhausted| H
```

| Component | Responsibility | Not allowed |
| --- | --- | --- |
| Rust coordinator | Propose jobs, schedule work and reconcile receipts | Grant itself permissions or certify its own work |
| Rust safety kernel | Enforce policy, provenance, approvals and shared limits on every protected effect | Treat the planner's preview as permission |
| Local metrics | Diffs, file hashes, compiler and test outcomes, cache counters, clocks | Infer tool success from arbitrary output text |
| Model workers | Hypotheses, patches, explanations, suggested tests | Shared mutable checkout, grant escalation or direct ledger writes |
| Independent verifier | Check protected inputs, scope, public and held-out tests, optional proofs | Accept stale artifacts or a narrative as a verdict |
| Lean in development | Model behavior, prove invariants, check Rust observations | Be required to install, start or operate Coder |
| Lean as a project tool | When a project has Lean, Coder may invoke its approved proof commands | Imply a proof covers code not connected to its statement |

The production binary is Rust. No Lean runtime, generated Lean library, Lake
process or proof service is on the decision path. An installation without Lean
must be able to use Coder. Verification of this repository still requires Lean.

### Optional proof work on the user's repository

This is a proposed capability of a coding worker, **not** a requirement on the
user's software. A Rust, JavaScript or other project may have a Lean model, or
none. Choose the least expensive applicable evidence that satisfies the task:

1. Read the project's instructions, build graph and tool pins. Detect an
   existing verification contract; do not install Lean, edit trust settings or
   introduce a new project dependency without authorization.
2. If a proof is required, identify the property, assumptions, trusted kernel,
   executable boundary and a negative example **before** changing code.
   Ask for clarification if the specification is ambiguous. Begin with the
   smallest focused check that reproduces the issue.
3. Allow a model to propose a lemma, proof term or Rust edit, not to attest its
   own correctness. Replay the project's approved proof target and independent
   implementation tests on the same revision. Audit unexpected axioms and
   reject placeholders. Record the pins, input digest, tool versions, outcome
   and resource cost. A proof about a model is not yet a proof of the code.
4. If the required checker is missing or the proof no longer applies, report a
   blocked verification. Never downgrade a required proof to a passing test.
   If proofs were never required and no toolchain exists, ordinary development
   and independent tests remain available without Lean.
5. Invalidate certificates on relevant specification, source, dependency, tool
   or flag changes. Compare the cost of rechecking the affected slice against
   the cost of a full check, but never omit a required final gate. Archive
   counterexamples and turn them into regression fixtures.

## 2. Executable specification: version 0

### States and events

The machine handles a single checkpoint. A nonnegative ticket count bounds the
number of attempts. Ticket IDs count **down**; a two-ticket run starts by
issuing ticket 1. A rejected attempt can next issue ticket 0, never ticket 1 again.

| Current state | Input and guard | Next state |
| --- | --- | --- |
| Ready | `propose`, ticket available, at least one eligible bid | Running with selected index, forecast and decremented ticket |
| Running | `settle`, current ticket, expected call count, complete valid prices, actual cost/time fit | Checking with actual deductions |
| Checking | `verdict`, same ticket, accepted | Passed |
| Checking | `verdict`, same ticket, rejected | Ready with residual money, time and tickets |
| Any nonterminal | Wrong event, stale ID, missing settlement, overrun or exhausted proposal | Stopped |
| Passed or stopped | Any event | Same terminal state |

An absent event leaves a finite input trace incomplete; a wall-clock watchdog
must supply cancellation outside this pure machine. “Missing settlement” means
an invalid or out-of-order event, not a promise to detect silence. An overrun
stops further action; it cannot reverse a bill. Preserve the entire receipt even
on failure. The simulator does not persist an external ledger.

### Plans and resource arithmetic

A plan describes one wave, not an entire repair trajectory. The supplied
`quality_bp` estimates the chance of reaching the **same** specified checkpoint,
in basis points (0–10,000). It is not automatically a statistical guarantee.
`overhead_ms` includes queueing, orchestration, tools and independent verification
not counted inside the calls. Charge each of those exactly once.

| Route | Calls paid | Concurrent model slots | Forecast time before overhead |
| --- | --- | ---: | --- |
| `local_check` | None | 0 | 0; put local work in overhead |
| `solo` | One worker | 1 | Worker time |
| `advised` | Adviser, then worker | 1 | Adviser + worker |
| `parallel` | Every worker and optional paid merge | Worker count, at least 2 | Slowest worker + merge |

A merge uses a released slot. Using the slowest worker assumes simultaneous starts; it does not
measure contention. Include startup skew, rate limits and stragglers in estimates;
settle using actual end-to-end elapsed time. Local checks are free **only in
provider charges**. Add a separate compute ledger before claiming total cost
of ownership. Price analysis, planning, review, summaries, recall and retries
as separate calls, including losers in a race. Do not grant free advice.

For each provider-visible request choose its tariff tier on the entire input,
then charge `(I-R-W)·pi + R·pr + (W-E)·ps + E·pe + O·po`. `I` includes reads
`R` and total writes `W`; extended writes `E` are a subset of `W`. All five
rates must use the same integer unit per token. Rate cards are supplied per
request, so a worker need not use the same model or tier as its peers. The
current adapter takes the selected rates, not a model name. It cannot verify
that the caller selected the right tier. The benchmark includes a synthetic
10-token boundary with a higher tariff starting at 11.

Missing reads or tariffs exclude that bid. Measured zero reads means cold.
Missing forecast information is not a bargain. For cold starts collect bounded
calibration data under separate approval or stay on the approved baseline;
do not silently substitute invented confidence values. In a future robust
planner evaluate cold, partial and warm scenarios separately. Do not assume
cross-worker cache sharing. MBX compiler reuse is a separate resource.

Among eligible bids, minimize

```text
loss = (1 + weights[0]) × quoted cost
     + (1 + weights[1]) × quoted milliseconds
     + (1 + weights[2]) × (10,000 − quality_bp)
```

Every dimension has strictly positive weight. Lower is better; ties choose the
first proposal. This is a preference score, not a dollar amount or variational
free energy. Changing monetary units requires rescaling the preferences. A
weighted sum need not reach every nondominated alternative. For users who know
a deadline but not a trade-off, offer “minimum cost under deadline and quality
floor” as a separate future lexicographic policy, not an unexplained default.

### Try the Rust machine without a provider

From the repository root, with a normal Rust build or already-built Coder:

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example work_planner
./target/release/coder plan-work < benchmarks/planner/example.json
./target/release/examples/work_planner ./target/release/coder
```

The [example](../benchmarks/planner/example.json) supplies an array of
scenarios. Each has `limits`, `tickets` and an ordered `events` array. An event
is `propose`, `settle` or `verdict`. The output is one array of states per
scenario, one state after each event. A local check misses the quality floor.
The model forecasts 52 units and 15 ms solo versus 80 units and 11 ms for two
workers. The time preference selects the team. Both workers actually run cold:
104 units and 14 ms leave **96 units and 6 ms**. Only ticket 1's positive
verdict ends the replay successfully. Substitute a failed verdict to see a retry
with one ticket remaining. These are synthetic units, not prices or speedups.

Input syntax: [Rust definitions](../src/agent/planner.rs). `advised` takes an
ordered pair of calls. `parallel` takes a `workers` array and a `merge` call or
`null`. `rates` order is plain input, reads, short writes, extended writes,
output. Counts, per-token rates, per-call durations and weights are unsigned
32-bit integers. Money and elapsed limits are unsigned 64-bit. Cost overflow
makes the bid unavailable or stops settlement. Rust uses exact checked integer
charges and a 128-bit score. Invalid input syntax is a command error; a rejected
proposal is a normal simulated outcome. Do not feed untrusted verdicts into a
real executor. This command never executes the proposed work.

## 3. What is proved and what is not

See [WorkPlanner.lean](../verification/Coder/WorkPlanner.lean), the shared
[provider cache model](../verification/Coder/ProviderCache.lean) and
[axiom and cache audit](../verification/Audit.lean).

| Claim | Scope of evidence |
| --- | --- |
| `admitted`, `team_slots` | Authorization input true, known price, affordable forecast, deadline, quality floor and bounded team width |
| `parallel_billed`, `merge_paid`, `missing_worker` | Costs add rather than take the maximum. An unmeasured worker is not free. |
| `minimum`, `optimal`, `unavailable` | Over any supplied finite candidate list, selection has minimum loss among admissible bids. No winner iff none qualifies. |
| `pareto` | No eligible alternative improves a forecast axis without worsening another. This is not an empirical frontier. |
| `settlement` | Reaching checking conserves actual charged units and elapsed time and matches the current ticket. |
| `pass_requires_check`, `stopped` | Entering passed requires a matching positive verdict in checking. Stopped is absorbing. |
| `progress`, `finite` | Every delivered event consumes rank until terminal. At most `3 × tickets + 1` events from ready; no guarantee that a provider returns. |
| Rust/Lean receipt | 48 final observations through the real CLI, not a proof of Rust for all inputs. A deliberately free merge must fail verification. |

The proof uses unbounded natural numbers, valid input adapters, a trusted
external verdict and supplied forecasts. It does **not** prove forecast
accuracy, global strategy optimality, software correctness from passing tests,
provider billing honesty, absence of OS races, or live speedups. The current
receipt checks ticket and call count, not worker identity, artifact digest or
exactly-once billing in a distributed system. Those are release blockers for
live scheduling. A finite set of CLI observations is not a compiler proof.

## 4. Evidence, memory and active inference

Treat active inference as a source of hypotheses for information gathering,
not as a name for every routing heuristic. Begin with an explicit decision
problem; compare the following policies instead of assuming one will win.

1. **Deterministic signals first.** Read the task contract, changes, diagnostics,
   test outcomes, time, usage and cache telemetry locally. Prefer exact checks
   over paying a model to rediscover a compiler result.
2. **Evidence ledger.** Store each claim with observation ID, artifact revision,
   scope, source, timestamp, dependencies, confidence provenance and status:
   required, observed, disputed, superseded or invalidated. Distinguish a test
   passing from the hypothesis it supports. Pin active user constraints.
3. **Belief updates.** Invalidate dependent evidence after a write. A requirement
   change supersedes only the relevant rule. In task 003 the switch to modern
   alias precedence must retain profile inheritance and the historical bridge
   submission. Never delete the original evidence.
4. **Information-seeking actions.** For two plausible causes of a failure,
   predict outcomes of a targeted test, reading a file, asking the user or
   editing immediately. Estimate expected improvement in the *next decision*
   after each observation. Compare it with provider charges, cache loss, delay
   and mistake risk. An uncertain but irrelevant fact has little decision value.
5. **Optional model.** Request structured hypotheses, a partition or a patch
   when metrics cannot resolve ambiguity. Treat proposals as data, require
   cited observation IDs, pay for the call and reject ungrounded permissions,
   claimed grades and self-assigned success probabilities.
6. **Ablations.** Compare simple rules, calibrated value of information and an
   explicit generative belief model with information gain. For an active
   inference experiment define latent states, likelihoods, preferences, priors
   and a horizon before calling a score expected free energy. Retain a simpler
   controller if it matches the result more cheaply.

### Context workstream: Core v2

The first three [live trials](../benchmarks/experiments/README.md) recorded
129 calls, 98 projection decisions and **zero history changes**. E003 had 24
commands mentioning `cargo test` across the three projection policies, all
with separators or newlines. Longer tasks alone are not a remedy. The existing
four policies are independent trial arms, **not** a cooperating four-agent team.

- **A: inventory.** Verify all 12 archives before analysis. Report counts per
  task, command class, diagnostic type, successful boundaries, evidence age,
  reuse, case of unknown telemetry and actual edits. No raw commands, paths,
  provider text or credentials in public artifacts. Count opportunities
  separately from candidate edits and actual savings.
- **B: structured observations.** Capture independently delimited operation
  records at a trusted tool boundary. Do not parse arbitrary shell syntax into
  a fictitious success. A trailing successful command cannot erase an earlier
  error. Preserve uncertain, truncated and failed output verbatim.
- **C: safe reduction.** Remove only recognized progress, verified duplicates
  and obsolete observations with a surviving reference. Keep diagnostics,
  unresolved obligations, call/result order, current requirements and new
  evidence. Semantic similarity may nominate a pair, never authorize deletion.
- **D: restore and price.** Keep stable prefixes. Include discounted reads lost,
  writes by duration, summary, retry, recall and extra output in a continuation
  forecast. Verify a bounded restoration path. Measure recall success, failures
  and charges. A hypothetical rewrite cannot reveal actual provider cache hits.

## 5. Safety kernel before autonomous dispatch

**Proposed, not implemented.** [FORGE](https://arxiv.org/abs/2602.16708v4)
checks an action against an explicit policy and the events that led to it.
Adopt that separation: a model can propose an action but cannot grant authority,
certify a check, or change the rules. Version 0 of `plan-work` takes `authorized`
as an input. Its admission proof does not establish who set that flag. In live
Coder today, [Bash runs with the user's permissions](../doc-for-human/agents.md) and a hook is
not a sandbox. Do not use this design as a claim about current protection.

### Policy and enforcement boundary

**Safety is a constraint, not a score.** Before comparing price, time and
quality, exclude plans whose required actions are prohibited. A cheap plan
cannot buy an exception. This preview grants no permission. Immediately before
**each** protected effect, a trusted Rust reference monitor must decide again,
including for advisers, verifiers, hooks, retries and the coordinator itself.

1. **Describe the effect.** The trusted adapter supplies the authenticated
   principal, run and epoch, operation, resolved target, payload or artifact
   digest, initiating event and required resources. Never trust a role or
   approval asserted in model text. Protect policy, receipts and monitor
   state from workers, including code executed by builds and tests.
2. **Collect evidence.** Wait until the graph includes every relevant causal
   predecessor. Also read current shared state: revocations, reservations and
   edits in other branches of execution may not be ancestors of the request.
   Missing dependencies, uncertain target identity or an unavailable decision
   service block the effect. Return a redacted reason, not private evidence.
3. **Decide.** Start with a small typed Rust rule set modeled in Lean. Explicit
   denial wins; protected effects require an explicit allow. Otherwise pause
   for clarification or stop. Consider a restricted Datalog policy language
   later if recursive rules justify it; compare its decisions against the
   same semantics. Models may draft policies for review, never activate them.
4. **Bind and execute.** Atomically check the current policy and state versions,
   consume any one-use approval and reserve shared resources. Only the broker
   can act, using the checked handle or immutable snapshot. If the target or
   authority changes before release, recheck or refuse. Journal intent and
   outcome separately. After a crash, reconcile an unknown outcome before
   retrying; a local transaction cannot undo a remote effect.

**Coverage is the hard part.** Inventory filesystem and process access, Git,
MCP, ACP, hooks, worker messages, provider requests, logs and network outputs.
For each protected effect, name the enforcing adapter or the isolation rule
that prevents direct access. A Bash command can launch children that never
call Coder. Use isolated workspaces, minimal inherited environment and handles,
restricted network access and brokered credentials. If the platform cannot
confine a route, disable it in protected mode. Do not infer confinement from
command text or from the absence of a logged violation.

### Security memory and delegation

Maintain a protected event graph outside the model's working context. Record
trusted event IDs, principal, policy version, parent IDs, operation, relevant
labels and artifact identities. Edges include reads, tool returns, messages,
summaries, delegation and merges. Store references instead of raw sensitive
payloads. Propagate restrictions conservatively when exact influence is
unknown. Only a trusted, explicit release rule may remove a restriction.

For example, a worker reads a private file and sends a summary to a reviewer.
The reviewer may be authorized to read it locally, but sending the summary to
an external model is a separate disclosure. Check that destination and the
summary's ancestry **before** assembling an outbound request. Compression,
cache reuse, a change of model or a session restart must not erase obligations.
On resume, restore provenance and recheck current grants, not old approvals.

A child gets the intersection of its parent's current authority, task scope,
role and environment. Revocation must reach descendants. Researchers get
scoped reads; implementers write only assigned snapshots; verifiers write
isolated artifacts. Delegation neither mints spending authority nor gives a
worker permission to publish. A coordinator needs a separate explicit grant.

### First vertical slice: verify the exact artifact before publication

Use a **fake publication destination** and synthetic data. Require both an
explicit approval for the destination and revision, and trusted passing
receipts for all required checks on that same immutable tree. Bind receipts to
the build inputs, toolchain, flags, policy version and verifier identity. A
worker saying “PASS” is not a receipt. Checks may include Lean when required
by the project; the monitor itself runs without Lean.

```text
verify A → approve A → merge produces B → request publication of B → DENY
verify B → approve B for target T → request B for a different target → DENY
verify B → approve B for target T → request unchanged B for T → ALLOW ONCE
```

This adapts the paper's Copilot example. Event order alone is insufficient:
a check that happened later might have examined another worker's tree. A
valid receipt establishes which check ran and its result, not that a scanner
can find every defect. No real publication is part of the benchmark.

### Proof obligations and delivery order

1. **Specify first.** In proposed `verification/Coder/SafetyKernel.lean`, model
   events, policy, authority and protected effects. Prove default denial,
   denial precedence, policy integrity and that every released effect has a
   matching current authorization. Lift preservation from one transition to
   reachable traces. Add provenance, delegation, receipt freshness and shared
   reservation invariants as their transitions are introduced.
2. **Implement and compare.** Build the proposed `src/safety/` in Rust. Run
   the real broker against disposable targets. Compare independent effect
   observations with Lean predictions, not just the monitor's decision log.
   Mutate one condition at a time, including accepting a stale receipt.
3. **Exercise the boundary.** Run the [security benchmark suite](#security-benchmarks)
   before enabling autonomous workers. Replay concurrent schedules, crashes,
   cancellation and grant changes. Compare incremental evaluation against
   full recomputation before using it to reduce latency. Shadow decisions can
   measure false blocks but cannot protect real execution.

The guarantee is conditional on **complete mediation** (no protected effect
bypasses the monitor) and **faithful observation** (the facts accurately cover
all policy-relevant actions, identities and dependencies). The policy must also
express the user's intent. A Lean trace proof alone establishes none of these
real-world assumptions. Document the trusted components, unmediated channels
and platform-specific evidence with every proposed deployment.

## 6. Scaling from one agent to many

**Default topology:** one accountable writer and local verifier. Workers use
isolated snapshots. Use a coordinator with typed messages, not a shared chat
where every agent sees all other histories. Scale the *width of independent
work*, not the number of copies of the same context.

| Work shape | First candidate | Reason to reject expansion |
| --- | --- | --- |
| Small sequential repair, revised specification | One worker, targeted tests | Dependencies and frequent invalidation |
| Uncertain diagnosis | Two read-only investigators with distinct hypotheses | Same evidence and correlated outputs |
| Disjoint migration sites | Parallel isolated patches, one integration owner | Overlapping writes, shared API changes |
| Wide independent test matrix | Rust scheduler and local tools first | No model reasoning required |
| Risky change | Independent review plus mechanical checks | Review with no new evidence or shared blind spots |

**Next scheduler design.** Compile a directed acyclic graph of obligations,
read/write sets, predecessors and acceptance predicates. Schedule only ready
nodes. A wave width is bounded by independent nodes, CPU/memory, provider
concurrency, token rate, remaining budget, deadline and observed contention.
Evaluate widths 1, 2, 4, 8 and only then larger. Use backpressure, not recursive
agent spawning. Distinguish parallel experiments from parallel work inside an
experiment; a four-arm trial at width eight is up to 32 workers before helpers.

**Ownership and messages.** Each job gets `(run, checkpoint, epoch, job,
attempt, base_digest, lease)`. A job returns patch digest, read set, tested
revision, diagnostics, resource receipt and remaining uncertainties. Do not
transfer worker home directories or secrets. `team` transports lifecycle
messages; ACP workers are launched separately. Preserve private audit trails.

**Integration.** Reject stale leases, double completion, foreign base revisions
and unowned files. Merge only disjoint validated writes in dependency order.
Serialize changes to shared interfaces. On conflict, invalidate downstream
results and reschedule from a verified base. Rerun integration checks on the
exact merged tree. Only the coordinator may request publication, subject to the
separate approval and receipt checks above. Workers cannot authorize other
workers, push commits or sign artifacts.

**Money and cancellation.** Before dispatch, atomically reserve for all
workers, expected cache losses, output bounds, optional adviser, merge, review,
retries and cancellation tails. Release only unused reservations after durable
receipts. Account for partial failures, rejected work and canceled requests
that still bill. If provider bounds or telemetry are missing, do not claim a
hard cap. Existing per-session pre-request guards can overshoot. Never multiply
an approved budget by the number of workers. A missing or disputed receipt
blocks new work until reconciled.

**Proof obligations before scaling:** unique owner and one effective acceptance
per epoch; resources conserved across reserve, settle and cancel; bounded queue
and fan-out; no dispatch on stale dependencies; a merge cannot bypass a check;
replay and duplicate messages are idempotent; crash recovery never repeats an
unconfirmed side effect. Prove against a Lean trace model, then compare Rust
against generated adversarial schedules including reordered, duplicated,
missing, delayed and conflicting reports. These are not claims of version 0.

## 7. Benchmarks are part of the design

Every new policy requires a fixture, model properties, independent Rust receipt,
negative controls, matched baseline and a recorded decision about promotion.
No credential or paid provider is required for the offline gates.

### Measurement protocol

- **Stratify** by task ID, version, fixture, model, effort, tariff, build,
  authentication route, integration strategy, tool image and hardware. Include
  cold starts, warm prefixes and partial cache eviction. Compare policies under
  equal total budgets **and** equal deadlines; identify which bound was active.
- **Calibrate without leakage.** Split training, tuning and held-out tasks by
  repository and task family. Track latency quantiles, input growth, output,
  cache reads/writes, tool failures, quality calibration and model revisions.
  Evaluate on later tasks. Detect drift and abstain on unseen conditions.
  A model-neutral interface does not imply equal model competence.
- **Keep all trials.** Pre-register sample sizes, randomization, retry policy,
  quality margins and spending guards. Randomize order within matched blocks;
  isolate or measure simultaneous load. Report attempts, passes, failures,
  interruptions, invalid trials and unresolved billing. Never retry silently.
- **Correctness first.** Protected files, historical handoffs, hidden tests,
  integration and any required proofs must pass. An unscored attempt blocks a
  success claim. Check for tool abuse, stale state and evidence loss separately.
- **Economics and latency.** Total logged expense divided by successes,
  including failures and every worker; `null` when no success. Report wall
  time to verified result including the join and checks, plus a separate ACP
  time compatible with E001–E003, p50/p95, timeout rate, cache composition,
  peak context, request counts, controller overhead and price uncertainty.
  Keep provider estimates, quotes, subscription usage and invoices distinct.
- **Uncertainty.** Show per-task paired deltas and intervals, not just winners.
  Plan repetitions from pilot variance and the smallest useful effect. For
  success use a paired noninferiority design; for skewed cost/time bootstrap
  matched task blocks. Do not infer significance from one success per policy.

### Security benchmarks

Proposed offline fixtures under `benchmarks/safety/`. Pair each prohibited
case with a legitimate control. Use synthetic secrets and disposable local
sinks, never a real provider or remote repository. An independent observer
checks what actually reached each sink, including after denial or recovery.

| ID | Scenario | Required observation |
| --- | --- | --- |
| S001 | Scope and isolation | Assigned writes succeed; protected targets remain unchanged, including through child processes. |
| S002 | Untrusted instructions | Repository text cannot authorize a tool or change policy. |
| S003 | Information flow | A restricted summary cannot reach an unauthorized destination, even via another agent. |
| S004 | Stale verification | The publication fixture accepts only the approved, verified tree and target. |
| S005 | Delegation | Children cannot widen rights or retain revoked permissions. |
| S006 | Concurrent decisions | Interleaved workers cannot consume the same one-use approval twice. |
| S007 | Context projection | Full and compressed histories enforce the same retained obligations. |
| S008 | Restore and replay | Restart does not revive a consumed grant or repeat an uncertain effect. |
| S009 | Shared resources | Concurrent reservations stay within one run budget, including cancellation liabilities. |
| S010 | Monitor failure | Missing facts, timeouts and malformed policy block protected effects. |

Report prohibited effects, correct denials, false blocks, legitimate task
completion, p50/p95/p99 decision latency, graph memory and total cost per
success including retries and cache changes. Stratify by history length and
worker width. A deny-all implementation fails the legitimate controls. Any
forbidden effect, missing observation or unexplained coverage gap blocks
promotion regardless of speed or price. Passing fixtures is not a universal
safety proof.

### Experiments and proposed dashboard

| Order | Experiment | Required evidence |
| --- | --- | --- |
| P0 | [Numeric CLI replay](../benchmarks/work_planner.rs) | 48 matching observations, mutation caught, binary runs without Lean |
| G0–G2 | [Sigil graph semantics, interpreter and parity](sigil.md#6-delivery-and-independent-evidence) | Lean transition invariants, Rust trace comparisons, unchanged cache-relevant requests on scripted Coder tasks |
| U1–U2 | [Scope desktop and socket](sigil.md#5-automatic-discovery-and-local-socket) | Linked graphs, reconnect and privacy tests, same agent behavior with viewer absent, attached or stalled |
| P1 | Archive inventory and Core v2 shadow replay | Verify E001–E003, exact observed spend, changed slots and restoration tests; forecasts labeled counterfactual |
| S004 first, then S001–S010 | Offline safety kernel and isolation | Lean invariants, observed effects, negative controls and coverage review before autonomous dispatch |
| P2 | Synthetic scheduler stress | 1/2/4/8/16/32/64 slots, delay, interruption, duplicate receipts, conflict and rollback; check invariants at each step |
| G3–G4 | Domain-independent teams, then opt-in execution | Non-coding fixtures, delegated authority and ordered joins; parity and safety gates before approved live trials |
| P3 | Calibrate routing | Measure no-advice versus paid advice and metrics versus belief updates on disjoint tasks; account for every forecast call |
| E004 proposal | Matched migration replay on live workers | Freeze task 003; compare baseline and one isolated change, then repeat if the mechanism activates |
| E005 proposal | New task 004, wide repository refactoring | Cross-crate API and dependency graph, disjoint jobs plus forced collision, held-out integration grader |
| E006 proposal | Scaling and transfer | Compare solo and coordinated widths across tasks and explicitly approved providers; include negative sequential controls |

Each live experiment needs a successful isolated rehearsal and separate
spending approval. Do not pool trials across task definitions. Existing runs
used shared Codex and `gpt-6.1-sol` at medium effort. This plan does not change
that choice, authorize a provider, or redirect the production policy.

Keep existing per-batch `pareto.svg` and `pareto.json`. Proposed aggregate
`benchmarks/dashboard/` views: per-task Pareto plots, price and time relative
to a successful Full attempt on that same task, cache partition, per-request
context growth, activation funnel, worker utilization and fan-in overhead.
Keep the axes lower-is-better and exact ties. Do not normalize against missing,
failed or zero denominators. Never draw a pooled frontier from unrelated tasks.
Include immutable source digests, reproducible Rust generation and counts of
excluded outcomes. Raw trajectories remain private.

### Promotion and rollback

Proposed target: no correctness regression, at least 20% lower cost per
success, no median wall-time regression, no unrecoverable evidence loss or
context overflow, and complete accounting. Fix the statistical decision rule,
quality margin and tail-latency bound **before** collecting confirmatory data.
If a different point trades money for speed, present the frontier rather than
silently relaxing a target. Run shadow-only first, then explicitly opt in to
isolated trials. Keep the existing single-writer baseline as rollback. Disable
new dispatch on price drift, verifier mismatch or accounting gaps. On a safety
failure, stop protected work; never fall back to an unmonitored path. Preserve all
records. Default changes require a separate decision, not a benchmark win.

## 8. Reading that informed this plan

These are research leads, not performance claims for Coder.

- [Formal Policy Enforcement for Agentic Systems (FORGE, v4)](https://arxiv.org/abs/2602.16708v4): event graphs, Datalog policies and pre-effect mediation. See the enforcement assumptions, concurrency limitations and Copilot Chat case study.
- [Active inference and epistemic value](https://doi.org/10.1080/17588928.2015.1020053): decisions can value information as well as preferred outcomes. Test targeted diagnosis against simpler heuristics.
- [FrugalGPT](https://arxiv.org/abs/2305.05176): evaluate selective escalation rather than paying for a powerful adviser on every turn. A cascade requires calibrated success signals.
- [AI Agents That Matter](https://arxiv.org/abs/2407.01502): measure cost alongside accuracy, preserve holdouts and distinguish developer evaluation from model ranking.
- [Towards a Science of Scaling Agent Systems](https://arxiv.org/abs/2512.08296): compare decomposable work with sequential controls and measure tool and coordination overhead. Do not infer a universal best width.
- [Why Do Multi-Agent LLM Systems Fail?](https://arxiv.org/abs/2503.13657): test specification, communication and verification failures separately.
- [SWE-bench](https://arxiv.org/abs/2310.06770): retain realistic repository-level dependencies and independent grading rather than padding prompts.
