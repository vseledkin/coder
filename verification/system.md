# How the Coder system proofs fit together

[Plan](../doc-for-agent/backlog/lean-system-plan.md) · [Verification gates](README.md) · [Root proof](Coder/System.lean) · [Source inventory](system-functions.txt)

There are two different hierarchies. **Ownership** assigns one primary location to each imported model and workspace source root. **Behavior** connects components by projections and proves their assumptions where they meet. A node in the first hierarchy does not imply a proof in the second.

## Ownership and evidence levels

[Hierarchy](Coder/System/Hierarchy.lean) groups the product into five areas and sixteen domains. [Audit](Audit.lean) compares the declared model names with the modules actually imported, in both directions, and rejects duplicate owners or unassigned source roots. The root `Coder` aggregates them. In the table, *local* means the existing component models apply only to their stated boundaries; *joined* names the part in the first composition. Neither label means every function is implemented correctly.

| Area | Domain | First composition and remaining work |
|---|---|---|
| Product | Lifecycle | Local. The composition starts **after** user submission. Prove launch and command parsing supply a valid initial session. |
| Product | Sessions | Joined for disjoint foreground runs. Shared stores, resume, fork, writer contention and recovery remain local. |
| Product | Identity | Local. Bind session identity to the authenticated connection and actual workspace across switches. |
| Execution | Agent | Joined for a single active objective and its ordered calls. Connect edits, replacements, busy input and host completion policy. |
| Execution | Tools | [Ordered goal batches](#ordered-goal-batches) with fixed Bash permission. Derive dispatch authority for Bash, hooks, MCP and external agents at each effect. |
| Execution | Sigil | Joined for logical call admission, owner, visits and continuation. Prove actual interpreter frames refine those transitions. |
| Execution | Sigil hosts | Local. Establish the reviewed program, host capability and profile at launch, across each host. |
| Resources | Durability | [Durable goal recovery](#durable-goal-recovery) joins one reserved update to billing, journal repair and transcript merge. General storage failures remain open. |
| Resources | Accounting | Joined for normalized token counts, optional reported amounts, admission and posting. No tariff, float-conversion or provider truth guarantee. |
| Resources | Context | Stable input prefix observed. Join summary, memory, projection, recovery and switching to goal identity. |
| Interfaces | Wire | Local Responses fixture. Separate logical calls from physical attempts, streaming, retries and late receipts. |
| Interfaces | Terminal | Real plain-mode command exercised. Join asynchronous edits, cancellation and draft ownership. |
| Interfaces | Scope | Local. Prove attaching, publishing and reconnecting do not change execution. |
| Interfaces | Voice | Local. Bind callbacks to the originating composer and session. |
| Assurance | Operations | Local build, release and offline models. Join effect isolation and evidence provenance. |
| Assurance | Composition | Generic machines, refinement, disjoint interleaving and one concrete session profile. Extend at each boundary above. |

[The Rust test](../tests/cli/inventory.rs) parses the root and each explicit workspace member's `src/` with `syn`. Each [inventory row](system-functions.txt) is `relative/path.rs` followed by sorted function names, including repeated names, nested declarations, trait methods, inline tests and inactive `cfg` branches. **Default evidence for every such name is inventory only.**

### Versioned coverage matrix

Run `make coverage-matrix` in a full checkout (Git and Python 3.11+). It builds the Lean indexes, then writes `target/verification/coverage.tsv` and challenges the inventory in temporary copies. The implementation gate does the same against **its own** indexes. The isolated model gate does not need Rust sources. Inspect a path with:

```sh
awk -F '\t' '$2=="function" && $4=="src/agent.rs::continue_goal" {print $10,$11,$12,$15}' target/verification/coverage.tsv
```

- `coverage-v1` identifies a Rust declaration by `(subject, guard)` and keeps the syn fingerprint. Count distinct keys, not rows: one function can have multiple replay links. `level` is the linked Lean declaration’s abstraction level, not an assessment of Rust proof strength. `replay-link` means the indexes agree about the owner, theorem, test and receipt, **not** that this run passed. Use the full gate for fresh AST and behavior checks.
- [State owners](coverage/owners.tsv) name the owner, entry and effects of every production Rust declaration in this snapshot. `source-note` is a source observation; `unmodeled` means no registered contract here. `unknown` records missing attribution, `-` an absent or inapplicable field. The [module map](coverage/modules.tsv) supplies a source boundary, entry surface and possible effects for each production module. Only targets and modules may use `module:` context. A production function must keep its own record; each guard must resolve to one reviewed [selection boundary](coverage/supplement.tsv). Domain and target alone are not state ownership or reachability. Tests, experiments and exclusions have separate scopes and reasons.
- [The generator](coverage/matrix.py) follows the workspace’s literal manifests and conventional module layout. It captures inherited test edges, shared sources, feature declarations and single-line guard sites, not a compiler-resolved feature graph. The lexical scan may miss new syntax or match comments. Macro expansions, closures, dependency internals and remote services are not individually classified. Script detection uses Git entries, nonignored local files, executable modes and known paths or suffixes. New operational scripts need explicit owner and effect entries. Adapter notes identify checkout entry points, not runtime-selected services or complete transitive effects.
- [Reviewed pins](coverage/pins.tsv) summarize ordered row groups, including unlinked declarations and raw script/module digests. For intentional changes generate a candidate with `python3 -B verification/coverage/matrix.py --summary > target/verification/candidate.tsv` **after** refreshing both indexes. Review the changed rows and source diff before replacing pins. Never regenerate the baseline inside a gate. [Controls](coverage/probe.py) reject missing rows, invalid proof links, removed exclusions, scripts and features, and coordinated deletion from all five inputs (name baseline, symbol, footprint, owner and contract index).

## Qualified Rust contracts

[Checkout supplement](coverage/supplement.md) partitions the paths without direct matrix rows, checks feature selectors and literal inclusions, and names embedded adapters and build transformations. Run `python3 -B verification/coverage/check_supplement.py --expand` for exact path ownership. This file-level check does not assign proofs to unreviewed functions.

[The lexical visitor](../tests/cli/inventory/qualified.rs) also records [qualified declarations](system-symbols.tsv): source path and lexical owners, local `cfg`/`cfg_attr`/`test` guards, and a SHA-256 fingerprint of the token-rendered declaration including its body. It distinguishes same-named methods and guarded variants. This is not compiler name resolution. Out-of-file parent attributes, changed callees, types, dependencies, macros, generated code, closures as separate functions, external tests, examples, benchmarks, scripts and CI need separate review. Guards are syntax, not evaluated feature profiles.

[Local syntax sites](system-sites.tsv) join on **qualified identity, guard and declaration hash**. The [Rust visitor](../tests/cli/inventory/footprint.rs) recomputes the table during replay; the matrix adds a `syntax` row for every production declaration. Look up `continue_goal` to find `check_cost` alongside the goal and cancellation checks. Columns after the hash are sets of mutable parameters/borrows, direct assignment targets, call spellings and opaque or deferred constructs. `-` means no site detected, **not** no effect. Nested functions have separate owners; closures are flagged and scanned under the enclosing function. No arguments or literal contents are recorded. The scan cannot resolve a method, expand a macro, distinguish aliases or infer actual order, multiplicity, implicit writes or downstream effects. It directs review, never grants a contract or a permission. Review changed sites with the corresponding declaration, effect owner and proof or explicit gap before accepting a new baseline.

`make proof-index` writes `target/verification/contract-index.tsv` alongside the Lean index. Filter column 5 for `replay` or `missing`. A declaration can have multiple reviewed effects with distinct receipts (for example, foreground and recovery charges). Count distinct symbol and guard pairs for coverage, not output rows. Each [reviewed link](system-contracts.tsv) names an entry, effect, theorem, test, receipt and remaining gap. [ProofIndex](ProofIndex.lean) checks the old name multiplicities, unique keys, pinned declaration fingerprints, theorem and prediction kinds, receipt owner and required links. [Conformance probes](contract_probe.py) challenge deletion, redirection, duplicates, stale evidence and broken joins. A link only identifies **related finite replay**; it does not show the test executed every path or that the theorem refines the Rust body.

Review `system-functions.txt` and `system-symbols.tsv` from a fresh implementation run against both baselines. Inspect changes before updating either file; review affected callers, contracts and replay evidence even if the caller hash did not change. For a required link update the independent `requiredBindings` obligation too. Neither gate regenerates expectations. The model-only gate uses checked-in text without Cargo, Python or live Rust sources.

## Behavioral hierarchy

1. **Primitives:** [cache split](Coder/CachePricing.lean), [goal settlement](Coder/Goal.lean), [accounting](Coder/Accounting.lean), [spending policy](Coder/Spending.lean), [delivery](Coder/Sigil/Queue.lean), [visit claims](Coder/Sigil/Activation.lean) and [Sigil routing](Coder/Sigil/Goal.lean).
2. **Components:** [Composition](Coder/System/Composition.lean) defines `Machine`, `Safe`, `Reachable` and `Projection`. A hidden event must leave the projected state unchanged. Projections compose. `combine` lifts two local invariants only with a separate proof of the cross-state relation and pre-effect permission. The local proofs alone cannot establish either.
3. **Session:** [Session](Coder/System/Session.lean) joins goal, call tickets, accounting, queued input, cancellation and a final-view owner. [Proofs](Coder/System/Proofs.lean) supplies both projections and `bridge`. At every prefix, issued tickets equal settled calls plus the pending bit; the goal turn matches that count. Only the outstanding key can settle. An active budgeted goal has strictly positive remaining room.
4. **Product:** [Interleave](Coder/System/Interleave.lean) proves that disjoint session steps can be swapped without changing the final state. [System](Coder/System.lean) specializes it and projects product → session → goal. Prefix safety, bounded admission and objective stability hold for any interleaving of these modeled sessions, not for arbitrary effects on a shared filesystem.
5. **Implementation observations:** [Replay](Coder/System/Replay.lean) proves native and graph admission agree on reachable states and on arbitrary lists of final responses in this profile. A denied offer is not sent. [The CLI tests](../tests/cli/goal.rs) separately exercise real local HTTP, stored state and journal events. Finite observations are not a proof that Rust simulates every modeled transition.

### First profile: producer → consumer contracts

| Producer → consumer | State, assumption and check |
|---|---|
| [Console::goal](../src/console/goal.rs) → [agent::run](../src/agent.rs) or [run_session](../src/agent/loopback.rs) | Start after one submitted objective, positive optional token budget, fresh usage and no earlier pending work. `initial` is not a restart. |
| [Control::goal_waiting](../src/control.rs), `check_cost` → `continue_goal` | Queue and cancellation block new admissions. No new prompt is consumed. The model latches these inputs until this run ends; it does not model subsequent delivery. |
| `Session::account`, [Goal::account](../src/goal.rs) → [commit_charge](../src/session/billing.rs) | One logical pending call accepts one post. `Receipt` supplies normalized counts and optional already-billed amounts. `Accounting.record` preserves the protected subtotal. Missing prices stay unknown. An in-flight call can exceed an admission cap. |
| [Session::finish_turn](../src/session.rs) → [Local::apply](../src/agent/loopback.rs) | A successful final reply provides the current owner. `posted` abstracts accounting and finalization together, not their crash points. A post after cancellation may settle but cannot reactivate. |
| [DeliverNext → BeginTurn](../benchmarks/sigil/coder.sgl) → [interpreter](../crates/sigil-runtime/src/text.rs) → `Session::reminder` and next request | `ticket_spec` uses the owner and a fresh activation. Site 0 and the session-indexed frame represent a logical request, not physical node IDs. Empty bindings abstract already prepared Full context. The mapping to real identifiers is still an assumption. |

`systemGoalHistory` compares six runs (two engines × budgets 100, 54, 27). Columns are graph selector, token budget, observed wire count, persisted model calls, used units, completion and budget flags, one tool count per send, then the ordered journal projection. Codes: 10 user, 20 usage, 30 continuation, 40 successful graph exit. The tool names, objective, appended turn notes, input prefixes and lack of extra requests are checked at the Rust boundary. The graph exit is a fixture expectation, not a theorem about arbitrary interpreter exits. [Negative controls](check.sh) move a reminder before its receipt, insert a user prompt and double-post at a budget boundary. Existing `goalRuns`, `goalSpending`, `goalWorkspace` and `sigilGoalDenied` cover adjacent cases independently.

## One finalized answer, one continuation

[Delivery](Coder/System/Delivery.lean) starts at `FinishTurn` for a settled, tool-free Full answer, not at arbitrary graph entry. `from_post` supplies the reachable session. `past` bounds **every** consumed visit serial by settled calls plus the pending bit. Uniqueness on its own would allow a future serial to be missing. `available` combines this bound, the session invariant and `SigilGoal.signal`: a reachable idle session with a previous answer has a usable ticket exactly when its delivery gate opens.

- A successful window has exactly `FinishView(turn,view) → DeliverNext(owner) → BeginTurn → SendAttempt`. `ordered_send` proves the order, not just membership. `ordered` bounds every finite prefix by four steps and a single reminder. `send_authorized` transfers permission to the original session and constructs its reachable successor.
- [Refinement](Coder/System/Refinement.lean) checks the pre-dispatch permission and the complete ordered observation list for each represented step. Only observation-free, permitted steps with unchanged abstract state can be hidden. The delivery instance retains every modeled operation and outcome. This is **forward simulation between Lean models**, not a theorem over compiled Rust. The observation alphabet still needs independent review.
- [Runtime probe](../tests/cli/delivery.rs) loads the real Full program and changed graphs, drives the [interpreter](../crates/sigil-runtime/src/lib.rs) with a scripted adapter, and checks paired notifications, root frame and contiguous one-based visit IDs outside the callback. The [prediction](Coder/System/DeliveryReplay.lean) distinguishes interpreter visits from host callbacks. A limit can return `done` without calling the adapter; a skipped callback is different. A stale delivery must fail before the adapter sees it.

`deliveryWindow.json` rows contain case, successful exit, send count, delivery callback count, then `(site, visit ID, returned)` triples for selected visits, a zero separator and ordered adapter callback codes. Sites: 1 final, 2 queue, 3 turn, 4 ask, 5 reduced-limit begin, 6 second open. Cases 0–2 are continuation, exhausted outer limit and host skip. Cases 3–8 require `SG103`: early delivery, duplicate delivery, bypassed begin, repeated finalization, delivery after a revoked turn and a foreign handle. The exhausted-begin probe records the failed follow-up separately after the modeled window stops.

Scope: stable host inputs and allowance between answer and send; no tools, repair loop, retries, failed persistence, arbitrary graph permission or asynchronous cancellation during this window. The foreign handle is a second runtime session, not a persisted session switch. The adapter supplies the skip; it does not exercise a real asynchronous queue. Logical serials are **not** runtime visit IDs. The six [CLI histories](../tests/cli/goal.rs) provide separate local HTTP and journal observations; neither probe is a complete Rust refinement.

### Visit capacity and failure sites

A turn allowance, an interpreter activation, an adapter callback and a model call are different events. For example, the [live certificate](Coder/System/LiveBudget.lean) uses the same checked Full report and ledger as [mixed settlement](Coder/System/VisitSettlement.lean). Two answers use 41 of 384 available visits. One turn remains, but completion denies both controllers a third ticket. At a hypothetical allowance of 40 the missing site would be `queue`, **not** the second `ask`.

* [VisitFuel](Coder/System/VisitFuel.lean) counts `open`, 19 sites per paid turn (including the nested measurement), and two extra sites for an optional terminal singleton tool. `certified` derives `k ≤ L` from the ticket ledger. For effective `1 ≤ L ≤ 65,536`, `1 + 19k + extra ≤ 19L + 3 ≤ 128L ≤ 8,388,608`. `every_payment` carries consumed visits into the next suffix. Under this route and the [host allocation](../crates/sigil-runtime/src/text.rs), exhaustion **cannot** explain a stop. A certificate concerns required sites, not guaranteed success of each dispatch. It excludes repairs, summary batches, arbitrary graphs and omitted or failing observations.
* [Activation](Coder/System/Activation.lean) tests a different boundary: the public scripted interpreter with deliberately small **run-wide** limits. `projection` preserves the admitted address prefix. `unwind` returns failed on the open parent, preserves earlier child outcomes and omits the refused child. `LiveBudget.fits` relates full admission to the length guard. On the one-part summary route, `accounting` separates send (13), report (14), archive (18) and main reply (23) for every cap. These counters do not measure price or persistence. The scripted second iteration follows cutoff → more → tail, not an interactive continuation.
* [FailureSites](Coder/System/FailureSites.lean) joins the delivery phases to a scripted adapter. Replacing a same-turn view invalidates its old serial. Opening another session does **not** itself revoke the original handle: `queue` rejects the foreign handle but accepts the original. Separate changes bypass `BeginTurn` or repeat `FinishView`. `stop` suppresses the failed adapter action and all subsequent dispatch. Rust checks the loaded bindings, the first failed site and the full notification/action order, not just `SG103`. A live host need not accept the extra open. No CLI admission, persisted-owner check or HTTP effect follows from this probe.

[Interpreter tests](../tests/cli/delivery.rs) export `fullActivationLimit` (31 rows: case, turn and visit limits, exit, calls, output, summary sends/reports/archives, visit count; then ID, agent, site, frame, outcome and absolute close ordinal per visit) and `deliveryFailureSites` (seven rows: case, exit, output, calls, visit count, failed ID/site, action/send/delivery/finalization counts and late events; then ID, site, outcome and action per visit). Zero action means no adapter dispatch. The first compares the report with and without an observer; both derive receipt fields from execution, not from expected paths. [Controls](check.sh) distinguish pre-dispatch denial, failed script lookup, exhausted turns, child ordering, premature summary effects, stale callbacks and lost positive controls.

### Repeated foreground continuations

[Turns](Coder/System/Turns.lean) threads each settled state into the next delivery window. `admitted` derives session authorization and a real ticket from the host execution, not an extra assumption that a send succeeded. `split` and `fresh_finish` establish the exact sequence at every position: finish the current call and view, deliver to the owner, begin, then ask. `history` proves each prefix consumes one ticket and records one reply per round, conserves goal units and keeps the entire accounting fold, including unknown charges. `replay` proves both modeled controllers append only a reminder and usage per continuation with the two goal tools, never another user submission. `denied` excludes successful delivery after a stop, queued input, cancellation, exhausted allowance or a spending denial.

The witness starts with call 1 and view 17, reaches 81 units on the third call, and cannot continue. The next view generation is a chain input convention, **not** proof that Rust allocates or validates such a counter. The host samples remain fixed inside each successful window. There is no physical-send atomicity, mid-window cancellation, unrelated billing or tool execution claim.

[TurnReplay](Coder/System/TurnReplay.lean) derives the reminder number and strictly positive remaining budget from each prefix. The [CLI test](../tests/cli/goal.rs) serves requests until exit and checks that the real input prefix stays unchanged, exactly one progress message and one developer reminder are appended, and each journal usage has a distinct billing ID. `systemTurns.json` rows record controller, budget, turn limit, completion request number (0 means none), observed sends, saved calls, goal units, status (0 complete, 1 budget-limited, 2 paused), usage and reminder counts, then `(turn, remaining)` pairs. The limit-only runs park the goal. Immediate completion and exact exhaustion admit no further request.

### Full visits, host actions and wire attempts

[VisitTrail](Coder/System/VisitTrail.lean) checks the [runtime callbacks](../crates/sigil-runtime/src/lib.rs) against a stack. A new visit has the next one-based **run-wide** serial. The root frame is zero. A call to `auto` remains on the stack while its `CompactContext` child uses the parent's serial as its frame. `prefixes` permits incomplete visits, `parent_return` requires the children to finish first, and `paired` checks a complete report **in start order**, not completion order. A caller binds the run and session; neither is in the callback. `Demo.no_decoder` shows why even a returned callback cannot by itself certify `queue.delivered`: the branch label comes from the report.

[VisitBridge](Coder/System/VisitBridge.lean) checks a narrower [Full route](../benchmarks/sigil/coder.sgl): one opening, text replies, a successful `measure.fits` per turn, no repair, tools, summary charge or retries. `submit` needs a permitted first ticket, not a previous answer. `Path` rechecks the signal against each settlement. `binding` splits any accepted continuation at its actual occurrence and supplies the corresponding fresh authorized send and matching post. Each window includes `final.ready`, `queue.delivered`, a new `turn.ready`, the intervening preparation and nested measurement, and exactly one `ask`. `no_bypass` excludes a direct jump. In this route the first two `ask` serials are **13 and 32**, not 1 and 2. `foreground` joins the whole route to native and Sigil call, offer and journal projections and final ticket denial. [VisitLink.measured_calls](Coder/System/VisitLink.lean) transfers the count and token balance to a checked observer run paired with that report; `observed_return` identifies a unique matching exit. This is conditional on the route and the externally supplied owner binding, not a proof that all Rust executions satisfy them.

The [binary test](../src/agent/loopback/foreground.rs) starts a separate disposable process per history. It uses the real interactive console, native loop or borrowed Full host, and local Responses peer. Test-only markers do not run in shipped builds. It checks the saved session ID and directory identity, provider UUID and prompt cache key, journal and transcript prefixes, actual tools and reminders, fresh billing IDs and ordered request numbers. The peer holds each POST while checking the payload and matching its bytes to the transport trace. No private handles, UUIDs or prompt text are exported.

| Boundary | Actual producer and identity | What differs between controllers |
|---|---|---|
| Submission and begin | Console user entry; checked outer iteration or `Local::perform(Begin)` inside a runtime visit | No native visit ID or `OpenSession` callback |
| Prepare, send, reply | Journal `model_call`; peer request number and transport response inside the send interval | Only Sigil has a surrounding `ask` visit; retry is not another visit |
| Settlement | `Session::finish_turn`, saved generation, billing ID, `usage.request`, measured units and goal status | Tool completion has a paired result and goes through `reserve` and `tools` on the graph |
| Finalization and delivery | Native post-turn check or Sigil `FinishView`; `continue_goal` and the separately persisted developer reminder | Full has no projected `context::View` payload. Native short-circuits inactive goals. Sigil may call and decline delivery; at the turn bound `queue.done` requires **no** adapter callback. |
| Return | Graph exit where present, then console result and idle metadata | The console parks a still-active goal after the controller reaches its turn bound |

[VisitReplay](Coder/System/VisitReplay.lean) predicts `foregroundDelivery` for six schedules per engine. All **558** ordered events are retained. The 23 columns are controller, case, ordinal, point, site, visit, frame, result, session and provider match bits, generation delta, items, starts, meter turn, calls, usage rows, goal units, reminders, status, billing relation, latest attempt, latest success and last posted attempt. Notification rows have no ledger sample. Under a 503 followed by success and one continuation, POSTs 2 and 3 are charged, not POST 1. Equality at 27 or 54 units blocks more calls. Completion on either reply stops the goal. These retry and tool cases are **finite observations**, not extensions of the text-only theorem. The observer does not expose private interpreter handles, prove failure-free tracing or make cancellation atomic with dispatch.

### Admission, private handles and interpreter cutoffs

**One clock, two evidence tracks.** `foregroundAdmission` reruns those six
schedules under each controller. The [observer](../src/agent/loopback/foreground.rs)
keeps all 558 delivery rows from these runs. It adds 134 rows at the actual
spending decision, saved user input, logical request start, physical peer
and posting. The extra column gives the preceding delivery ordinal (zero
before execution); equal ticks keep capture order. The two initial cost
checks are different: command admission precedes installation, turn admission
precedes submission. Budget and recheck can see identical balances and still
be separate events. A 503 precedes the accepted retry on the same logical
turn. Only the accepted response creates a local charge. Unknown subsequent
cost is permitted here because the fixture is uncapped.

* [Admission.preserve](Coder/System/Admission.lean) links a granted ticket,
  a synchronized ledger and any number of rejected attempts without receipts
  to one post. `agreement` compares the whole generated admission sequence
  for arbitrary script fuel, not arbitrary transport failures.
* [Common.certified](Coder/System/Common.lean) checks the six pairs against
  a shared event sequence and reconstructs each controller's raw delivery rows
  from the shared samples and its layout. [Chronology.joined](Coder/System/Chronology.lean)
  checks the merged order and projects both original tracks without loss.
  Comparing only reduced rows is insufficient: `Controls.blind` exhibits a
  change outside the common projection. The gate compares the full 16,050
  fields. This is finite conformance, not a proof for other providers.

**What the terminal observer cannot see.** [Handles](Coder/System/Handles.lean)
derives private producers on the text path and joins the first continuation to
one `update_goal` completion in `Completion.joint`. The second dispatch needs
a settled ledger, sufficient room, no sampled inhibitor and an accepted
report. `Completion.veto` keeps report acceptance but enqueues input: the
frame remains aligned, delivery skips and neither controller has a ticket.
Report position, session index, prepared-view serial and billing identity
are different coordinates. A spare session must not redirect delivery; a
second preparation can supersede a view **within the same turn**.

Two isolated [library tests](../crates/sigil-runtime/src/tests.rs) run a
scripted adapter, not the terminal peer. [PrivateReplay](Coder/System/PrivateReplay.lean)
predicts selected relations before and after seven primitive kinds: ten
routes, 92 samples. Six reject missing or repeated finalization, double
delivery, send before begin, a wrong session or a stale view. A failed
session comparison can consume the pending delivery token without calling
the adapter. Positive controls include an unused spare object and the
newest view. [RuntimeCut.safe_cut](Coder/System/RuntimeCut.lean) relates
any visit allowance on the successful mixed script to a reachable ordered
prefix of the same two-entry ledger, with no repeated stamps. `mixedRuntime`
checks allowances 0 through 41 plus 384. At 7 and 26 the admitted parent
fails and the denied child never receives a visit. At 38 the tool has run
but the second post is absent. The harness does not lower the public limit.

[Suite](Suite.lean) checks exact discovery and passing names for each isolated
library owner, and one uniquely named file per stage. [The gate](check.sh)
publishes them without replacement and tests missing and redirected owners.
These private-port observations and the terminal receipt are **separate
runs**. They do not establish runtime identity across processes, correctness
of arbitrary graph rewrites, storage durability, atomic cancellation or
compiled-Rust refinement.

### Continuation decision and reservation boundary

[Decision](Coder/System/Decision.lean) starts after the reply has posted, at
a pursued final boundary with successful reminder storage. `sampled_cost`
proves that **both** engines check spending exactly when a ticket remains,
the sampled queue is empty, the goal is active and cancellation is clear.
Native may bypass an inactive goal earlier; Full Sigil may sample input
before declining it. `intact` preserves FIFO contents either way. With a
settled window and no unrepresented queue latch, `exact_callback` equates
a saved reminder with the **existence** of a legal host execution to a
fresh send. It does not guarantee a send, or make sampling atomic with it.

`agent::loopback::foreground::foreground_decision` observes those same
reads, the actual admission verdict and reminder result, not an extra
poll. `foregroundDecision` contains 24 boundaries for eight scripts per
controller, with an empty plain channel. After three cents of protected
spending, a four-cent cap permits a reminder; three cents stops the goal.
Negative controls change the queue, skip a check, roll back the total,
save despite refusal or misreport the stop. The nonempty channel and
interruption sanity checks are isolated, not those terminal histories.
Retry, loop limits and tool completion do not test failed persistence.

[MixedJoin](Coder/System/MixedJoin.lean) links the progress then completion
script in `foregroundAdmission` to the private-handle and `mixedRuntime`
models. `joined` uses only the first 27 merged rows to bind the reservation
coordinates for a supplied origin. A stale generation can still pass local
post authorization but not the ledger guard, even when both observed clocks
are shifted together. `plateau` and `no_decoder` expose what the common
trace **cannot** establish: limits 32 through 38 have the same prefix;
36 and 37 differ on reservation. Keep the interpreter cutoff as separate
evidence. These are compatible projections from separate fixtures, not one
atomic Rust run or a decoder of arbitrary durable state.

### Pending inputs and terminal handoff

[PendingInputs](Coder/System/PendingInputs.lean) relates an ordered list of enqueue/cancel events to actual `Session.step` executions, at every cut. Each input remains visible. The waiting visit stays exclusive and its pre-reply ledger unchanged. The two latches summarize presence, not a FIFO. There are two distinct exits:

* A matching reply can still post exactly once. `Outcome` links its debit, view and retained latches to the preceding send. Any inhibitor excludes a new session send, a native or graph ticket, and any successful reminder or ask in the resulting delivery window. This is not a claim that an arbitrary late packet is accepted by Rust.
* An interrupted run with **no** receipt exits through `exitRun`, not a synthetic zero-price reply. `interrupted` parks the goal, preserves locally recorded usage and rejects posts. This does not establish zero remote cost. `manual` permits an explicit submission to clear cancellation but not a queued input. A new run key is required for the separate [stale key proof](Coder/System/GoalResume.lean).

[PendingDraft](Coder/System/PendingDraft.lean) composes `Draft.enter` and `Draft.restore` for one captured text draft. Its parts go to either the editor or the ordinary turn without duplication. A separately accepted ordinary reply increases the session ledger but leaves the parked goal alone. The goal-only balance equation is not applied to this longer session. No repeated edits, intervening queue consumer, attachment expansion or shell authorization is modeled.

[The PTY harness](../tests/cli/goal.rs) holds an unanswered POST until exit, or waits for a reserved shell reply using a private FIFO and a cue only the running command emits. Injection follows a real request, not a sleep. A queued draft must appear on screen before continuing. Cases 0–3 are unanswered interrupt, interrupted reserved tool, queued follow-up, and interrupted reserved tool with draft restoration. The latter two distinguish a separate user turn from an autonomous continuation. Rust checks the actual user, tool, usage, interruption and result order, billing stamps and model inputs. [PendingReplay](Coder/System/PendingReplay.lean) predicts `goalPending.json`: engine, case, pre-release dispatch and usage counts, stamp/queue/restoration bits, POST count, settled calls at first result, goal units, paused/interrupted bits, reminders, user entries, saved calls and usage entries. Only synthetic counts and flags leave the test.

### Bounded foreground progress

[Progress](Coder/System/Progress.lean) counts two units per remaining ticket plus one for a pending reply. Every successful send and post spends one; even the last admitted request retains fuel for its reply. `bounded` covers any reachable finite execution. `attempts` also counts work in schedules containing rejected proposals. A secondary rank includes both unset input latches. `stabilizes` proves any infinite attempt schedule eventually consists of rejections or already-latched inputs. `window` supplies a legal successor for every normalized response or an explicit goal, queue, cancellation, allowance or spending denial.

`fair_stop` additionally assumes continuously available dispatch is eventually selected and a continuously pending logical reply eventually posts. Under these assumptions the eventual state is idle and has a named denial. `starvation` exhibits the counterexample without response fairness: cancellation can repeat forever with a last outstanding reply. `rejected_tail` contrasts a fair stopped state with starvation of enabled work. There is no wall-clock bound, provider liveness claim or inclusion of the separate no-reply exit in that infinite-schedule theorem.

## Ordered goal batches

[GoalBatch](Coder/System/GoalBatch.lean) starts with a reserved, decoded reply for a live goal, one stable host grant and one usage sample. It models [agent::perform](../src/agent.rs), shared by native and [reviewed Sigil](../src/agent/loopback.rs). [Goal::tool](../src/goal.rs) previews settlement; it does not post a debit. A `tool_start` or `tool_end` can describe a rejection, not a process launch.

- `dispatch_iff` requires both permission and an active preview. `limit_cut` excludes every Bash launch on budget exhaustion or missing budgeted usage, including calls *before* the update.
- `ordered_cut` freezes the first accepted stop, successful reads and shell launches for any remaining calls. The loop can still record rejected results. `post_cut` projects the batch into a reachable pending session: one receipt advances the ledger once and neither engine admits another send. `witnesses` exercises the same order with and without a grant.
- [The CLI test](../tests/cli/goal.rs) `goal::ordered_goal_batch` records `goalBatch.json` from ten terminal runs. Each row contains engine (0 native, 1 Sigil), saved status (0 complete, 1 paused, 2 blocked, 3 budget limited, 4 usage limited), model calls, used goal units, tool attempts, Bash executions, rejected goal operations and three file markers. The six calls are Bash, stop, Bash, read, conflicting update, Bash. Only the first marker may exist. Blocked uses two earlier progress replies. [Controls](check.sh) challenge both suppressed and permitted effects, limits and replacement of a blocker.

This is a separate L3 interaction with L4 fixtures, not an expansion of the disjoint-session theorem to shared shell effects. It assumes successful reservation, valid normalized arguments and stable authority. It does not establish grant provenance, mid-batch revocation, crash recovery, successful completion of arbitrary commands or full Rust refinement.

## Durable goal recovery

[System.Recovery](Coder/System/Recovery.lean) covers one reserved `update_goal` with a stable billing stamp, a single writer and atomic metadata replacement. The stamp identifies the charge, **not** the session, visit or transcript generation. `Job.source` is a reachable logical session with one pending call. `Disk.session` is its proof projection: turn numbers, tickets and the view are history, not serialized permissions. `Disk.billing` counts only this stamp. Unknown input or an unknown billed amount stays optional; this model does not estimate prices.

| Surviving prefix | Recovery behavior |
|---|---|
| `reserved` or `recorded` | [The pending tail](../src/session.rs) contains usage and a placeholder or saved output. [The requested update](../src/goal.rs) is volatile. Charge the reply once, then park an otherwise active goal. Never infer completion from output text. |
| `debited` | [Metadata](../src/session/billing.rs) already includes goal status, usage, last billing ID and journal intent. Append the missing usage entry under its original ID and timestamp. |
| `logged` or `cleared` | Find the existing journal entry or already cleared intent. The matching last ID prevents another debit, even if the transcript generation still matches. |
| `merged` | The new generation makes the old pending tail stale. Discard it without another merge. |

`normalize` and `repeated` give the same settled state after any positive number of successful reopens. `repair_cut` checks a second interruption during recovery. `durable` composes [session safety](Coder/System/Proofs.lean), [billing](Coder/Billing.lean), [journal recovery](Coder/Journal.lean) and [goal parking](Coder/Goal.lean). `completion_boundary` assumes room in the token budget; `usage_once` also covers missing telemetry. `witnesses` reaches both a parked preview and a committed completion. These are L3 claims. They do not cover arbitrary crash schedules, multiple writers, torn files, storage errors, forks, or external effects.

[The L4 process test](../src/agent/tool_cut/goal.rs) runs native and reviewed Sigil sessions against local Responses. It exits at reservation (1), result checkpoint (4), metadata debit (8), journal append (6), or transcript merge (7). Case 8 exits again after receipt repair. Two clean `/goal` reopens must make no requests. `goalRecovery.json` rows contain engine, cut, the interrupted snapshot, an extra repaired snapshot for cut 8, then two reopened snapshots each followed by an interrupted-result bit. Snapshot fields: model calls, goal units, status (0 active, 1 paused, 2 complete), matching billing ID, outstanding receipt, usage entries, changed generation, pending file, recovery events. The test separately checks IDs, timestamps, saved output, cached input and unknown cost. [Negative controls](check.sh) challenge status, posting, stale merge and journal repair.

## Goal and session token totals

[Session.Balanced](Coder/System/GoalMeter.lean) relates two different totals. In a fresh foreground run with complete usage, **goal units + recorded cache reads = session input + output**. A pending request must belong to an active goal; otherwise the session could count a reply that the goal ignores. `Session.balanced` proves the invariant for every reachable prefix, `foreground_balanced` lifts it to independent session interleavings, and `Recovery.balanced` preserves it across a reserved update and restart. These statements assume no unrelated charges, no counter saturation and normalized final reports. They do not cover a pre-existing session subtotal, arbitrary retries or wire decoding.

A missing read count for nonzero input gives a conservative upper bound and marks the goal estimated. A measured zero gives the same units but no estimate flag. An impossible split retains the reported input but credits no cached reads. If output alone is missing, valid reads remain in the session ledger. Neither incomplete report adds a partial goal charge, and a budgeted goal cannot continue. An exhausted budget takes precedence over completion.

`goal::goal_cache_evidence` runs nine two-turn cases on each controller. `goalCacheEvidence.json` records engine, case, calls, goal units, estimated bit, goal status (0 complete, 1 budget-limited, 2 usage-limited), session input, cached reads, output and completeness, then final journal cache-measured, complete and write counts. The test also reconciles both journal deltas against saved totals. No provider prices are inferred from these counts.

### Goal edits and lifetime accounting

[Lifecycle](Coder/System/Lifecycle.lean) models a serialized local command after parsing and trimming. A clear removes the goal, not the session. An unfinished replacement needs affirmative confirmation; plain text alone is insufficient. An edit preserves budget and units. Editing a completed goal starts a new run **only** after session, transport, spending and persistence checks. Failed checks leave the old objective intact. A pending turn permits inspection but not a concurrent mutation. This is the owner's command boundary, not a claim that busy terminal input is discarded: cancellation and draft handling are separate.

Every accepted reply must match the owner, objective revision, run and turn. An edit changes the revision even if the same text returns; a resume changes the run and starts at turn one. `match_key`, `no_duplicate` and `unique` cover arbitrary future commands and replies, including a changed payload offered under an expired key. A charged reply may still report an illegal early block. Budget exhaustion takes precedence over completion. The ghost identities are not fields in the Rust goal file. The model assumes serialized access, correct association to the pending request, one normalized settlement per modeled goal turn and non-saturating counters. Multiple physical calls in a tool turn, racing saves, crash recovery mid-command and provider truth need separate evidence.

[AccountedGoal](Coder/System/AccountedGoal.lean) joins this machine to [Lifetime](Coder/System/Lifetime.lean). `safe` checks launch and dispatch against the **pre-step** protected session total. `project` gives both subsystem traces; `match_debits` derives the ordered call list independently from the accepted reply projection. `history` proves that the ledger is exactly the fold over those replies, with no duplicate keys. If counts are complete, retired objectives + ordinary use + current objective + cached reads equal session input + output. Ordinary use here is an initial partition, not an extra source of commands. After a missing price or an exhausted cap, `capped` rules out another launch or dispatch at that cap even across arbitrary edits, clear, replacement and uncapped work. It does not deny a legitimate outstanding debit.

[LifeReplay](Coder/System/LifeReplay.lean) predicts `goalLifecycle` for [nine CLI processes per controller](../tests/cli/goal.rs). Each row records controller, step, requests, denial, objective label, status, used, budget, calls, cents, two wire balances, usage records, graph exits and the first held request's prior units, calls and cents. Local steps have no held request. The fixture checks prompt and journal prefixes, one session, distinct billing IDs and matching update results. Prices are supplied charges, not estimates. Ten mutations target unauthorized substitution, lost usage, stale reminders, skipped relaunch, dropped spending, wrong budget priority, exhausted resume, missing history, cap bypass and a fabricated graph exit.

### Multiple charges in a blocked turn

A rejected tool call is neither a free response nor a completed turn. In
[Exchanges](Coder/System/Exchanges.lean), `history` preserves the lifetime
partition and folds every physical call into the ledger in order. Only the
goal projection combines measured units. `refine_turn` shows that the final
batch decision and that sum give the same goal as settling each exchange.
`Legal` requires an active goal and spending approval before **each** call;
intermediate packets contain tools. A single cap applies throughout a
[GoalProtocol](Coder/System/GoalProtocol.lean) history. `cut` and `history`
cover every prefix at a logical step boundary. `stutter` excludes both
state changes and charges on busy commands and stale delivery notices.
A stale notice is not a fresh unrecorded provider execution.

[BlockAudit](Coder/System/BlockAudit.lean) derives two distinct accepted
predecessors since the last successful launch. Its `Demo.changed_revision`
shows why this alone is insufficient: an edit in a gap with no pending
request can keep the run number. [ObjectiveAudit](Coder/System/ObjectiveAudit.lean)
refuses direct edit, pause and clear commands throughout foreground activity,
not just during dispatch. An explicit successful relaunch starts another
run. `GoalProtocol.blocked` joins the audit to actual settlement and the
ordered bill. The accepted predecessors share the owner, run, revision and
objective at their respective pre-states. `Demo.path` and `Demo.witness`
include a denied edit between turns and reach blocked with five charges.
This guard models foreground ownership, not key handling or cancellation.

[BlockReplay](Coder/System/BlockReplay.lean) predicts eight rows for
[`goal::goal_blocker`](../tests/cli/goal.rs). Both controllers reject
blocking on calls one and three. Calls two and four finish those turns;
only then are reminders appended. Call five can block. Inspecting the
saved session sends nothing. Explicit resume starts the audit over but
keeps the 135 units already charged. At 270 units the second run exhausts
an exact budget instead of blocking; at 271 it blocks. Seven controls
challenge turn count, reset, exhaustion, reminders and billing. The two
text replies describe **different** obstacles: persistence of the same
real-world obstacle remains a model judgment, not an enforced condition.
The proof assumes correct grouping and normalized measured receipts, no
shell grant, no lost transport outcome and no interleaved storage failure.
The predictions exercise a particular schedule, not general Rust refinement.

### Missing usage inside a goal turn

A `get_goal` response and a subsequent answer can share a logical turn, but
both incur ledger entries. Consider 27 units followed by a completion with no
usage and a budget of 100. Passing just `some 27` to settlement allows
completion. Passing just `none` stops the goal but loses 27 units.
[UnknownWindow](Coder/System/UnknownWindow.lean) `single_iff`, `impossible`
and `Demo.counterexample` show why one optional amount cannot represent this
case. `commit` instead installs the paid prefix under the same pending key,
then settles the actual last receipt with its batch decision. This is an
explicit intermediate state, not a silent single-reply transition.

* [Physical](Coder/System/Physical.lean) rechecks activity, spending and the
  supplied enable signal before **each** send. `Valid` couples ledger balance
  to the outstanding obligation. `history`, `conserved` and `no_repost`
  order the sends and debits with at most one unpaid tail, using both the
  turn key and physical serial. A stop while owing a reply is refused; closing
  a ready window does not itself change a goal to paused. A matching callback
  models the normalized response, not its authenticity.
* [Posting](Coder/System/Posting.lean) `settle` derives legality from the
  dispatch log and a closing post. `missing` retains the paid prefix and
  retires the key. Under the valid active-goal and budget premises, every
  earlier reading must be present: a prior gap would already have stopped
  work. `Demo.path` includes stale and duplicate callbacks, overlapping
  requests and refusal before admission. `Demo.capped` denies the second
  request at equality even after a successful tool reply.
* [MultiWindow](Coder/System/MultiWindow.lean) composes command, ordinary
  usage and proposed turn histories. `ledger`, `until_start` and `replay`
  cover the session ledger, stopped intervals and retired keys. A refused
  proposal is **not** an unbilled real attempt. `Demo.segmentation` shows that
  legal packets alone do not determine where a turn ends.
* [SettledTurns](Coder/System/SettledTurns.lean) retains the input and outcome
  of every physical attempt. `project_turn` derives the accepted job from a
  dispatch and an execution ending in a matching post that closes the turn;
  `no_short` excludes an intermediate tool reply that leaves the goal active.
  `history` proves validity, unique retired turn keys, exact ordered session
  debits and independent usage and price completeness over arbitrary such
  schedules. `Witness.schedule` reaches usage limitation and a denied dispatch.
  The opening estimate flag is supplied per segment. Sticky bill completeness
  is proved across turns; continuity of the separate estimate flag across
  turns is exercised in the replay, not required by `Schedule`.

[WindowReplay](Coder/System/WindowReplay.lean) predicts `goalWindowUnknown`.
[The CLI fixture](../tests/cli/goal.rs) `goal::goal_window_unknown` samples
saved metadata at the next held POST or exit and checks journal order, IDs,
previews, reminders and wire inputs. Both Full controllers, with/without a
100-unit budget, measured/absent second usage and completion/progress give
16 histories. With a budget the missing reading leaves 27 and stops even on
completion. Without a budget or cost cap, progress can reach a third measured
reply: the subtotal becomes 60 units and five cents, **not** a known total.
The fully measured comparison reaches 91 and seven cents. Ten mutations
challenge missing evidence, early completion, extra or missing requests,
dropped charges, cache accounting and restored certainty.

Scope: serialized command boundaries, successful local persistence, normalized
nonstreaming replies, supplied provider charges and nonsaturating arithmetic.
No general HTTP retry grouping, provider truth, durable intermediate image,
concurrent edits, transport abandonment or implementation-wide refinement.

### Automatic summary during a live goal

The reminder is not an authorization. In the 124-unit fixture the first reply
uses 27 units, so the reminder says **97 remaining**. Automatic compaction
then consumes 96. The next main request sees the original reminder but the
ledger admits it with **one** unit left. Its 34-unit completion reply takes
the goal to 157 and the budget stop takes precedence. At a budget of 300 the
same sequence completes.

| Budget | Main / summary POSTs | Final goal | Native | Borrowed Sigil |
|---|---|---|---|---|
| 123 | 1 / 1 | budget limited, 123 | stops before preparing | prepares, then rejects changed grant |
| 124 | 2 / 1 | budget limited, 157 | second reply charged | second reply charged |
| 300 | 2 / 1 | complete, 157 | second reply charged | second reply charged |

At equality, Sigil logs a second `model_call` preparation and exits with
`LoopbackFailure` (`Sigil session grant changed`); native stops cleanly.
**Neither sends a third POST.** Do not count preparation records as wire
calls or erase the different exits when comparing controllers.
[SummaryGuard](Coder/System/SummaryGuard.lean) `transport` and `after_budget`
prove the common dispatch decision and distinct observations under a held
goal offer and otherwise stable grants. They do not establish unrestricted
equivalence of the two implementations.

* [SummaryCut](Coder/System/SummaryCut.lean) separates text usability, token
  evidence and price. Unsent and rejected outcomes leave the ledger alone;
  uncertainty records one unknown call. A measured part uses the original
  active goal without issuing a new turn or executing an update. A paused
  goal is not charged. `outstanding` composes repair **before** parking;
  `reopened` is idempotent on the repaired disk, not on an old pending image.
  `Demo.pending_conflict` shows why an outstanding main request cannot be
  treated as a settled boundary. `Demo.duplicate` shows why calling `post`
  twice is not a deduplication protocol.
* [SummarySequence](Coder/System/SummarySequence.lean) `history` inducts over
  scheduled command/turn spans, admitted parts and preflight refusals. The
  joint invariant preserves the exact ordered ledger, goal/other partition
  and retirement of earlier keys. `unknown` keeps spending unknown and
  capped requests denied even after later successful replies.
* [SummaryBatch](Coder/System/SummaryBatch.lean) `splice` requires a suffix
  valid on the **charged** state. Each part rechecks spending and activity.
  Refusal discards only unattempted work; unusable text retains its charge.
  `exhausted` excludes another part or main request even after usable text.
  [ActiveReplay](Coder/System/ActiveReplay.lean) `Witness.witness` constructs
  a physical send and matching post, exact exhaustion, two refusals and a
  positive dispatch control. Local prices use `Pricing.call`; quotes only
  raise the spending floor, not the reported subtotal.

`goal::goal_summary_active` runs six fresh Full sessions against a loopback
provider. It holds the summary request to inspect the saved submission ID,
prompt hash and original transcript, checks the archive and retained reminder,
and compares distinct billing IDs, journal order, tool grants and exit status.
`goalSummaryActive` compares 45 numeric fields per history. Thirteen controls
change the ledger, boundary, dispatch, preparation or result independently.
These are one-part observations. The induction assumes serialized fresh
terminal outcomes, normalized non-overflowing units and successful storage;
control, space and plan checks are inputs. It does not establish arbitrary
transport grouping, summary truth, crash atomicity or live ID freshness.

### Why not recover goal units from the session counters?

Two legal histories can have the **same six-call ledger**. On both, input
minus cache reads plus output gives 83. But an invalid split leaves partial
counters without a countable goal amount. In one history the counted units
are 39 retired, 12 ordinary and 7 current (58 total); in the other they are
27 retired, 12 ordinary and 32 current (71 total). The active goal needs
its own durable counter. See [UnitHistory](Coder/System/UnitHistory.lean)
`Witness.contrast` for the reachable pair, not just two fabricated ledgers.

`UnitHistory.history` follows the accepted receipts of any legal modeled
history. Current, retired and ordinary units together increase by the sum
of the countable amounts even when the initial ledger is incomplete. No
amount means no increment, not evidence of zero use. `difference` isolates
the residual counters that prevent reconstruction from a raw total.
[RecoveryUnits](Coder/System/RecoveryUnits.lean) `splice` starts the suffix
at recovery, including any pending summary. The same ordered receipts drive
units, call count, completeness and spending. It also preserves the estimate
across an unchanged objective and rejects callbacks for closed reservations.
This is a logical checkpoint, not a claim about torn storage or integer
overflow in a concrete implementation.

### Why can equal goal totals have different cache evidence?

A local summary reports 200 input tokens, including 10 short writes, and 16
output tokens. Its provider quote is $0.03. After a bare 429, the retry
keeps the original submission ID. Only the successful reply posts a charge.
The wire trace is already on turn two, but the summary debit belongs to
turn one. The next main answer, if admitted, is the second turn's debit.

| Read evidence | Summary charge | Goal after summary | After a measured completion |
|---|---|---|---|
| Explicit zero | $0.0258 at the configured rates | 243 | 277, measured |
| Omitted | $0.03 quote | 243, estimated | 277, still estimated |
| 191 reads plus 10 writes exceeds 200 | $0.03 quote | 27, usage limited | No completion request |

The first reply contributes 27 units. The two valid summaries add 216 each:
short writes are already in input. The final reply adds 34. For both valid
histories, protected spending reaches **$0.09**. At a budget of 277, the
goal is budget limited even when that reply requests completion. At 278,
it completes. A subtotal alone cannot identify the source of the price;
even the correct token total cannot identify the estimate.

* [QuotedPart](Coder/System/QuotedPart.lean) derives the receipt from
  the shared cache meter and a supplied quote. `invalid` keeps the charge
  but excludes a main dispatch, including after Sigil preparation.
* [SummarySignal](Coder/System/SummarySignal.lean) `joined` composes a
  permitted retry prefix with the first terminal report and the reservation
  owner. Later packets cannot replace it. [EstimatedTrail](Coder/System/EstimatedTrail.lean)
  `history` and `resume` reconstruct the estimate from physical deliveries
  and accepted parts across legal histories, rather than supplying a new
  flag on each turn. [MixedReach](Coder/System/MixedReach.lean) `bound`,
  `completion` and `refusal` start at initialization, including the opening
  dispatch, and check both sides of the continuation boundary.
* [EstimateRestart](Coder/System/EstimateRestart.lean) `joined` proves a
  separate restart result. Restore parks the goal; an explicit resume can
  use a new tariff without repricing the closed summary. `only_replace`
  identifies a committed replacement if a surviving objective loses its
  estimate. `Witness.insufficient` shows why a checkpoint omitting that
  field is insufficient even with the summary archive intact.

[MixedReplay](Coder/System/MixedReplay.lean) predicts `goalSummaryMixed`.
`goal::goal_summary_mixed` checks ten native and Sigil histories, including
both pending attempts and a separate process inspecting the saved goal.
The comparison covers 48 snapshots of 36 fields. Its 42 controls include
moving the debit to the retry's trace turn, losing the estimate on reopen
and sending after a malformed split. The replay uses a single configured
model and one summary part, not the separate tariff-change theorem. The
proofs assume normalized counters, supplied rates, serialized delivery and
successful logical saves; they do not verify provider invoices, torn writes
or arbitrary WebSocket failures.

### Can a stopped summary resume under a spending limit?

A paused goal has used 27 units on the saved model. On a temporary model,
the first of two summary parts returns usable text. What happens next
depends on two different questions: can we count the tokens, and can we
bound spending? The amount tested against a cap includes protected price
differences, not just the displayed subtotal.

| First part | Goal | Recorded subtotal | Protected total | Next request |
|---|---|---|---|---|
| 10 input, 8 reads, 2 writes, 7 output | 36 | $0.00798 | $0.03 | Second part |
| Same, but 3 writes overlap reads | 27, estimated | $0.0254 | $0.03 | No second part; explicit restart denied at $0.028, allowed at $0.04 |
| No usage | 27, estimated | $0.0054 | Unknown | No second part; explicit restart denied at $0.04, allowed uncapped |

Both stopped histories have **a receipt**, not an interrupted intent. The
unpriced one retains its known subtotal, not a zero-price measurement.
The allowed restarts return to the saved model; their last replies add 17
units without clearing the estimate. The uninterrupted histories add five
units on part two and three more on the temporary model's completion.
All four end at 44. With budget 44 the completion reply exhausts the
budget; with budget 45 the uninterrupted goal completes. A later restart
must not produce another request in either state.

[PartLimit](Coder/System/PartLimit.lean) `usage_stop` proves the stop,
settlement and restart test together for any valid pending budgeted part
with a usable reply but unusable units. [PartReach](Coder/System/PartReach.lean)
`schedule` derives legal physical sends from initialization, including
the capped return. [PartWitness](Coder/System/PartWitness.lean) `effects`,
`exactBills` and `settled` relate the ordered receipts to the lifetime
fold, turn keys, goal version, terminal status and estimate. The model
uses supplied quotas and rates; it does not prove the chunking algorithm.

[ResumeParts](Coder/System/ResumeParts.lean) predicts `goalResumeParts`.
`goal::goal_resume_summary_parts` compares five cuts in each of eight
native and reviewed Sigil schedules. The 42 controls include losing the
second receipt, charging a refused restart, using the temporary model on
return and turning a missing price into a known total. These are local
same-provider runs with no concurrent edit, not cross-provider recovery.

### Interrupted automatic summary and capped restart

[SummaryIntent](Coder/System/SummaryIntent.lean) joins the spending gate,
settled turn histories and recovery. A submission freezes the owner and
records the **billing ID, time, prompt and request**. Only a matching ID
can settle that slot. A prompt match is not a billing identity: it suppresses
automatic retries of uncertain work, not fresh attempts after known rejection.

* `reservation` derives admission from the state at a particular prefix.
  `history` and `partial_run` preserve the ordered list of complete intents:
  the inherited slot plus accepted starts equals new closures plus the final
  slot. `rows_exact` and `accounting` relate the billed subsequence to the
  session ledger, including unusable responses. Rejection consumes the ID
  without charging. A busy owner refuses a **proposal**, not a performed effect.
* `durable` and `recovery_cut` join a persisted submission to the original
  goal. With no durable answer, one unknown charge precedes parking. A second
  recovery is inert. `after_commit` instead keeps the existing settlement.
  `crash_sticky`, `duplicate` and `suppress` protect the missing price, prompt
  marker and closed IDs after arbitrary legal suffixes.
* [IntentReplay](Coder/System/IntentReplay.lean) `capped_resume` follows that
  denial through the command interpreter. Even after intervening work a
  capped resume cannot change the state. With a free slot and an existing
  objective it fails preflight. `cap_matters` contrasts an uncapped model
  restart: the unbudgeted goal becomes active, still at 27 units and with
  unknown lifetime cost. This witness does not promise a later dispatch.

`goal::goal_summary_interrupted` starts real Full goals, not seeded metadata.
After a progress reply reports 20,000 microdollars, the test kills the process
while the loopback server holds the automatic summary POST. It checks the
submission hash and saved ID, the recovered timestamp, unchanged transcript,
ordered journal and absence of a new request on two inspections and a $100
capped resume. In both controllers the goal retains 27 units, now estimated:
`usage_limited` if budgeted and `paused` otherwise. The subtotal survives;
the lifetime total is unknown. `goalSummaryInterrupted` compares four
40-field histories. Twelve controls challenge the charge, status, ordered
observations, suppression and restart decision.

The model assumes one serialized owner, faithful associations, fresh IDs,
logical persistence and recovery before new work. The full list of closed
IDs is proof history, not a Rust callback table. These tests do not establish
UUID uniqueness, authentication, atomic writes, arbitrary transport races,
manual retry policy or protection against rollback.

### Interactive replacement and spending

[Confirmation](Coder/System/Confirmation.lean) starts the two-row selector
at Keep. For an unfinished goal, `requires_both` needs Enter on Replace
and admission against the **existing** ledger. `denied` leaves the joint
state untouched if either is absent. `goal::goal_confirmation` compares
12 terminal checkpoints: both controllers, two caps, Keep after navigating,
Escape on Replace, and affirmative replacement. Only the last choice with
room left launches. The held POST shows a new 55-unit budget, zero goal
usage and the prior one-cent charge. Six controls challenge selection,
escape, retained cost, positive launch, cap enforcement and prior usage.
The proof does not provide durable consent, session refresh or concurrency
control. The dialog shows the old goal summary, not a saved replacement ID.

## Restarting under a different model

[GoalResume](Coder/System/GoalResume.lean) separates run-local visit serials from lifetime model calls. `preserve` proves that one explicit resume either leaves the saved goal and ledger unchanged or authorizes a send, appends one model entry, and settles the admitted reply. `history` composes those steps: prior model entries remain a prefix, usage and protected spending never decrease, and the goal and session totals stay balanced. `stale` requires a distinct run key: an old reply cannot consume the pending visit, and the matching reply cannot be applied twice. This is a model assumption about identity, not evidence that a Rust callback carries such a key.

`goal::goal_resume_model` pauses after 27 units and a one-cent charge, reopens with another local model, then checks the remaining budget on the wire. At a two-cent cap, the next two-cent reply can bring spending to three cents: the cap governs admission, not final cost. A 55-unit budget permits completion; 54 units makes the same completion budget-limited. A one-cent cap denies the second request. `goalResumeModel.json` records engine, budget, cap in cents, saved and final goal units, calls, subtotal in cents, status (0 paused, 1 complete, 2 budget-limited), and journal model IDs in order. Scope: one normalized reply per admitted resume, same provider, no unrelated charges, no storage failure. Prices are supplied, not inferred from the model name.

### Pending model charges across a settings change

[Billing basis](Coder/System/Basis.lean) composes one unpaid tool checkpoint, a change of current settings, recovery and a fresh authorized charge. A **basis** is a snapshot of the model and pricing settings. It is not the billing ID. `compatible` supplies the consumer's `Ready` predicate from a fresh stamp, a coherent paid prefix and usable counts. For a matching generation `selected` uses the saved basis, while `legacy` must use the current one if the snapshot is missing. `return_scope` restores the current settings even when accounting returns an error. It does not undo a committed charge.

`Within` allows the original image, one committed debit awaiting merge, or the merged state. `at_most_once` covers finite schedules of errors before or after commit and successful opens. An ID already at the tail skips charging, even if the offered timestamp has changed; a stale generation skips accounting. `latest` allows settings to change again across retries **when the snapshot exists**. `image_bridge` relates the normalized debit to the six recovery cuts for a matching goal source. The paid rows are proof history, not a claim that the Rust journal retains every tariff field.

[The replay](Coder/System/BasisReplay.lean) and [the native print fixture](../tests/cli/pairs.rs) compare eight local Responses histories. The fixture stops a CLI after a gated Bash command has entered, checks the actual checkpoint, then edits the saved settings offline. Only the legacy controls remove the billing object. Two no-request opens occur either before the follow-up or after it. The follow-up POST is held to check that the original debit has posted but the next one has not. Stage order, raw stamp continuity, transcript and usage order matter, not just the final dollar total.

| First request: 10,000 input including 1,000 ordinary writes, 1,000 output | Saved rates | Legacy: current rates |
|---|---:|---:|
| 5,000 measured reads | $0.092 | $0.172 |
| Zero measured reads | $0.132 | $0.247 |
| Reads missing | $0.132 estimate | $0.247 estimate |

The next request adds $0.0334 in all cases (2,000 input including 800 reads and 200 ordinary writes, 100 output). `Pricing.estimate` prices the selected tier. The missing-read case keeps 10,000 input tokens without read telemetry even after a measured follow-up. `ProviderCache.total` stays unknown there. These estimates are not invoices. Both write durations and quote protection have separate model checks; this fixture has no extended writes or provider quote.

The 34 fields in each `pendingBillingBasis` row encode case, basis, read class, schedule, stage; wire and journal counts, pending presence, stamp order and outstanding receipt; saved and active model labels, cumulative counters, missing denominator, knowledge bits and cost; then the latest usage's two model labels, measured bit, counters and cost. Costs are integer microdollars. Assumptions include trustworthy normalized usage and prices, an intact matching image, fresh follow-up ID, one writer, and successful recovery writes. The test changes settings while stopped, not via a live switch. The command entry marker is already an effect; no claim about orphan processes, arbitrary shell effects, torn metadata, or failed storage operations follows.

### Unknown charges across recovery and resume

[Handoff](Coder/System/Handoff.lean) proves that recovery of one reserved update supplies the saved-state invariant required by `GoalResume.history`, given a reachable pending request and a matching earlier journal length. `capped_after_recovery` proves that a missing charge keeps total spending unknown after any finite sequence of explicit restarts. Even a later priced reply cannot authorize another capped request.

`agent::tool_cut::goal::goal_handoff` interrupts both controllers at reservation and after saving the tool result. It reopens, attempts a capped resume, explicitly resumes without a cap for one two-cent reply, then tries the cap again. `goalHandoff.json` records controller and cut, followed by four snapshots of calls, goal units, journal entries, lifetime cost-known bit and subtotal in cents. The test checks the original stamp and timestamp locally. It does not establish recovery from torn writes, simultaneous writers or arbitrary provider retries.

### Disjoint restart histories

[RestartIsolation](Coder/System/RestartIsolation.lean) composes `GoalResume.handoff` with `interleave`. `project` retains the order and multiplicity of attempts for each session, including denials. Equal local starts and local attempt lists give equal local saved states regardless of peer traffic (`noninterference`). From any reachable prefix, `suffix` preserves journal prefixes, goal validity, token balance and nondecreasing protected spending. A changed peer state requires a permitted send whose logical key the first owner cannot post (`two_owners`). `capped_denial` proves that after an unpriced recovery a capped attempt leaves **all** owners unchanged. This is not blanket denial: the witness admits priced work for a separate peer with the same run and visit serial.

[The local process test](../src/agent/tool_cut/goal.rs) exercises native and Sigil separately. A loses the process after recording a tool result but before posting an unpriced reply; B loses it after committing a one-cent pause but before journaling. Both reopen. Attempts are A capped, B capped, A uncapped, B capped, A capped. Admitted replies report two cents and pause. `restartIsolation.json` records the engine, then paired A/B snapshots after reopening and after every attempt, including unchanged snapshots. Each snapshot contains calls, goal units, usage records, lifetime price-known flag and subtotal in cents. Rust checks session headers, billing IDs, timestamps, no peer traffic and byte-identical peer metadata and journal. Raw identifiers stay local.

Scope: separate roots and single writers, ordered attempts, atomic successful restart steps with matching replies. This does not prove a lock protocol, shared-provider isolation, same-root concurrency, replay protection in the network layer or safety of crashes inside those later attempts.

## Provider quotes and admission

[Session.quote_blocks](Coder/System/Replay.lean) proves that a successful post reaching the cap by provider quote closes both request paths. The local estimate and the quote are alternatives, not additive charges. `protected_floor` bounds the increase in subtotal plus extra protection by **at least** the larger amount. [GoalQuote](Coder/System/GoalQuote.lean) uses `Pricing.call` with one rate tier, measured reads, short and extended writes and output. The first reply costs $0.0058 locally and consumes 27 goal units in every case. At a $0.04 cap, a $0.03 quote permits another request; $0.04 and $0.05 do not. The model checks admission, not the host's subsequent conversion of a denied active goal to usage-limited, which the Rust test asserts separately.

`goal::goal_quote_boundary` records `goalQuoteBoundary.json`: engine, quote, first estimate, sends, saved calls, goal units, final subtotal, extra protection and completion bit. Money in this receipt is in microdollars; the ledger uses nanodollars. This is a final-response fixture, not a proof of floating-point conversion or physical retry billing.

### When the price of output changes the decision

Keeping a 513-token request with 384 measured reads costs less **for input**
than resetting to 512 cold tokens: 3,348 versus 5,120 microdollars. But
only the longer request crosses the tariff threshold. With 100 output
tokens per request, changing its output rate alone can reverse the decision.
[TierCrossing](Coder/TierCrossing.lean) prices the first request and fully
warm later calls separately. Here are sums in microdollars over the same
three possible counts of later calls (0, 1 and 7):

| Long output rate | Keep | Reset | Sum of positive reset losses | Reset wins, weights 0 / 1 |
|---:|---:|---:|---:|---|
| 40 | 62,252 | 63,456 | 3,030 | no / no |
| 60 | 84,252 | 63,456 | 0 | yes / yes |

`reversal` checks both decisions. `horizons` separates this sampled comparison
from the native economic policy: that policy uses only seven later calls and
resets in **both** cases. Fully warm later calls are a forecast, not a cache
guarantee. `usage::checkpoint_tests::tier_crossing` records `tierCrossing.json`:
six samples and four paired decisions (94 fields, money in picodollars).
The split samples use 20 short and 5 extended writes. At 511, 512 and 513
input tokens the respective charges are 1,824, 1,834 and 3,648 microdollars.
No live catalog or general floating-point equivalence is assumed.

[Accounting](Coder/Accounting.lean) rejects impossible write durations before
adding cached tokens. Missing rates instead preserve valid measured counts.
A missing read count and measured zero can yield the same ledger cost but
only the latter supports a measured projection. `switchPrices.json` checks
this distinction at a configured route change. It compares two cumulative
costs, the final admission bit and both journal usage rows: each has one
output token at zero price and no measured reads. `migration_agrees` proves
why an input-only subtotal happened to agree; it cannot justify discarding
those fields. `VerifyUsage` separately checks every supplied numeric row via
`ProviderCache.checked`; two wrong prices that cancel must still fail. The
adapter does not independently choose the catalog rates.

### What if the catalog omits the 12-hour write price?

A 12-hour write **replaces** one short write. It does not add a second
write. [Pricing](../src/usage/pricing.rs) defaults the extended rate to
twice the short rate. An explicit rate wins, even when cheaper. This was
invisible in the goal summary and rewind runs because neither had a long
write. [WriteDefaults](Coder/WriteDefaults.lean) reuses those same tariffs:

| Catalog | Short → default extended (µUSD) | All short | One extended | One at explicit 17 |
|---|---:|---:|---:|---:|
| Goal summary, per token | 200 → 400 | 1,640 | 1,840 | 1,457 |
| Snapshot rewind, per million | 12 → 24 | 144 | 156 | 149 |

Totals are microdollars for 11 input (four plain, four measured reads,
three writes) and two output. `difference` proves that changing only the
extended rate changes the bill by the rate difference times the extended
count, for every valid split. `usage::checkpoint_tests::default_write_rates`
records `writeDefaults.json` (16 rows, amounts in picodollars). Four extended
writes out of three must fail **before** pricing. `Accounting.impossible_hit`
likewise prevents a fixed test tariff from crediting more reads than input.
The ten settled footer widths and permission combinations now read both the
cache ratio and cost from `SessionEconomics.footerState`. The approximate
label in the separate width-only test is supplied text, not a price claim.

## Summary retries and recovery

[SummaryAttempts](Coder/System/SummaryAttempts.lean) starts **after** [the session](../src/session/billing.rs) saves one automatic compaction intent. Physical transport invocations have consecutive ordinals under the same billing ID, timestamp and prompt fingerprint. A retry needs both transport advice and a safe billing classification (`unsent` or `rejected`) plus room in the supplied retry budget. [The transport](../src/transport.rs) applies this extra ambiguity check to summaries, **not** to every ordinary request.

- `first_billable` quantifies over any allowed retry prefix and any later replies. The first possibly billed response ends the submission even with spare retries. A reported charge on an error is not a rejection. `overshoot` distinguishes permission to start from the price of a reply already in flight.
- `normalize`, `once` and `repeated` join that decision to the metadata debit, journal append, receipt clearance and any positive number of successful reopens. A surviving intent without a debit becomes one **unknown** charge, even if no wire response survived. Recovery does not reconstruct a lost price. With committed metadata it preserves the recorded amount and prior knowledge state. A summary adds no main turn or replacement context measurement.
- `suppress` rules out an automatic batch containing the unresolved prompt regardless of the cap. A configured cap independently blocks unknown spending. The model takes supplied ledger amounts, not token prices; `reads` is a counter delta, not proof that absent cache telemetry measured zero.

[The process test](../tests/cli/compaction.rs) `compaction::summary_attempt_identity` observes local Responses requests. A 429 is followed by a 400 with usage, a 503 with retry room, process termination while awaiting the second reply, or a successful summary. It checks identical request bodies and persisted intent, the journal ID, timestamp and model, and no extra request across two restarts. `summaryAttempts.json` contains case, stable intent bit and pre-debit call count, then three snapshots (interruption or return, first reopen, second reopen). Snapshot: outstanding intent, matching last ID, journal postings, total calls, summary calls, known-cost bit, recorded subtotal in cents, matching suppression marker and cumulative cached reads. No raw identifiers or prompts are exported.

This L3 interaction assumes a fresh stamp, single writer, atomic metadata, reliable recovery I/O and normalized response evidence. L4 histories are finite observations. It does not prove transport advice, admission before reservation, complete stream accounting, manual retry, ordinary call retries, cross-writer deduplication or Rust refinement.

### Goal status during summary recovery

[SummaryGoal](Coder/System/SummaryGoal.lean) joins one outstanding summary intent to [the saved objective](../src/goal.rs). [Session opening](../src/session.rs) recovers billing **before** parking the goal. `reconcile` proves that unknown usage preserves the recorded token count, objective and budget. An active goal with budget remaining becomes usage-limited; exhaustion takes priority. An active uncapped goal is parked. Both record incomplete usage. An already inactive goal and its estimate flag stay unchanged. `repeated_open` rules out any further change on successful reopens.

`compaction::summary_goal_recovery` kills a real summary request, then **seeds** one of three saved goals at that boundary. This is a recovery-state test, not evidence that each state arose through foreground execution. `summaryGoalRecovery.json` contains case (active capped, paused capped, active uncapped), followed by two reopen snapshots: status (0 paused, 1 usage-limited), used units, estimate flag, total calls, summary calls, cost-known bit and usage postings. The test separately checks stamp, timestamp, unchanged transcript and elapsed time, and no further requests. It excludes pending tool work, forks and failing recovery writes.

## Checked attempts and recovery prefixes

[Attempts](Coder/System/Attempts.lean) checks permission in the **pre-state** and records every proposal, its verdict, and the before and after states. Rejection is a decision not to dispatch, not an external failure or proof of rollback. The logged state at each cut is the next observation’s input. `prefixes` retains rejection order and multiplicity; `progress` counts only accepted productive events. In `witnesses` a repeated enqueue is an accepted stutter while the duplicate post is a rejected stutter. Comparing only final states would lose this distinction.

[Slice](Coder/System/Slice.lean) connects that executable trace to a submitted foreground session, loss of one reserved reply, and repeated recovery. `safe_slice` proves initialization and each step; `prefixes` supplies a valid intermediate state and permission for the next observed action. `realize` embeds the executable verdict log. `handoff` works for any checked live prefix ending in a pending visit. Recovery settles one charge, preserves the token balance and cannot reenable autonomous sends. A completed live goal can still log refusals; `closed` only describes the stopped recovery phase. [Challenges](Coder/System/Challenges.lean) checks that validity characterizes reachability, an admissible configuration is necessary for a nonempty model, a foreign visit cannot recover, and no stopped suffix changes the ledger. A fabricated stopped state cannot substitute for the reachability premise. Controller progress embeds into the slice; the converse does not follow after erasing delivery milestones.

### What must survive a crash

`Challenges.disk_alone` is a counterexample to recovery from the `Disk` projection alone. Two pending replies with identical projection, run, stamp, visit and journal prefix can report 7 or 8 output tokens and recover to 27 or 28 goal units. The whole down state includes a job. [Image](Coder/System/Image.lean) shows how to replace that live job for recovery: `load` reads the disk, configuration and pending stamp, generation and usage normalized on the saved billing basis. It needs neither the volatile completion request nor a cut identifier. `sufficient` and `recover` cover every modeled cut and every reachable recovery edge. After a generation mismatch no new posting or merge is possible, and a settled state is stable even if a different pending record is supplied. The proof presupposes the correct normalized record at first recovery. It does not authenticate provider reports, prove the JSON decoder, or establish atomic writes.

[The Rust harness](../src/agent/tool_cut/goal.rs) changes only the provider’s output count in each pair. At Reserved even the placeholder tails match. Recorded has a completion preview but no debit; Debited already has the completion and a receipt. Both controllers reopen each session twice without new POSTs. The test checks the original user prefix, restored tail, immutable journal prefix, billing basis, stamp, timestamp, charge and journal order. [ImageReplay](Coder/System/ImageReplay.lean) predicts `pendingImage.json`: controller, cut, equal-generation/equal-basis/distinct-stamp bits, input/read/write/output and tool counts; then snapshots before and after both reopens. Each snapshot records calls, output, goal units, status, matching stamp, outstanding receipt, usage count and output, recovery count, pending flag and generation delta. Identifiers stay local. The equal basis is fixed by the fixture, not a tariff theorem.

### Explicit receipt reservation

[Reservation](Coder/System/Reservation.lean) adds an observable reservation before either live settlement or a crash. `forward` preserves the entire trace in `Slice` augmented by a one-slot monitor. `prior_reserve` and `prior_settle` require the same visit, normalized receipt, stamp and journal base at the earlier reservation. Only rejected substitutions can intervene. `no_bypass` rules out posting directly. The crash path reads the record captured at reservation, and `same_debit` relates its usage to the live path. A recorded preview can still differ from a committed completion.

The witnesses reject a 28-unit replacement for a reserved 27-unit reply under the same stamp, and a change to the volatile goal update even when the persisted usage image is identical. This is a model guarantee after reservation, not proof of provider authenticity, stamp uniqueness across writers or OS persistence. The Rust `pendingImage` runs compare distinct valid reservations, not an attempted tamper.

### Ordinary progress before a reserved completion

**Why two proofs are needed.** `Reservation.ordinary_boundary` shows that an ordinary accepted post can belong to `Slice` without being a direct step of `Reservation`. The one-slot monitor models *logical* capture on every reply, not a file on every reply. `Reservation.reused_origin` also constructs two fresh visits using the same stamp and transcript basis. The per-job `Durable` property holds with two model calls but just one transcript reply. This counterexample is to a stronger modeling claim, not evidence of a Rust identifier collision.

[Selective](Coder/System/Selective.lean) checks decoded reply shape separately from the goal update. Visible final text posts progress without a tool checkpoint. A single validated `update_goal(complete)` requires a matching reservation. A stale visit fails the session check. A wrong shape or changed binding can fail the local check even when a post alone would succeed; these refusals are visible but leave the session unchanged. `prior_reserve` requires an earlier matching slot before live settlement or loss. `Demo.path`, `live` and `recovered` exercise both outcomes and a forbidden direct completion, old stamp, changed base and duplicate post.

[Lineage](Coder/System/Lineage.lean) threads an ordered book of fully settled calls through that machine. `continuation` takes a successful delivery window on **the same** settled prefix and derives the next authorized send. `safe` and `prefixes` preserve the accounting fold, unique stamp order and permissions before each effect. For pending work, `reconstruct` computes the next basis from the submitted generation: each earlier text reply saved once, then its reminder saved once. `stale` rejects either a reused stamp or a wrong basis. This assumes one stable writer, an injective allocator and no intervening saves; it does not equate generation, visit serial and billing ID.

`interrupted` distinguishes the merged prefix, metadata debit and usage journal. A still-present receipt may **already** be logged. For the specific second loss after an unlogged debit, `repairLoss` publishes the missing entry, clears the receipt and leaves the session, pending image and transcript unchanged. `repaired` proves equality of the eventual load. No crash before tool reservation, torn write, concurrent writer, malformed image, arbitrary retry, tool relaunch or provider authenticity guarantee is inferred.

[Mixed](Coder/System/Mixed.lean) predicts `mixedRecovery` independently of [the Rust crash fixture](../src/agent/tool_cut/goal/mixed.rs). Each controller uses a three-turn limit, a 100-unit goal, and two replies: 100 input − 80 reads + 7 output = 27, then 28 with 8 output. Five write tokens are already included in input. A second-reply reservation or result-checkpoint loss parks the recovered goal at 55; after the metadata debit it remains complete. Both paths preserve **two** charges and require no extra POST.

The 32 snapshots cover both held requests, three initial cuts, an interrupted repair after debit, and two clean reopens. Each row records controller, initial cut, stage, POST count, transcript length and shared prefix, pair image, tool and model counts, output, goal units and status, last and outstanding billing IDs, distinctness, generation match, pending presence, request and reminder entries, ordered usage IDs, tool starts and ends, recoveries and session opens. IDs are first-seen ordinals; `12` means first then second. Rust separately checks raw prefix, identity and file continuity. The replay is finite; the accounting proof uses normalized observations, not a proof of the JSON or filesystem implementation.

### Frames and live settlement for the first slice

Start **after** a fresh goal submission. The run, workspace, objective version, writer and goal-only permission are fixed inputs; no graph, prompt or response can change them in this slice. `Session.key` names a logical dispatch, not an HTTP attempt, interpreter visit, billing stamp or filesystem identity. A pending request survives queue and cancellation notices. A rejected proposal is not a transport failure; a process loss is modeled only after the singleton tool reservation or at the named repair boundary. No claim about lost text replies or competing writers follows.

[Footprint](Coder/System/Footprint.lean) partitions the selective phase into 18 fields. `separates` proves equality on the fields determines the phase. `local_step` gives participant equations and a frame for every other field. `replay` proves the read lists sufficient: for fixed inputs and the same proposed action, another state with those reads can take the step with identical written values. Copying an unchanged value does not count as a read. This is not a list of physical Rust memory accesses or a proof that arbitrary replacements preserve validity.

| Action | What can change |
|---|---|
| Send | Tickets, pending, goal turn, consumed view |
| Enqueue / cancel | Only its own latch; a repeat can stutter |
| Reject, deny shape or substitution | Nothing; verdict stays visible |
| Direct text / held settlement | Bill, pending, goal, estimate, view; held settlement also releases mode, slot and image |
| Reserve | Mode, slot and captured image, no charge |
| Crash | Transfer to disk and cut identity; debit fields only past the commit point |
| Recover | Repair billing, merge and park; no fresh ticket or cleared input latch |
| Interrupted repair | Cut and billing only; no new settled entry |

[LineageFrame](Coder/System/LineageFrame.lean) adds the settled prefix to this contract. `local_step` proves an exact zero-or-one append, `trace` frames untouched projections across arbitrary prefixes, and `replay` checks reads including participation of the prior book. The archived origin is proof state, **not** input to `Image.load`. Use `Lineage.safe` for validity and pre-effect permission on reachable states. Six isolated hidden-write challenges to the physical frame failed, including clearing a queued or cancelled latch at settlement. `Footprint.simultaneous` reaches both latches with two charged calls; accounting alone would miss that corruption.

[LineageOrder](Coder/System/LineageOrder.lean) locates a prior matching reservation in the **unfiltered** execution for every live tool settlement or crash. It exposes the prior book, fresh stamp, permission and remaining trace, including a possible loss during repair. Only rejected substitutions can intervene while held. `deny_safe` restricts the same machine to rejections and still proves safety; `deny_fails` proves it cannot execute the required successful trace. Acceptance needs the productive witness as well as safety.

[VisitSettlement](Coder/System/VisitSettlement.lean) joins the successful Full report to that same live machine. `joined` requires an admissible submission, first ticket, ordinary text and singleton completion classifications, a continuation route on the first posted state and a matching callback history. Visits 13 and 32 issue logical requests 1 and 2. Finish 18 posts directly; reserve 37 precedes tools 38 and finish 39. The projected history ends with a **model challenge** to send a third time. It is denied, not a third wire attempt. `witness` reaches completion at 54 units and rejects a text-only report. The earlier `VisitBridge.foreground` counts normalized calls; that lemma alone does not establish the first reply's shape.

`captures` checks every nested callback position and returned outcome code for case 4 of [the foreground replay](Coder/System/VisitReplay.lean). Native has no synthetic graph notifications. Peer and posted snapshots agree on both engines, including separate physical, accepted and billed attempt numbers. The [Rust observer](../src/agent/loopback/foreground.rs) and the full-row equality separately check the surrounding history. This narrow projection is not an erasure rule for failed callbacks, authentication of normalized replies, or a complete Rust refinement.

### Same-session writer handoff

[Lease](Coder/System/Lease.lean) serializes explicit restarts against **one** goal ledger. `busy` keeps a competing acquisition from changing the writer or ledger. `serial` projects every finite action history to the ordered commits of current owners. `no_late` excludes reuse after release, even by the same process; epochs are proof identities, not Rust counters. `after_recovery` carries unknown cost and capped denial through this projection. Admission can still decline a commit attempt. Coherent reload, stable path identity, exclusive OS locks, and successful persistence are premises. Abandonment is before submission, not a rollback of external effects.

[The two-terminal test](../tests/cli/goal.rs) holds B’s real POST while A tries to reclaim the session. It checks the lock inode, unchanged files and journal, and an editable restored draft. Release alone must not retry. After B pauses, A’s explicit retry sees 46 units remaining rather than 73. With a two-cent cap it instead sees a cost denial and the ledger remains at 54 units. Both controllers occupy both roles. [LeaseReplay](Coder/System/LeaseReplay.lean) predicts `leaseHandoff.json`: controller pair and tight-cap bit; seed ledger; remaining units, dispatch and usage counts, lock, busy, unchanged, released, restored and unsolicited bits; owner ledger; denial, retry room, request lock and POST count; final ledger and completion bit. Ledger fields are calls, goal units, cents, usage entries and Sigil exits. Rust independently checks byte equality, lock probes, input history and billing identity. These eight schedules are not a proof of arbitrary filesystem or UI races.

### From reservation to writer reacquisition

[Transfer](Coder/System/Transfer.lean) starts at a reachable **held** reservation with a matching prior journal length. `transfer` loads the pending image at any modeled cut, then permits an arbitrary sequence of competing lease actions. The recovered model history stays a prefix, and goal usage and protected spending cannot fall below the matching live posting. `capped` denies both native and Sigil tickets if the reserved charge was missing or the prior total plus the larger of charge and quote reached the cap. The witness actually posts an uncapped second reply: 54 units and a two-cent subtotal still do not imply complete lifetime pricing. This joins model contracts; the recovery and contention fixtures are separate observations, not a single Rust execution of the whole schedule.

[LockIdentity](Coder/System/LockIdentity.lean) refines [Lease](Coder/System/Lease.lean). `Valid` binds a logical writer key to the descriptor sample. Busy precedes metadata reads. With a free descriptor, missing paths, metadata errors and changed device or inode refuse authority. `after_idle` prevents old-key reuse through arbitrary suffixes, including successful reacquisition by the same process. Only the projection coalesces validation failures. OS lock lifetime is not modeled by the key.

In `goal::lock_identity` an idle terminal retains its open descriptor. A second regular file either replaces the lock in the same disposable directory or the lock stays intact. Both probes are free before submission. Replacement with the directory still present gives an error, **not** busy or session reset: no POST, journal change or debit. The control resumes with 73 units remaining, then completes at 54 used. [LockReplay](Coder/System/LockReplay.lean) predicts four rows in `lockIdentity.json`: controller, identity change, free and draft barriers; exit and three diagnostics; session and three file-preservation flags; added user rows, model rows and POSTs; remaining units, held and released probes, completion; final ledger as above. File identity, modification times, diagnostics, terminal restoration and the pre-submit barrier are Rust assertions or fixture conditions, not Lean filesystem semantics. Validation is sampled; the proof does not protect against a subsequent pathname swap, deletion/reset or distributed locking.

### Identity at idle resume

A title rename does not require a reload. `session.json` therefore isn't a
revision input. It also contains the local session ID and working directory.
The old fast path read the title without checking that pair. A regression on
`1da7f02` with only a changed ID reached the provider in native mode. Now
`Session::refresh` checks both fields before accepting the title, just as the
full reload checks the decoded record. Directory equality is Rust path equality,
not a guarantee about a symlink target or a comparison of directory contents.

[Refresh](Coder/System/Refresh.lean) proves `checked` on **both** successful
outcomes. `writer` locates the current holder's own successful check before a
commit; only inert actions such as busy attempts may intervene. `mismatch`
excludes commits by the failed terminal until it reloads, even across peer
activity. [Stale](Coder/System/Stale.lean) derives both comparisons from the
records. `resume` requires the matching pair, an admissible ledger and a goal
with room to restart; it keeps the refreshed objective, budget, usage and meter.
`obsolete` separately rejects a prior objective version's reply after a saved
edit and any subsequent modeled history. The version is not a file revision.

`goal::stale_goal_session` holds an idle draft, with or without another
terminal editing the objective. It changes neither field, only the ID, or only
the working directory under the original lock. Both controllers must refuse a
mismatch with the specific diagnostic, no POST, unchanged files and no debit.
The four admitted histories send the selected objective as user input (73 units
left), then a developer reminder (46 left), completing at 81 units, three calls
and six billed cents. `staleGoalSession` records 12 × 37 fields including
revision and identity changes, exit, file and journal effects, prompt roles,
offers and before/after ledgers. Raw identifiers and prompts stay local.
Assume stable samples, coherent cached state and successful other checks. This
does not prove that an arbitrary external rewrite is detected after validation.

### Foreground input and continuation

[Sample](Coder/System/Sample.lean) distinguishes visible screen lines from
pending text followed by a plain input channel. Repeated checks preserve the
ordered sequence, including duplicates; a screen withdrawal **before** sampling
can remove an inhibitor. `after_reply` joins an issued request, matching post,
ordered input changes and the host execution. A successful callback exists
exactly for an active settled goal, remaining tickets, no latched cancellation
or enqueue, an empty sampled queue and a permitted protected total. `callback`
requires finalization → delivery → fresh begin → ask, exactly once, and rules
out another send until settlement. This is not atomic with network I/O.

[Continuation](Coder/System/Continuation.lean) starts at submission. `joint`
selects a continuation in an arbitrary reachable chain; `extend` relates
intervening input to the no-input replay. The `Prefix`, `Issued` and `Frozen`
invariants track the sole user submission, fixed no-shell offers, objective,
remaining allowance, ordered bill and the stopped suffix. `keep_text` keeps
the same text in the editor or the ordinary handoff. A matching pending debit
can still post. [ForegroundInput](Coder/System/ForegroundInput.lean) separates
that case from abandoning a request **without** a reply. That exit parks the
goal, rejects late posts and adds no local charge; it says nothing about remote
cost. An accepted reply missing usage instead leaves an incomplete ledger entry.

* `control::channel_sample` checks five closed-channel histories: two probes,
  pending length, FIFO drain and EOF. No concurrent producer or TUI is inferred.
* `goal::foreground_input` uses six no-shell PTY histories across native and
  Sigil. Hold the first POST, then cancel, queue and answer, or queue and cancel.
  Cancellation restores any queued draft for editing. A separate user turn
  leaves the paused goal at 27 units but brings the session to 112 input,
  84 reads, 7 writes, 10 output and three supplied cents across two calls.
* The separate Bash-enabled `goal::pending_goal_input` also checks the exact
  developer meter between the first answer and queued user text. Its 100-token
  context is the input, not input plus output. The ordinary turn retains Bash,
  not the goal tools. Neither fixture proves revocation, arbitrary arrivals,
  mid-turn steering, attachments, upstream cancellation or transport fairness.

### Refreshing a held session after a peer reconnect

[Refresh](Coder/System/Refresh.lean) separates holding the descriptor from being ready to submit. Each terminal has its own cached ledger. `Valid` requires a ready owner's cache to match the current disk and the grant to match the holder. `latest` checks this before commit; `refused` blocks work on failure, and `until_reloaded` excludes that terminal’s commits through arbitrary peer activity before successful reload. Configuration repair forces reload even if a later revision looks unchanged. The `Current` fast path **assumes** cache coherence: the Rust metadata checks are not a comparison of all ledger bytes. This model covers a settled ledger, not writes performed by recovery inside `open_locked`.

[Protected](Coder/System/Protected.lean) carries a recovered reservation through any machine projecting to that lease, including silent steps. `sampled` exercises a paid reply, failed reacquisition, stale key and a fresh owner whose capped submission cannot post. [Reconnect](Coder/System/Reconnect.lean) composes both projections in `Refresh.charged`: even a ready, validated owner cannot make a capped posting when the prior price is missing or the protected total already reaches that cap. `rotation`, `redirected` and `retained_route` distinguish provider conversation rotation from direct service identity. In this profile a changed revision forces a reload check; a model-only reconnect may pass, but a different endpoint must not.

`goal::refresh_identity` keeps the first terminal's draft open while another explicitly reconnects, changes model and posts a measured pause. Both controllers rotate the provider ID; only a changed base produces an API switch. The original terminal submits once. It either reloads at 46 remaining and completes at 81 used, or exits with the connection-change diagnostic, no new POST and the peer's 54 units intact. `refreshIdentity.json` records controller, base change, rotation, switch count, exit code, diagnostic, unchanged files, added user and model rows, POST count, remaining room and final goal usage. Rust checks the request identity, saved prefix, billing order and file bytes separately. This is not gateway rebinding, concurrent tampering, arbitrary SDK behavior or proof of the compiled implementation.

### Scope observation and revocation

[Observe](Coder/System/Observe.lean) composes a machine with a push-only observer. The host can be nondeterministic. `forward` erases viewer commands and loss flags from *every* execution. `equivalent` gives the converse for any script when each enabled host step has a returning callback outcome. `nonblocking_iff` characterizes that obligation. `blocking` and `Example.backpressure` show why a viewer that can prevent dispatch is not read-only, even if it cannot directly edit a host field. `prefixes` retains host reachability, invariants and display accuracy at each cut. `Accurate` binds the displayed snapshot to a prefix of the validated producer log. It does not make a stale snapshot current. Late attachment projects an open root, not completed work. Gap recovery preserves loss information, and a closed tap cannot present a running visit as current. This flat logical profile is not the entire nested packet codec or the desktop renderer.

[ReadOnly](Coder/System/ReadOnly.lean) projects entry and Send starts from Full. `scope_read_only` uses production dispatch with a loopback provider and a headless socket instead of launching the installed viewer. Off, live, late during the second POST and reader loss during the first are compared on success and refusal. Rust checks request bodies, saved items, journal order, ledger and goal after normalizing run identities and elapsed times; the late feed is a suffix and the lost feed a prefix. `scopeReadOnly` records mode, refusal, requests, reminders, completed tools, usage entries, goal units, completion, item count, entry and Send starts, totals presence, observed calls and End. Both outcomes consume 54 units. Refusal suppresses the update; the host observation precedes console parking.

[Revoke](Coder/System/Revoke.lean) composes grant filtering with a per-link close latch. `no_transfer` shows why neither queued work nor arbitrary retry and pairing suffixes restore authority. `reconnect_cut` records the close cut, latch, pairing count, record count, totals and End for the replacement. Before the fix a queued packet replayed after close. A pre-pairing check alone still replayed when closure occurred during pairing. The second check stops that disclosure, while the open control receives both records. These are sampled checks, not cancellation of earlier writes or a proof of arbitrary interprocess races. Desktop session selection and saved-session equivalence remain separate obligations.

### Focus requests while Scope is open

With an existing owner, the [CLI](../src/coderscope.rs) can request Sessions
**before** looking for an executable. A shared probe of a free window returns
false; it is not a successful desktop acquisition. A validated conflict with
an exclusive owner instead advances the modification time of the empty
[lease](../crates/scope-window/src/lib.rs). It conveys neither session
identity nor permission. A failed metadata read does not consume an edge.
Reacquisition samples the current time rather than replaying an old request.

[Focus](Coder/System/Focus.lean) joins this signal to the
[browser](../crates/coder-scope/src/browser.rs) scan queue. `history` preserves
`retired ≤ started ≤ seen ≤ version` and relates the gaps to the running scan,
its coalesced successor and the unread timestamp. With no more requests,
`drain` needs one readable poll and at most two completions. `burst` shows why
one need not suffice: opening Sessions has already started a scan. A result,
even a failed scan, retires an **attempt**. `output` restricts candidate rows
through the catalog projection, not the contents of the display.

`coderscope::tests::window_focus` → `windowFocus` observes seven real Unix
lock histories with a distinct held peer. Compare no caller, one or two
opens, an invalid directory after a successful signal, and rejection of a
public directory, a public lock or an extra hard link. Each checks the free
probe, acquisition and a new signal. Sixteen mutations challenge acceptance,
consumption, inode, payload and isolation. This tests **signaling only**, not
browser scans, executable trust or GUI behavior. The logical clock assumes
serialized changes that advance the timestamp, stable distinct private homes
and effective locking. No claim covers simultaneous timestamp writes, path
replacement, races during acquisition, polling fairness or successful reads.

### Desktop selection and missing history

[Selection](Coder/System/Selection.lean) composes the push-only observer with the interleaving of independent chats. `equivalent` preserves ordered host events **in both directions**, including behind saved details, conditional on nonblocking callbacks. `prefixes` applies at every cut. `hidden`, `sticky` and `selected` relate each panel to its own lane: a background update cannot move the current camera, touch a peer or clear a previous loss. `provenance` requires a selected saved key to come from metadata in the current catalog. The reachable two-chat witness reuses inner visit numbers deliberately. It assumes checked routing and stable slots without reuse, not arbitrary alias collisions or concurrent catalog scans.

[DeskReplay](Coder/System/DeskReplay.lean) separately models drained, paired streams. A balanced omitted visit contributes two notifications; totals and End do not advance the cursor. `overlap_once` drops already delivered visits. `missing` separates the absolute relay position from the new local cursor after an unrecoverable gap. An old inspector target is still selected but its details are unavailable. `permanent` retains the incomplete flag through later reconnects. This is not a proof of the wire parser, pixel rendering or OS-level timing.

[The headless desktop test](../crates/coder-scope/src/browser/interaction.rs) supplies already paired Unix streams to the production inbox and clicks actual egui rows. `scopeBackground` has thirteen checkpoints, each three triples: current slot / saved suffix (zero if none) / expired target shown; then local cursor / edit iterations / status for each lane. Status codes are running (1), disconnected (2), failed (3), closed (4), running with a gap (5), closed with a gap (6). A connected socket does not imply successful execution. The test also compares the untouched feed, checks saved metadata bytes, identity and modification time, and rejects invented verified work. Nine controls challenge these observations. This fixture does not run the execution engine or prove general viewer restart during concurrent switching.

### End before the disconnect poll

A successful `ready`, inbox enqueue and socket write **do not mean the
viewer consumed End**. [DrawOrder](Coder/System/DrawOrder.lean) separates
peer writes, admission, worker receipt and UI polling. In this cut the old
sender is gone and its queue has drained. Taking the matching replacement
before polling still finds the alias occupied. Polling first permits reuse
of the interrupted slot. Both paths report an ended feed, but only the first
leaves it disconnected.

[DrawJoin.history](Coder/System/DrawJoin.lean) maps every accepted schedule
to observer commands and a `Selection` execution. Each step preserves the
desktop, all hosts and every other lane. The reader mode tracks logical
resynchronization, not a literal Rust status or acknowledgment. The
[reachable example](Coder/System/DrawDemo.lean) keeps the other session's
screen unchanged. By contrast, on an empty desktop each distinct fresh
arrival selects its own slot. [Fresh.history](Coder/System/DrawFresh.lean)
retains roster order and cameras; the final selection depends on arrival
order, not the numerical alias.

[The viewer test](../crates/coder-scope/src/browser/interaction.rs) stages a
real local hub connection through a one-item test inbox. It observes a
second descriptor only after settlement, checks the selected footer and
clicks A. [scopeAttachOrder](Coder/System/DrawReplay.lean) compares four
schedules: replacement before or after polling, then fresh A/B or B/A.
Each has six triples: case / selected alias / available A slot; selection at
exit / available A slot / unread bytes; roster / selected slot; published A
visits / A cursor / B cursor; then selected alias / visible status / normal
A close, before and after clicking A. Zero means no alias or slot; status
1 is connected, 2 reconnecting or disconnected, 3 closed. Twelve controls
challenge admission, drain, cursor, order, selection and visible status.

Scope: two distinct authenticated aliases, idle base-zero feeds, successful
worker startup and one full 64-byte End. No proof of alias uniqueness,
relay or session-switch timing, partial writes, queue saturation, process
restart, arbitrary packet order or eventual delivery. This fixture does not
run a host or establish nonblocking behavior in the implementation.

## Assumption register for the foreground profile

For all listed profiles see the [trust register](coverage/assumptions.md), [producer–consumer graph](coverage/resources.md) and [profile table](coverage/profiles.md). `make coverage-matrix` checks their cross-links. Source anchors and named observations are not proofs of every edge.

These are the boundaries of the claim, not extra axioms added to Lean. Each row names what must replace or justify the assumption before extending the proof.

| ID | What the proof or observation relies on | Enforcement today → remaining obligation |
|---|---|---|
| A1 | Pinned Lean kernel and approved logical foundations | [Audit](Audit.lean) checks transitive dependencies. Recheck toolchain and generated evidence at every candidate revision. |
| A2 | The compiler, linked libraries, test harness and capture points reflect the running Rust code | [Suite](Suite.lean) checks test ownership and missing results; negative controls challenge observations. Prove the concrete-to-abstract simulation in 10.1–10.3. |
| A3 | One live submitted run per session; stable identity and authority | `Permit`, `Joined` and `foreign_post` check logical keys. Establish the mapping to actual host, workspace, grant epoch and visit keys in 02.1 and 04.1. |
| A4 | Independent resources and single-writer storage; an accepted post includes finalization | `commute` requires the frame condition. Prove that condition for actual storage, locks and callbacks, or introduce a coordinator. Split post into failure stages in 06.1–06.3. |
| A5 | Normalized final responses and already-billed amounts; no malformed stream or ambiguous retry in this profile | `Goal.units`, `Accounting.record` and `Spending.policy` process supplied observations. Prove wire normalization, retry ownership, cache and tariff conversions in 05 and 08.2. |
| A6 | No fairness, clock or service availability assumption for safety; those are needed for eventual progress | A call can stay pending. Only bounded admission is claimed. Model deadlines, subprocess termination and scheduler progress in 08.3. |
| A7 | A reported completion is a status update, not acceptance of the work | `Goal.settle` and the CLI tests check status precedence. Independent task evidence and semantic blocker recognition remain outside this proof (07.2). |

## Test receipt custody

A test receipt is evidence for a replay, not a session charge. [ReceiptWriter](Coder/System/ReceiptWriter.lean) models the test-only [recorder](../src/receipts.rs): disabled capture skips serialization; a nonempty thread name, alphabetic stem and literal `core` line authorize an offer. Serialization precedes exclusive creation. The first claim prevents another writer from replacing it, even before the first write finishes. `history` preserves claims and `safe` traces occupied slots back to authorized proposals in a fresh directory.

[Custody](Coder/System/Custody.lean) composes that history with a table of unique stems. `provenance` assumes the exact projection of the raw plan, a fresh isolated root, and a completed successful write. It recovers a matching authorized proposal and preserves the bytes through every modeled suffix. [Suite](Suite.lean) checks exact and ASCII case-insensitive uniqueness, runs the modeled registration check on every selected pair, then checks the filenames. `no_alias` proves the stronger uniqueness check implies exact uniqueness. These checks do not prove parser equivalence. `names_insufficient` exhibits a strictly truncated file that blocks retry. That failure is modeled, not an injected Rust write fault.

[RecorderReplay](Coder/System/RecorderReplay.lean) predicts 16 rows (`recorderFidelity`) from an isolated plan and pre-existing file. [The Rust test](../tests/cli/design.rs) checks actual byte sequences, error kinds, serialization counts and directory changes; a child tests disabled capture. A different thread with the registered **name** succeeds. A foreign name targeting an existing file fails before serialization, while an authorized duplicate serializes and leaves the original bytes intact. The callers are serialized. This does not authenticate execution, prove JSON semantics, cover hostile directory edits or establish OS durability. The model assumes distinct names resolve to distinct files and exclusive creation works.

## Reproducing the first checks

From the repository root with the pinned tools available under mise:

```sh
export MISE_AUTO_INSTALL=0 MISE_EXEC_AUTO_INSTALL=0
export CARGO_BUILD_JOBS=10 RUST_TEST_THREADS=10 LEAN_NUM_THREADS=10
mise exec -- make -j2 check-system
```

Read the two fresh paths printed by the command. The model directory has `model.log`. The implementation directory has `system-functions.txt`, `systemGoalHistory.json`, `all.log`, `Replay.lean`, `replay.log`, `controls.plan`, `revision` and `changes`. A dirty run is development evidence, not certification of the recorded HEAD alone.

## Abstraction levels

**Level describes the boundary of the statement, not confidence in it.**
A kernel-checked arithmetic lemma can be L0. A product proof can be L4 and
still assume a provider and storage model. Choose the narrowest level that
expresses the result. Domain (who owns it), role (what it is), and evidence
(how it was checked) are separate.

| Level | Boundary | Example |
|---|---|---|
| L0 primitive | One operation, encoding or calculation | `Goal.cache_partition` |
| L1 component | One local rule or state machine | `System.Session.ticket_safe` |
| L2 subsystem | A subsystem contract across its own transitions | `Agent.Valid` |
| L3 interaction | A relation between independently modeled subsystems | `System.Session.Joined` |
| L4 product-profile | End-to-end behavior for a named profile | `System.foreground_safe` |
| L5 whole-system | All supported profiles and effects in the reviewed inventory | Reserved. No current claim. |

[Levels](Coder/System/Levels.lean) defines the attributes. Register one default
and one primary owner per module in [Hierarchy](Coder/System/Hierarchy.lean).
Use an explicit
attribute when a declaration differs from its module. A mixed module such as
[Proofs](Coder/System/Proofs.lean) has L1, L2 and L3 claims. Use
`@[coder_invariant, coder_level 3]` for a cross-state invariant and annotate
the preservation theorem separately. Import `Coder.System.Levels` before
using the attributes. Do not import the system root into a leaf model.

[ProofIndex](ProofIndex.lean) checks missing, duplicate and stale defaults,
invalid invariant types and stale feature references. L5 needs an explicit
annotation, not a default. The annotation is a reviewed classification, not
a mechanical proof that a statement covers every profile. An untagged
Prop-valued definition is a predicate, not automatically an invariant.
Lean stores theorem and helper lemma proofs as theorem declarations.
The index includes compiler-generated theorems; `generated` marks entries
without a source range. Generated helpers can also share a parent location.
Do not count rows as independently authored application guarantees.

### Declaration review

`make proof-index` checks the [review register](coverage/decisions.tsv)
against the new index. The implementation gate repeats the check with its
own index. [Source hashes](coverage/reviewed.tsv) reopen an edited file
even when every declaration retains its name, role and level. Do not refresh
hashes until reviewing the changes. Update each affected `boundary` with
the reason for choosing the narrowest level, including unchanged decisions.
The `review` column identifies the pass, not a proof or an independent
approval. `first`, `second`, `lifecycle` and `writer` record earlier reviews;
`confirmed` revisits unchanged historical labels directly. `mixed`, `uniform`
and `rewind` include reviews of files with misleadingly uniform defaults.
Use `integration` for new reviews and adjudicated changes.

[Attribution](coverage/attribution.py) matches the current named `def`,
`abbrev`, `inductive`, `structure` and `theorem` command lines by source
location and name against Lean's environment. Generated helpers are not
extra decisions. This is a check on the current syntax, not a Lean parser;
extend it before introducing new command forms. Negative controls challenge
source drift, missing and duplicate decisions, blank rationale, role and
level changes, an unreviewed declaration and a forged L5. No L5 is accepted;
changing that rule requires the proofs and scope review in 11.2–11.4.

A preserved relation on two states can be an invariant, as in
`Lifecycle.Advances`. A precondition on future inputs such as
`Exchanges.Legal`, or uniqueness assumed of the external plan in
`ReceiptWriter.Unique`, is not a preserved property of the live machine.

```sh
make proof-index
# Cross-state invariants and their locations, without dumping the index.
awk -F '\t' '$1 ~ /^L3 / && $3 == "invariant" {print $4, $5}' target/verification/proof-index.tsv
# Find the behavior proof referenced from a human command.
rg -F '/goal →' target/verification/proof-index.tsv
```

See [the feature checklist](../doc-for-agent/features.md) for guide coverage,
visual requirements and limits. [Documentation](Coder/System/Documentation.lean)
proves the structural coverage policy for an arbitrary advertised list. The
[Rust test](../src/terminal/tests/guides.rs) extracts and checks the actual
command set. `documentationChecks` compares a real goal section and four
broken inputs with the policy. This does not verify prose or image pixels.

### Rewind after a paid edit

A shorter conversation is not a refund. [RewindLedger](Coder/System/RewindLedger.lean) distinguishes the current transcript, newest-first message records, changed contents and the chronological raw charge log. `Aligned` connects the latest visible prompt to its transcript position. `Valid` also requires that replaying the raw charges from the opening balance gives the current ledger. `produce` supplies the file planner with a fresh checkpoint linked to that prompt. A failed capture supplies no such plan, even though the tool and final reply can both be paid.

`history` and `prefixes` preserve alignment, session and workspace identity, unrelated contents, and the prefix of charges through any finite sequence of imported paid turns, modeled file rewinds and follow-up attempts. An unknown lifetime price stays unknown. `joint` composes an edit, its successful restoration and a permitted follow-up from an arbitrary initial ledger. `next_payment` derives the next payload from the retained prefix, but adds the new charge to the **uncut** ledger. [RewindReplay](Coder/System/RewindReplay.lean) adds the explicit chat-only choice. `same_gate`, `denied` and `follow` connect both choices to the shared spending check. Capped refusal here is a theorem, not an extra CLI observation.

[The native process test](../tests/cli/snapshots.rs) `snapshots::snapshot_rewind_joint` starts with a tool-free exchange, then edits a binary and adds a file. While the third POST waits, the tool charge has posted but the completed checkpoint has not. After the final reply, a separate unrelated file is added. Each history runs one control, lists the messages on reopen, sends a tool-free follow-up and lists again:

| Plain control | Next input | Workspace |
| --- | --- | --- |
| `/rewind 2 chat` | first exchange and new prompt | keep both edits |
| `/rewind 2 files --yes` | first exchange and new prompt | restore binary and remove addition |
| Same command after a conflicting binary edit | full history and new prompt | keep conflict and addition |
| `/rewind 9 files --yes` | full history and new prompt | keep both edits |

`snapshotRewindJoint` has eight samples per history. Fields 1–6 track case, stage, POST count, wire order, result and displayed prompts. Fields 7–24 cover file classes, transcript and message order, checkpoint links, unchanged copies, backup and rewind events. Fields 25–40 cover opens, dispatch and tool events, usage and billing identities, counters, input, cached reads, writes, output and micro-USD. IDs are local ordinals. All four histories keep the unrelated file and three prior charges. After the fourth posting the configured tariff gives $0.0955 on 10,000 input tokens (1,000 reads and 100 ordinary writes) and 110 output tokens via the shared cache-aware `Basis.receipt`. This is synthetic telemetry, not a provider invoice.

Scope: one stable writer, latest aligned prompt and a single content class for the affected paths. Context wrappers are normalized. Locks, path checks and observed equality are inputs; neither Git nor the filesystem is verified. File commit precedes conversation backup. A backup failure can leave restored files and the old chat: the model stops there, without claiming the UI stops. The index-failure branch assumes reversal succeeds. Neither failure was injected in Rust. No guarantee for arbitrary imports, partial reversal, races, process loss, interactive overwrite, `/undo` or reversal of external effects.

### Which editor request owns the reply?

On one initialized ACP connection, an RPC number belongs to the active job until the server takes `Done`.
[EditorJobs](Coder/System/EditorJobs.lean) separates admission, posting and release. At each step the ID is
unique across chats; the worker report must match its chat, local serial and payment phase. With successful
preflight and storage, a duplicate wins over busy, and busy wins over a spending check. A local reopen
can therefore leave a journal entry on spending denial, but not on those earlier refusals. With a fixed
limit, an idle chat denied for cost remains unchanged in the job projection under any later inputs.
[EditorIsolation](Coder/System/EditorIsolation.lean) proves that worker steps on distinct chats commute,
including their individual verdicts. Two prompts competing for an ID do not have this independence.

[EditorCycle](Coder/System/EditorCycle.lean) and [EditorRounds](Coder/System/EditorRounds.lean) use the
[checked editor lease](Coder/Sigil/EditorRenewal.lean) after a registered counter finishes and a held tool
is cancelled. The opening ledger has three unpriced responses. Every successful replacement adds one
receipt and one completion at the next cancelled cut. The RPC number may repeat; the prior marker,
next publication, read-back and dispatch sample must match their respective generations. With no cap,
the same RPC works for arbitrarily many such rounds. Sampling a cap at renewal instead blocks publication
even with all four observations correct. This is a policy contrast at a cut, not a claim that ACP changes
a fixed CLI limit in place. A failed last check excludes dispatch, not earlier publication.

**Independent check.** [acp_priority](../tests/cli/acp.rs) holds the first POST and checks both denials
before releasing the reply. At $0.02 the first chat reaches its limit; the second still submits and posts
$0.01. Native and reviewed Sigil Full matched [all 260 fields](Coder/System/EditorReplay.lean) across ten
reply barriers, including cache evidence from the retained receipts. This tool-free test does not observe
the paid-before-reap window or broker renewal. [Counterexamples](Coder/System/EditorChallenge.lean) show
that identical reply prefixes can hide different posting states and identical calls can hide different
cache evidence. The worker source and serial describe the originating channel, not checks of extra Rust
wire fields. The model assumes valid prompts, healthy local operations, one answered call per new worker
and trustworthy routing. It does not establish OS identity, atomic sampling, fairness or Rust refinement.

### Can a failed prompt replace a broker?

Yes. A spending denial and a failure to read the message index can both report `-32603` with **no new
provider request**. In the second case a replacement broker can already be live. A client should not
infer the state of its editor tools from the error code or from an unchanged bill.

[EditorPayment](Coder/System/EditorPayment.lean) uses the same protected meter for admission and
payment. [EditorDispatch](Coder/System/EditorDispatch.lean) retains the answered exchange while two
Bash tools run. Interrupting the second tool consumes that receipt once and drops the broker, not the
published binding. The saved transcript lists both calls, then both outputs, then the interruption note.
This differs from live progress order. The disk placeholder before cancellation is not a completed output.
[EditorCorrespondence](Coder/System/EditorCorrespondence.lean) proves by induction
that the ordered requests and their ordered receipts project from the same history. The only unposted
receipt can be the last one. Successful preparation requires that all are posted. A local probe can
advance the counter without advancing either accounting projection.
[EditorPromptHistory](Coder/System/EditorPromptHistory.lean) connects these histories to the executable
workers. Starting at the interrupted second tool, any sequence of completed worker projections and local
probes with `n` successful prompts has exactly `1 + 2n` paired requests and charges in the same order.
The first is the cancelled prompt's paid answer. Neither kind of local error adds a pair.

[The Rust test](../tests/cli/sigil_mcp.rs) holds the second tool at a FIFO, joins the saved stamp to the
interrupted posting, pins the old marker by file identity and checks the socket separately. Each local
response supplies a $0.015625 quote, 40 input tokens (eight measured reads initially, then zero), no
writes and two output tokens. [Independent predictions](Coder/System/EditorPaidReplay.lean) and
[reachable contrasts](Coder/System/EditorRenewalCuts.lean) distinguish these cuts after cancellation:

| Cap | Message index | Next reply | Marker / socket | New POSTs / charges | Local probe |
|---|---|---|---|---|---|
| $0.015625 | Either | Limit reached | Original / absent | 0 / 0 | Disconnected |
| $0.046875 | Array | End turn | Replaced / present | 2 / 2 | Second invocation |
| $0.046875 | Object | Turn failure | Replaced / present | 0 / 0 | First invocation |

Restoring the array in the last case lets the model make the second invocation on the same broker.
At the final cap denial neither binding nor charges change. Both native and reviewed Sigil Full matched
all 128 fields across eight runs. [Separate Lean checks](Coder/System/EditorWitness.lean) distinguish the order of the next request and
measured read counts even when prices agree. The accounting induction permits more action orders than the replay;
it does not prove scheduling. Generations identify successful publications, not distinct socket strings.
The check assumes a fixed lease, working local storage except for the deliberate index fault, successful
publication and cancellation observed by both worker and server. It does not cover late cancellation,
partial publication, arbitrary peer behavior or compiled Rust refinement.

### Selected writer and pending forks

**Starting work and paying for work have different authority.** [System.State](Coder/System/Owners.lean) describes one selected writer, an accounted goal, a journal of attributed answers and at most one outstanding request. It starts with an empty bill, not an arbitrary imported session. The [identity register](coverage/identity.tsv) lists the owner, reuse, invalidation and fork rules for eleven coordinates. Run `python3 -B verification/coverage/identity.py --probe` to check reviewed source excerpts and declaration names. This detects drift; it does not establish reachability or authenticate an identity.

* [OwnerMachine](Coder/System/OwnerMachine.lean) interprets attempts, including invalid proposals that leave the state unchanged. An accepted command can still fail its save. `Ownership.safe` checks `Permit` on the pre-state and preserves `Coherent`; `reachable` covers every finite proposal list. [OwnerSelection](Coder/System/OwnerSelection.lean) uses the existing goal and lifetime meter. Commands cannot change the in-flight goal or erase spending.
* [Issue](Coder/System/Issue.lean) separates reserving a goal turn from sending a physical request. The current epoch must carry exactly the selected policy. Rotating even to equal flags prevents another send on the old grant. [Settlement](Coder/System/Settlement.lean) matches the full waiting exchange, including channel. Only an explicit refusal permits a retry at the next ordinal. An unknown outcome stays unresolved. A paid reply can still settle after revocation, consuming the retained payload once. [Witnesses](Coder/System/SettlementChecks.lean) distinguish those outcomes and reject stale grants, substituted exchanges and reused stamps.
* [PendingRekey](Coder/System/PendingRekey.lean) checks the **original** transcript generation before copying a pending record. `duplicate` shows why: rewriting both generations first can merge an already merged reply twice even though billing is unchanged. `repeatedReply` shows that even the tool totals can agree. Given a matching owner, checkpoint, pre-charge ledger, normalized answer and stamp, [Ownership.square](Coder/System/BranchDebt.lean) proves for six modeled cuts that the child agrees with one live posting followed by a clean split. That comparison path does not write to the parent. The child retains history but has no current goal, request or grant.

The [Rust fixture](../src/agent/tool_cut/goal.rs) forks before the parent recovers. `pendingFork` compares [48 snapshots](Coder/System/ForkPendingReplay.lean): native and Sigil, cuts at reservation, recorded result, committed debit and merged transcript, then six phases (interrupted parent, new child, two child opens, two parent opens). Each row contains controller, cut, phase, three identity comparisons, peer isolation, pending/receipt/stamp flags, seven usage and cost fields, two tool counters, goal status and units, eight journal counts, four transcript fields and cumulative POSTs. One priced reply (100 input, 80 reads, 5 writes, 7 output) leaves one historical cent in each recovered ledger, 27 units on the paused parent goal, no child goal and one wire POST in total. These are two projections of the same stamp, not two provider charges.

Scope: a single goal update, stable checked bindings, supplied transport outcomes, normalized billing data and successful child publication. The model does not prove allocator freshness, OS locking, a live Sigil producer from a visit label, tool consent from a slot, retry budgets, progress after uncertainty, arbitrary storage failures or compiled refinement. The replay tests four cuts, not all six. The full store, concurrent observers and external effects remain outside this machine.

### Which run did Enter target?

In a full-screen chat, the active goal can appear before the busy indicator.
A local pause or clear submitted against that view carries the run identity
in either order. The editor and console use one parser for the stop verbs,
including mixed case and extra spaces. An ordinary idle command is still a
draft. A delayed stop isn't a prompt, steering message or restorable draft.

* [Goal.history](Coder/System/GoalAuthority.lean) projects accepted work onto
  the lifecycle and lifetime meter. Starts mint an identity; settlement can
  park it without changing the target. [Goal.once](Coder/System/GoalOnce.lean)
  excludes replay after consumption, including across resume or edit back to
  the same text. Losing the lock drops a delivery without consuming the slot.
* [ParkedDriver.authorized](Coder/System/ParkedDriver.lean) traces one delayed
  command back to launch and capture through parking, release and reacquisition.
  [GoalMailbox.fifo and origin](Coder/System/GoalMailbox.lean) separately cover
  multiple stops and retained views. `Controls.windows` exercises two copies:
  accepting the first excludes the second; losing the first lock does not.
* [CancelWindow.retired](Coder/System/CancelWindow.lean) orders a possible flag
  store against retirement, not against command delivery. An old screen cannot
  interrupt a subsequent resume. `race` still permits the original pause after
  retirement. The Rust editor test `goal_stop_closed_window` schedules Enter
  before the busy update, during work and after a new start with the old view.

[The native PTY fixture](../src/agent/tool_cut/retarget.rs) holds the driver
after a synthetic paid reply, with and without a peer edit. Compare the goal
and file **before** any fresh command. With the edit, the old clear or pause
must leave the peer's goal intact; a fresh submission can change it. Without
the edit, the original stop works. [DelayedReplay](Coder/System/DelayedReplay.lean)
checks the four schedules, including 27 goal units for a measured clear case
and missing output usage for pause. The same final state can hide a stale
mutation. The tests use local locks, not provider traffic.

These are separate projections of a serialized driver. Assumptions include
correct classification of local input, supplied lock and refresh outcomes,
fresh allocation identity while any copy is held, and serialization of flag
stores with retirement under one run-local mutex. They do not guarantee that
a stop arrives before a send, that work observes the flag, or that the whole
terminal implements the model under every interleaving.

### From a displayed goal to a writer decision

Three decisions happen at different times: which run Enter addresses,
whether another reminder may be saved, and which command the writer may
apply after reacquiring the session. The first answer can still cost money.

* [LeasedMail](Coder/System/LeasedMail.lean) reserves the head already
  present at reclaim. [ScreenDecision.decision](Coder/System/ScreenDecision.lean)
  matches the exact optional post and verdict to the one-command driver
  and the audited lifecycle after filtering the raw history. `silent`
  distinguishes no post from a writer refusal. Direct commands at this
  layer have already passed command classification and consent checks.
* [Occurrence.delivery](Coder/System/Occurrence.lean) identifies the exact
  Enter **and** its last draw by matching earlier puts with all earlier
  pops. In `Witness.identical`, two pauses carry identical data. A lock
  miss drops the first; the saved pause must come from the second draw.
  In contrast, a delivered but refused pause consumes the run's permission.
  [Successive.twins](Coder/System/Successive.lean) and `successive_stops`
  compare five native PTY schedules, including exact budget exhaustion and
  missing output. Compare both command decisions and writes **before** a
  fresh clear. Equal final charges and an empty goal do not distinguish them.
* [DriverVersion.settlement](Coder/System/DriverVersion.lean) ties a posted
  reply to the authorized dispatch and the command supplying its objective
  and budget, even across equal-text edits. This uses a normalized reply.
  [PhysicalClose](Coder/System/PhysicalClose.lean) separately checks when
  stamped attempts justify closing a turn; an intermediate tool answer
  is not enough. This does not derive every normalized reply from the wire.
* [ContinueCut](Coder/System/ContinueCut.lean) enforces the run-local veto
  on subsequent logical issues, not the initial request or settlement.
  `direct_stop_vetoes_continuation_before_busy` checks both verbs at six
  cuts against `prebusyGoal`. A pre-busy stop survives the cancellation
  flag reset. A busy stop still reports `Interrupted`. A retired stop does
  neither to a new run. The fixture injects a settled reply and checks the
  saved reminder and journal, not a second HTTP request. This is a sample,
  not atomic exclusion of sends, tool work or retries.

### When an edit would start paid work

A paused goal can be edited locally. Editing a completed goal launches a
new run. [EditReview.authorized](Coder/System/EditReview.lean) requires
pre-unlock completion, no reload, spending approval and persistence. For a
composer draft, the last displayed badge must fit and belong to the same
allocation. A mouse layout isn't a draw. A hidden frame invalidates the
badge. The Rust token is process-local: clones share it; launching or
reloading creates a new one. A missing saved compaction setting uses its
inherited value for the refresh comparison, avoiding perpetual reload.

[EditReplay](Coder/System/EditReplay.lean) compares four two-writer PTY
schedules on each engine (`idleGoalEdit`): peer pause, reviewed completion,
stale completion and retry after contention. Only the reviewed restart
sends another request, with 46 of 100 units left. A separate plain-input
test checks both missing and present image references: an initially stale
edit must neither report a missing image nor reach the local server; a
fresh edit after review sends the image. Plain chat checks the status at
the prompt, not when bytes were typed. These models assume fresh token
allocation, supplied lock and reload outcomes and a serialized writer.
They do not prove human attention, approval of pre-buffered input, a
visible dialog hint at every height or general session reconciliation.

### Who pays when a goal loses permission to launch?

A tool refusal does not undo the model reply. In a borrowed Sigil terminal,
`Reserve` has already stored interrupted placeholders. If the saved connection
changes before `Perform` takes the reservation, **do not start the command**.
Settle those original placeholders with the original usage while the goal is
still active. Preserve the error. Previously the console paused the goal first:
reopening posted the lifetime charge once but left the goal counter at zero.
Another reopen did not repair it. In the regression, 40 input tokens (8 cached)
and 2 output tokens consume **34 goal units**, with no Bash execution. This
is local accounting, not a claim about a provider invoice.

| Check | Composition and limit |
| --- | --- |
| Before borrowing | [QuietCycles.history](Coder/System/QuietCycles.lean) and [BorrowTrace.safe](Coder/System/BorrowTrace.lean) connect acquisition, admission, idle release, unchanged-record refresh and renewal. A locally rejected input may consume another lease. Selection authority is withdrawn at idle. The same process and descriptor do not revive the old key. No intervening peer writes or reloads in this path. |
| At dispatch | [BoundRequest.execute](Coder/System/BorrowRun.lean) and [source](Coder/System/PrefixSafety.lean) connect closed-menu borrowing, two console reads, four host guards, current offer, reservation and physical send to one answer. An identical policy rotation still blocks a stale send ([regrant](Coder/System/RetiredGrant.lean)). Checkpoints are samples, not an atomic check-and-spawn guarantee. |
| After a refused Perform | [interrupted](Coder/System/DeferredBridge.lean) relates the response to the writer, stamp and original session. [DeferredGoal.detects](Coder/System/DeferredGoal.lean) distinguishes early parking even with a durable lifetime entry. [RefusedPost.conserve](Coder/System/RefusedPost.lean) relates five abstract publication cuts, separating the repair count from the semantic result. Clean opens preserve the settled image. No arbitrary partial writes, competing recovery, performed tools or arbitrary reply batches. |

Reproduce with `sigil_tty_guard::goal_prefix` (two schedules, 53 fields each)
and `sigil_tty_guard::goal_park` (seven cuts, 52 fields each). The first varies
the last connection read **after** Perform; the second varies it **before**
Perform. Check both against `ttyPrefix` and `ttyPark`, including lock probes,
no extra POST, result order, goal units and journal deltas. The first version
of the post-fix forecast incorrectly expected a clean reopen to reset error
status. A clean open records a session event but does not rewrite that status;
the test requires the original error on both opens. The fixtures use local
peers, not real credentials. They do not prove all Rust executions refine Lean.

### Why reload if the session files have not changed?

A failed save can leave work on disk **before** the terminal releases its
lock. Two identical file samples say nothing about whether that work was
finished. [Revision](../src/session/shared.rs) now records the presence of
`pending.json` or `checkpoint.json` during its existing probes. Either one
requires the normal guarded reload under the reclaimed descriptor. A failed
revision read remains an error. Clean transcript-only edits still go through
`prepare`; they are not a reason to discard the live session.

| What would go wrong | What to compare |
| --- | --- |
| A new user input advances the transcript generation. Recovery now treats an unpaid turn as stale. | [DirtyRefresh.lost](Coder/System/DirtyRefresh.lean): check the interrupted placeholder and original charge **before** accepting input. |
| After a failed journal append, posting a summary replaces the last billing ID while the pending turn is still current. | [duplicate and serialized](Coder/System/LastStamp.lean): the old raw usage order was **turn, summary, turn**. Repair and merge first to obtain **turn, summary**. A summary charge here does not install new history. |
| A save installs the transcript but cannot replace the last-good file. A later passive open can hide a missed repair at reclaim. | [CheckpointGate](Coder/System/CheckpointGate.lean): check the surviving checkpoint and both generations at the gate. Finish an unchanged save. Preserve a valid intervening edit distinct from both saved versions, with the old accepted transcript available for rollback. Neither preparation nor another reopen should count that edit again. |
| A saved route changes without changing the connection ID. Coarse launch and refused-launch histories can agree on spending. | [RouteDebt.indistinguishable](Coder/System/RouteDebt.lean) and [BoundRequest.recovered](Coder/System/FineSettlement.lean): check token ownership, shell exclusion, pending stamp, interrupted result and goal units, not just the lifetime ledger. Refusal precedes the budget veto even at exact exhaustion. |

[DirtyLease.author and reclaimed](Coder/System/DirtyLease.lean) connect
pending recovery to the lease machine. A commit after this check needs the
same writer key and the normalized saved state. There is a positive execution
from initialization through the restart attempt; a commit is not permission
to send. The logical disk projection assumes an intact pending image and a
matching prior model history. It does not prove that a live filesystem is
atomic or that a process will always succeed in recovering.

Reproduce with `dirty_refresh` → `dirtyRefresh` (5 × 6 × 32),
`checkpoint_refresh` → `checkpointRefresh` (8 × 6 × 32) and
`sigil_tty_guard::goal_refusal` → `ttyRefusal` (4 × 7 × 72). The first two
use direct session calls, real local filesystem obstructions removed before
the wait, and two subsequent passive opens. They do **not** cover intervening
console error handlers, a failed first checkpoint write with no recovery
file, migration, or another I/O fault during recovery. The terminal fixture
uses local peers and successful writes. None proves provider-side billing.

### What if a tool fails before console cleanup?

**Recover the published reply before changing the goal or saving an
interruption note.** A returned error is not a process crash. The console
still has a writer, and ordinary error handling can change the saved state.
[StopOrder.before](Coder/System/StopOrder.lean) shows two distinct failures:
parking first can leave goal usage at zero despite a lifetime charge; saving
a note first can advance the transcript generation past the pending reply.
`after` proves that settling first preserves the posting, the merged result
and the original goal debit at all six modeled cuts, with or without the note.

[The writer](../src/session/returned.rs) remembers the last *successful*
pending write, not the latest in-memory tool result. It checks the held lock,
chat and directory identities, generation, saved metadata, pending bytes and
unposted billing ID. Automatic reload also checks the route and console
settings. A failed checkpoint fences that writer even if no checkpoint file
was installed. A refused interactive Sigil reservation without a goal can
remain pending instead: no note may replace its generation. An unsafe
recovery returns an error rather than authorizing more console work.

[StopGuard.custody and settled_once](Coder/System/StopGuard.lean) link
successful guarded reload to the stop operation and another passive open.
The proof uses equality tokens for the sampled images and assumes an intact
interrupted job. It does not derive the checks from Rust, prove hash
integrity or cover substitution between probes. A refusal does not establish
that a partially completed reload left disk unchanged.

**Reporting a failed task is not a second save.** A one-shot task can
report an error or interruption to its caller and journal without writing
partial text, a result file or fresh metadata over a failed checkpoint or
unsettled tool reply. This does not make that writer reusable. After the
transcript replacement, task saves publish the matching metadata **before**
refreshing the rollback copy. Ordinary chat saves still write that copy
first. Both keep the checkpoint until both files are in place. On reload,
the staged image takes precedence when the transcript is absent or matches
either expected image.

[TaskCommit.framed](Coder/System/TaskCommit.lean) separates diagnostic
writes from the four recovery files. It allows any finite sequence of
interrupted local repairs before a successful one. `gate` compares the two
orders for one appended item; `no_authority` rules out a send from the
parked projection. [TaskLedger.retained](Coder/System/TaskLedger.lean)
composes installation with summary accounting and a route change. Equal
charges alone cannot detect an old completion count (`stale_snapshot`).
This slice assumes atomic file replacement, isolated diagnostic writes and
supplied accounting snapshots. It excludes pending batches, migration,
external edits and competing writers. The separate `sigil_full` cases
exercise a failed rollback refresh and a failed tool-prefix write in Rust.
The [task checkpoint tests](../src/session/returned.rs) obstruct transcript
or rollback replacement, with and without a pending tool reply. They check
both error and interruption handling against the bytes left by each failure,
then reopen twice and require one usage event, one copy of the tail and
no outstanding checkpoint. These eight schedules are Rust tests, not a
proof about arbitrary pending batches.

**A charge can survive the loss of the tool result.** In a separate
`task_conflicting_transcript` regression, a failed rollback refresh leaves
the new ledger and an older backup. If the transcript then changes, taking
the backup and deleting the supposedly stale pending file loses the paid
tail. `load_shared` now refuses the conflicting open before removing either
record. The test tries both malformed JSON and a valid edit twice, checks
byte preservation and restores the installed transcript before two reopens.
`TaskLedger.conflict` proves the selection and repair rule for a committed
checkpoint with pending work, using exact image identities. It does not
parse edits, authenticate hashes or merge the pending file.

**An ordinary answer needs the same protection.** The pending-only
selection in `TaskLedger` is a historical comparison, not the current
rule. [CommittedImage.refuse](Coder/System/CommittedImage.lean) shows that
repeated conflicting opens preserve the staged answer, ledger and raw
bytes regardless of whether a tool reply is pending. A missing transcript
or either recorded version allows repair. A fork cannot publish to the
parent. An uncommitted protocol switch does not install the staged version.
The [task tests](../src/session/returned.rs) cover ordinary and tool
answers. A [migration test](../tests/cli/setup.rs) reconstructs two cuts
of a committed switch to Chat Completions. Resume and fork both refuse a
conflict before a prompt reaches the local server. These are direct Rust
tests; the model takes the selected configuration and image equality as
inputs, not as consequences of filesystem atomicity.

**An edited question is not a lost answer.** A blanket refusal also broke
`checkpoint_refresh` after an interrupted chat input save. The separate
`edited_question` guard admits a well-formed edit only for a single user
append with the original accepted prefix still in the rollback file, the
next generation and the same billing identity. There must be no pending
tool, earlier edit or migration. `CommittedImage.question_only` derives
these constraints on the modeled images. `question_edit` joins the chat
publication cut to `CheckpointGate.external_edit` and a stable second load.
`protected_conflict` excludes tasks, changed receipts and committed switches
from this exception. Role, decode success and receipt equality are supplied
observations. The eight chat schedules check refresh and passive resume;
they do not model concurrent edits inside the recovery operation.

**A billing write does not accept an edit.** If an external edit follows a
completed tool result, interrupting recovery just after the debit must not
make that edit the new rollback copy. [EditDebit.restore](Coder/System/EditDebit.lean)
composes receipt repair with the preserved edit identity. `premature` shows
that even the correct live transcript and charge cannot detect a lost
rollback. `pending_edit_survives_debit_cut` compares uninterrupted recovery
with a subprocess exiting at the real debit boundary. It reopens and calls
restoration directly: the previously accepted prefix and completed result
must both survive, with one charge. It does not test HTTP classification.

**A missing transcript is not a new chat.** For a matching pending turn,
[load_shared](../src/session.rs) reconstructs the last-good prefix and checks
its serialized length, saved digest and absence of a pending edit before
using it at the original generation. A fork must not rewrite the parent.
[RestorePrefix.joins](Coder/System/RestorePrefix.lean) connects exact prefix
selection to one-time recovery. `same_payment` shows why the check must also
compare the result: the generation, spending and journal counts can agree
while one recovery silently lost the saved tool output.

| Independent Rust test | Inspect before and after two passive opens |
| --- | --- |
| [console_returned](../src/agent/tool_cut/returned.rs) → `consoleReturned`, 4 × 8 × 52 | A native plain console hits a real output-path error after `get_goal` starts, with or without completed text and cancellation. Check the original error, one 27-unit charge at equality, the interrupted slot, and whether the note follows recovery. |
| [missing_transcript](../src/agent/tool_cut/goal/missing.rs) → `missingTranscript`, 12 × 4 × 32 | Intact, malformed or absent transcript, with optional earlier history and optional prior debit. Compare the exact returned result, backup, generation, original usage IDs and live transcript. |

The pre-fix runs matched separate failure forecasts. The corrected runs match
[StopReplay](Coder/System/StopReplay.lean) and [PrefixDamage](Coder/System/PrefixDamage.lean).
The direct custody tests also change the saved objective or chat identity,
change a cost limit before reservation, fail a later slot write and interrupt
a checkpoint. These are local checks, not provider billing, arbitrary
storage failure, migration or concurrent-writer proofs.

### Which request paid for this entry?

**A request number is local to its trace.** A child can issue request 1 after inheriting usage for request 1. The [two-controller test](../src/agent/tool_cut/goal.rs) makes the child send a new prompt, holds the request while checking its owner and input, then returns HTTP 400. It observes the parent's files, the child journal, request trace, metadata and `coder stats`. The denied request is on turn 2. It creates a call start, but no usage, new stamp or tool invocation.

The [four predictions](Coder/System/ForkOrdinal.lean) for `forkOrdinal` distinguish the two histories below. Each controller runs both cuts. The first 20 fields cover controller, cut, traffic, marker order, request and turn numbers, response, event deltas, lifetime meter, stamp, parent stability, provider separation and error result. Each of the two archive views adds calls, input, output, micro-USD, unpriced calls and contributing sessions.

| Interrupted parent | Child usage position | Child lifetime | Both records in stats | Only child in stats |
|---|---|---|---|---|
| Debited, prior to journal repair | after `fork_origin` | 1 call | 1 call | 1 call |
| Merged | copied before `fork_origin` | 1 call | 1 call | 0 calls |

[ArchiveFork](Coder/System/ArchiveFork.lean) proves this distinction for a single known charge, reusing the recovery cuts, prefix barrier and stamp deduplication. Scanning both archives in either order counts the same charge once. The child alone reports a repair after the marker, not the copied prefix. Equal lifetime bills cannot determine that answer. The theorem takes the original timestamp as input, and the fixture uses the in-range case.

**What the model checks for arbitrary finite proposals:**

* [OwnerFrames](Coder/System/OwnerFrames.lean) separates reads for executing an action from reads for checking permission. It proves agreement on the decision under equal relevant observations, unchanged projections outside the write set and local goal simulation. A rejected writer attempt stutters. A processed command can still return a failed save. Installing another owner is a branch operation, not an ordinary goal step.
* [OwnerChallenge](Coder/System/OwnerChallenge.lean) exhibits A → B → A: testing only that a child differs from its immediate parent can restore an expired grant. [BindingTrail](Coder/System/BindingTrail.lean) remembers full bindings on one lineage. [Monitored](Coder/System/Monitored.lean) proves the record is exactly the initial binding and successful destinations; refusals allocate nothing. A monitor denial is a separate event, not a fabricated writer rejection. After rotation no suffix can use the old grant to reserve or launch. Truncating the record can preserve local validity but restore the grant. This monitor is a specification, not evidence that the Rust allocator enforces historical uniqueness.
* [OwnerTrail](Coder/System/OwnerTrail.lean) and [WireTrail](Coder/System/WireTrail.lean) conserve ordered paid answers and physical sends separately. A retained debt is not a posting, and an unknown outcome consumes a response slot without permitting retry. [Provenance](Coder/System/Provenance.lean) and [RetryChain](Coder/System/RetryChain.lean) locate each posting's reservation, ordered decline pairs, permitted launch, matching paid response and settlement in the same monitored execution. The protocol view omits command and policy events, but checks the launch at its actual pre-state. [RetireReady](Coder/System/RetireReady.lean) separately models terminal retirement of a revoked ready slot, never a waiting, uncertain or paid one. It is not a restart rule.

**A well-formed visit label alone is insufficient.** The unguarded writer can reserve twice on the same label. [VisitOwner](Coder/System/VisitOwner.lean) and [VisitRun](Coder/System/VisitRun.lean) compose one fixed invocation's admission ledger with the writer. Each reservation requires the actual live root `Coder.ask` and a previously unused visit ID. An unresolved request prevents the graph from advancing. A retry consumes no new visit. `one_answer` rules out different paid answers attributed to the same visit ID. `payment` projects one proposal history onto both machines and relates every journal entry to an admitted start. The controls reject a repeated reservation even before the visit closes and accept a new reservation on the next visit. This checks synchronous ledger events supplied to the model, not VM edge generation, native calls, switching sessions during an invocation or compiled execution.

These results do not establish global allocator freshness across siblings, exact provider billing, the meaning of every HTTP failure or a refinement of compiled Rust. The child replay checks one refusal, not a subsequent retry or a real external provider.

### Forked session spending and reporting

A branch has two different accounting boundaries. **Admission uses the entire saved bill.** The usage report counts only **new work** in the branch. Hiding the old conversation, or starting another goal, cannot restore a spending allowance.

* [Fork](Coder/System/Fork.lean) combines lifecycle, grant lookup, session identity and accounting. The `Pair` premise supplies distinct local keys and provider IDs in one workspace. On a clean split `inherits` retires the old goal units and carries the bill, including any unknown price. `independent` requires no grant under the fresh key; a copied transcript is not consent. `Sound` requires valid local and lifetime state on **both** sides. `isolate`, `preserved`, `no_transfer`, `floor` and `receipts` project any interleaving of the modeled proposals. Each branch retains the inherited spending floor. Replies addressed to the other owner cannot update either side. Only accepted, distinct keys extend their respective ledgers.
* [ForkReplay](Coder/System/ForkReplay.lean) adds an ordered book. `Custody.Linked` relates call count, unique keys and last key; `installed_book` copies the prefix at an idle boundary. Given a parent-owned prefix, `suffix` proves that only a nonempty accepted child suffix changes the last key. `boundary` uses the child's invocation override or the **saved** limit, not the parent's process override or a later home default. Publication here excludes pending work; Rust has separate pending-recovery paths, not a general prohibition on forking pending sessions.
* `statistics` drops the copied prefix at `fork_origin` **before** combining the two streams. For a matching base count, distinct base stamps and fresh injective new stamps, global calls plus copied calls equal the sum of the two local counts. The amount is a known subtotal, not an assertion that every charge is priced. `child_only` also drops the copied entries when the original archive is missing. The finite replay uses one receipt per contributing owner, so only there is owner sufficient as a normalized label. The Rust fixture checks actual billing IDs separately.

`goal::fork_custody` in [the CLI suite](../tests/cli/goal.rs) runs four saved-cap and price combinations in each controller. The original goal is paused at 27 units. Native flag-free PTY reopens test remembered Bash consent even for the graph histories. Each explicit child goal starts with no inherited goal usage. A two-cent bill blocks at a saved two-cent limit; at four cents a one-cent completion leaves 27 child goal units and three cents of lifetime cost. Unknown pricing blocks capped work. A priced child reply under no cap cannot repair the missing parent price. All four tight capped reopens refuse. The parent files, copied journal prefix, child suffix, provider identity, consent file and lack of stray traffic are checked independently of the numerical projection.

The eight `forkCustody` rows carry controller, case, saved cap in micro-USD (0 for absent), local and provider separation, journal and last-stamp copy, send, denial (0 none, 1 reached, 2 unknown), changed stamp, blocked reopen, grant isolation and parent/identity stability. Four nine-field snapshots (parent, fork, settled, reopened) give calls, usage rows, goal status (absent/paused/complete), units, price completeness, known micro-USD, tool starts, ends and graph entries. Two final four-field blocks read `stats` with both archives and then with the synthetic parent moved outside discovery: calls, known micro-USD, unpriced count and contributing sessions. The latter detects a copied prefix even if deduplication would hide it with both archives present. This is not evidence about arbitrary imports, multiple fork generations, partial copies, grant path races or concurrent workspace writes.

### Local benchmark trial custody

[Trial](Coder/System/Trial.lean) joins task selection, the ACP disposition,
accounted trace and removal guard. For this local script every provider reply
succeeds. `admission` therefore requires all request IDs to match the ordered
charge IDs, stronger than the general successful-response check. `graded`
requires an ended, scored exchange and both checks. `interrupted` preserves
nonempty charges without granting a pass. `custody` uses all four distinct
policy slots, and `removed` proves that retrying teardown cannot combine an
ownership check from one attempt with a copy check from another. Measurements
may be saved before refusal; a saved report is not authority to remove work.

The [example test](../benchmarks/trajectory/coordinator.rs) runs the validated
`001` calibration in fresh batches with two turns and one turn, respectively.
Both retain the actual Bash edit. Two turns yield 14 passing probes; one turn
ends at the ACP limit with no grade or grading fingerprint, one paired charge
and a retained candidate. Both reports are complete but the differing profiles
cannot be pooled. The control row also checks rejected jobs, duplicate batch,
changed original and foreign file, then successful and repeated cleanup.
[External bindings](coverage/external.md) keep this separate from CLI receipts.

The fixture supplies trusted synthetic files, a working local grader, measured
responses and a single build and task. Zero normalized writes is not measured
zero; neither prices nor savings are predicted here. This does not establish
live orchestration, container isolation, arbitrary I/O failure, malicious
concurrency or recovery of missing attempts. The numeric projection omits
paths, contents, identifiers and timestamps.

### Local adapter and installed CLI

[Adapter](Coder/System/Adapter.lean) models one non-null environment by object
identity, with each asynchronous return matched to the unique pending call.
`safe`, `history` and `consumed` distinguish a refused run on a foreign object
from a spent entry whose upload fails. No later retry can spend it again.
`final_only` discards transient usage when final evidence is absent. `custody`
requires an admitted start for child calls, and `stop_keeps_edit` separates
keeping the edit from permission to dispatch again. Prices are reported
inputs, not reconstructed tariffs. These claims do not undo remote effects.

[The local harness](harbor_local.py) runs the real Python adapter and native
CLI with substitute Harbor classes. `harborLocal` and `harborLocalLoopback`
record 49 and 48 checkpoints (16 fields each), not 97 independent trials.
The latter includes completion, a turn stop, a spending stop and a failed
HTTP request with one POST but no local charge. The gate challenges 24
fields. Neither real Harbor compatibility nor container isolation is tested.

[Installed](Coder/System/Installed.lean) composes command dispatch with one
well-formed local Cargo record. `early` excludes state opening on conflicting
selectors. `exact_effect` and `history` count rebuild requests, not successes.
[The offline installation](installed_local.py) uses a temporary prefix and
records 14 observations in `installedLocal` with 14 controls. `update` calls
a refusing recorder when launched from `bin`, stops requesting a rebuild
after moving the executable, then requests it again after restoration.
Path selection and byte comparisons are harness checks, **not** authentication
performed by `update`. No helper installation, successful upgrade, package
provenance, concurrent replacement or cross-platform result follows.

### Contested cancellation

[Bridge](Coder/System/Bridge.lean) joins an exclusive writer and a fresh
foreground on one checked resume, starting with a paused, zero-debit ledger.
`dispatch_link` identifies the refreshed cache that supplied the ticket.
`safe` projects a common execution onto `Refresh` and `Lineage` and keeps
`Joined`: before publication the saved projection is the seed; afterwards
it equals the settled book. Two separately reachable projections can still
violate this relation (`torn`). The saved projection is a **logical ledger**,
not the whole on-disk directory. Rust can already show an active goal.

The singleton goal-update branch distinguishes a save attempt, a definite
failure that permits a new attempt, and uncertainty that forbids retry.
Attempts and epochs are ghost identities. A `Session.Permit` for a reply
alone accepts a substituted stamp (`wrong_stamp`); `reserve_exact` requires
allocation and a live phase as well. `cancel_exact` refers to this branch's
live cancel event, not cancellation of an already running shell command.
The acknowledgment model is not an assertion that an I/O error means no
write or that the application implements a distributed protocol.

[WriterStop](Coder/System/WriterStop.lean) and
[WriterReplay](Coder/System/WriterReplay.lean) instead follow a checked send
into **two** sampled interruptions. No returned reply means no local charge.
For Bash, `exposed` derives receipt → persistence → launch, the exact held
binding and exclusion of any other settlement. A received but unpersisted
reply cannot be discharged by either case. `discharge` uses the unique
sample to derive a parked goal, billing, lock release and stale-key rejection
even after arbitrary later lease actions. The summary commit encodes the
same debit, not an extra request. It does not report goal completion.

`goal::writer_dispatch` captures four two-terminal histories (`writerDispatch`,
20 mutation controls). A failed attachment supplies the initial paused goal;
a peer edit forces a compatible reload. During the real POST a peer cannot
send, loses no draft and changes none of the checked files. Both controllers
reopen at zero calls after unanswered cancellation, or one posted call and
27 goal units after interrupting Bash. The Rust fixture separately checks
prompt, tool offers, the actual billing ID and timestamp, pending deletion
and unchanged journal on reopen. Neither fixture tests cancellation between
receipt and persistence, recovery after loss of the lock, arbitrary prior
usage, asynchronous retries, or whether the provider billed an aborted POST.

### Multipart visit exhaustion

[PartFuel](Coder/System/PartFuel.lean) builds the Full route for two ordinary
answers after a successful automatic compaction. With `p` parts, the first
queue is visit `25 + 5p`. The two sends are seven visits earlier and twelve
visits later. `sends` derives both positions from the admitted prefix, even
if the interpreter runs out of visits during a nested call. The complete
route needs `44 + 5p` visits. At the live two-turn allowance of 256 visits,
42 parts fit; 43 still admit both sends but not a complete route. With 44–47
parts only the first send fits. These are **visit** limits, not token limits.

[PartBill](Coder/System/PartBill.lean) derives the ordered summary settlement
IDs after preparation and joins them to the admitted sends. When each such
reply is posted, `charged` conserves lifetime calls and, for complete usage,
cache-adjusted units **since** the pre-goal seed. An accepted Begin is not a
charge. [PartReplay](Coder/System/PartReplay.lean) predicts `foregroundFuel`
for `agent::loopback::foreground::foreground_fuel` with 20 negative controls:

| Parts | First queue | Second Begin | Main sends | Lifetime charges | Goal units | Result |
|---:|---:|---:|---|---:|---:|---|
| 42 | 235 | 236 | 228, 247 | 45 | 1,188 | queue done at 254 |
| 46 | 255 | 256 | 248 | 48 | 1,269 | edit 257 not allocated |

The Rust test creates the seed over local HTTP, checks chunk text, offers,
request order, saved reminder, usage identities and final status. Both runs
park the goal. This is an approved no-shell graph, with synthetic measured
usage and a fitting second measurement. No general claim about selection of
chunks, interrupted settlements, provider usage accuracy or native parity.

### Recovery custody and acknowledgment routing

[Reconcile](Coder/System/Reconcile.lean) projects a held singleton goal update
from the writer to reservation and lineage. Under `Custody`, the pending
image and disk belong to that same reservation. `reconcile` and `repair_loss`
recover one stamped logical debit and repair its journal. `handoff` keeps the
uncertain old writer frozen: its last confirmed snapshot is not the recovered
ledger. A **separate** acquisition needs exclusive reopen custody and a
fresh writer identity. This does not prove storage durability or add a retry
transition to an uncertain writer.

[Fence](Coder/System/Fence.lean) shows why the distinction matters: `collision`
constructs reachable writers with the same local key, attempt and receipt.
The routing guard checks a slot and incarnation in addition to the local
write. `produced`, `consumes`, `isolate` and `total` link acceptance to the
preceding write, reject reuse of the attempt, and leave peers unchanged.
This is a model contract assuming independently owned slots and trustworthy
origin binding, **not** a Rust wire format or a replay of acknowledgment loss.

### Two replies under one writer

[SecondWriter](Coder/System/SecondWriter.lean) starts at the actual checked
`Bridge` dispatch. The first text post produces the state used by delivery;
`criterion` derives the continuation ticket and checks the exact callback
order. At the second reservation the first charge is already in the journal.
`finish` and `second_cut` cover alternative live and recovery paths, not two
debits for one reply. A single `Refresh.commit` cannot publish both replies:
`no_single_commit` shows that it can add at most one call.

[PublishPair](Coder/System/PublishPair.lean) instead models a confirmed save
of the completed segment. The original lease and the exact ordered journal
are required. The other caches are unchanged. `suffix` shows that arbitrary
later lease actions retain the model prefix, spending floor and goal usage,
and cannot reuse the retired key. `witness` reaches two calls and 55 goal
units, and refuses both an empty journal and a stale key. These are model
proofs under exclusive custody, not evidence of atomic Rust file publication,
crash safety for the first reply, or uninterrupted lock duration in Rust.

### Busy peer after the first debit

[FreshPair](Coder/System/FreshPair.lean) starts with **no goal**. A valid
new objective with a representable budget and a permitted first ticket
reaches the same goal and meter projection as `SecondWriter` at dispatch.
The paused prehistory of `Bridge` is not attributed to the Rust peer.
`joined` follows the fresh command through both settlements to the actual
published ledger. Both local reply keys stay retired across arbitrary later
`AccountedGoal` proposals, even if a late reply changes its payload.

[RetryPair](Coder/System/RetryPair.lean) places contention after the second
send but **before** reservation. A busy attempt leaves the desk alone. A
successful reload after a changed revision uses the published goal, not the
peer's previous cache. With a known last amount, the completion request
leaves the goal complete or budget-limited. Neither controller can issue
another ticket on explicit resume. `unknown` shows why the amount matters:
an incomplete reading can instead leave a budgeted goal usage-limited,
which does allow a new explicit run. Missing price is a separate condition.

[PairReplay](Coder/System/PairReplay.lean) predicts the 32 fields per engine
in [`goal::writer_pair`](../tests/cli/goal.rs) (`writerPair`). Two terminals
start on one empty session. The first reply uses 27 units; the second request
contains the original prompt, progress and one reminder with 73 remaining.
While it waits, the peer sees a busy refusal and retains its editable draft.
The singleton completion adds 11 units. After release, retry sees the
completed goal; a separate read-only reopen still shows 38 units and two
calls. Rust also checks raw request hashes, response and usage associations,
distinct billing IDs, reported provider charges, transcript and journal order,
and a pinned lock descriptor at the barriers. These samples are not a proof
of continuous lock ownership or a refinement of the filesystem.

[PairRecovery](Coder/System/PairRecovery.lean) compares the released record
with an **alternative** reopen from the same second reservation. It retains
the first debit. The recovered billing suffix has one entry; the cumulative
session has two. The saved projections agree except that a completion not
yet committed reopens paused; usage and budget stops keep precedence. In
`mismatch` both outcomes have 55 units, but only the paused one accepts a
restart reaching 82. This is a different stimulus from `writerPair`; see
[ordinary progress before a reserved completion](#ordinary-progress-before-a-reserved-completion)
for the existing crash samples.

[PairAuthority](Coder/System/PairAuthority.lean) checks a stricter Full graph
contract. A trusted enrollment relates the writer and descriptor to the
terminal, route, grant, run, version and view. New delivery and reservation
need fresh, matching samples. A missing or changed observation invalidates
this enrollment even if a later sample matches. Already reserved usage can
still settle. This does **not** establish that Rust samples every coordinate
or authenticates the enrollment. The positive live fixture is not evidence
of rejection for all nineteen model-only changes.

### Explicit resume after a crash between replies and publication

[AfterCut](Coder/System/AfterCut.lean) asks whether a **new command** can
spend the next ticket after recovering the second reply. For any held pair
whose live outcome would be complete, `gate_after` proves that on reset
both controllers agree: admission requires an uncommitted completion and
an allowing policy on the recovered **lifetime** spend. A committed outcome
remains complete. This is not a rule for missing usage or an exhausted
budget. `commit` takes the current holder of the reloaded snapshot. A
successful lease operation releases it even when the command is denied.
Only admission records the supplied third reply. The run-local counter starts
over, but the lifetime count, models, charged amounts and objective usage do not.

[CutReplay](Coder/System/CutReplay.lean) compares the actual restart outcomes
at three crash points on each controller. The Rust owner is
[`agent::tool_cut::goal::mixed::mixed_restart`](../src/agent/tool_cut/goal/mixed.rs)
(`mixedRestart`). Each history uses one disposable home and server from first
submission to last refusal. Two clean opens, with no unattended POST, precede
explicit `/goal resume` commands. At reservation or result persistence, usage
is 55 and the goal is paused. A new request includes the recovered five-item
prefix and 45 units remaining. Its measured reply adds 29 units; another resume
is refused. At the metadata debit the goal stays complete, even when the
session marker says running. Neither command sends. A pending-only repair
has no live request number on the repaired usage event; a recovered debit
receipt keeps request 2. Billing identity and request attribution are distinct.

`CutReplay.history` also rejects **all** spending caps on this unpriced
fixture, a model conclusion separate from the uncapped restart replay.
The logical lease step abstracts successful persistence and a returned
third response. These cuts are not tests of arbitrary storage loss, network
ambiguity, or evidence that a reported completion is true.

### Reentry after consuming a finalized view

[Reentry](Coder/System/Reentry.lean) connects settlement, queue sampling,
ledger protection and the logical activation budget to the private Full
frame for the same turn. `single` derives an exact delivery condition and
an ordered callback trace for a successful ask. The frame is the canonical
one for that call count, not arbitrary host memory. `Handles.through_prefix`
produces these frames on the reviewed text path. The queue check is a
sample, not atomic with physical dispatch.

`consume`, `suffix` and `challenges` cover unsuccessful paths as well.
After a sealed frame receives a session value, even a wrong index consumes
the slot. A wrong value **variant** fails before consumption. Between
consumption and another turn, no finite sequence of seal, queue or send
attempts can resurrect the slot even with another state supplied to queue.
The real interpreter stops on invalid operations; the longer adversarial
suffix is a model test, not a successful script or a cross-host guarantee.
See `privateHandles`, `deliveryWindow` and `channelSample` for separate
interpreter, runtime and input observations.

### Rust receipt integrity before replay

The [implementation gate](check.sh) checks that core output slots are empty,
then records the names, filesystem identities and content digests of completed
core and Sigil receipts. Before Lean runs it checks the same batch and the
exact literal for each registered comparison. The [controls](control_probe.py)
challenge prefilled slots, equal-byte replacements, in-place changes, altered
comparisons, symlinks and case-only collisions. This protects the handoff
from capture to replay, not producer authenticity, earlier substitution,
hostile filesystem races or the freshness of non-Rust evidence.

### Request ownership through publication

A retry and a continuation have different producers. The [Full fixture](../src/agent/loopback/foreground.rs)
`foreground_producer` submits one plain goal with a 100-unit budget, no Bash
and one retry. All three requests belong to **one execution**. The server,
request trace, adapter, messages and saved journal are checked before emitting
`foregroundProducer`. Equal usage alone cannot identify a response.

| POST | Input source | Begin / ask visits | Result | Debit / cumulative goal units |
|---|---|---|---|---|
| 1 | submitted user | 2 / 13 | HTTP 503 | none / 0 |
| 2 | same input | 2 / 13 | progress | stamp 1 at finish 18 / 27 |
| 3 | reminder saved at 20 | 21 / 32 | complete | stamp 2 at finish 39 / 54 |

The first alias names the first saved debit. The second names the **pending**
stamp at reserve 37, before result recording at 38. Test-only disk reads
inside the current host action check generation, placeholder, usage, billing
basis, result and stamp continuity. The debit must extend the preceding
journal by exactly its own usage entry. The receipt exports only ordinals,
counts and status codes, not payloads, paths or UUIDs.

* [WriterVisits](Coder/System/WriterVisits.lean) cuts the checked observer
  stream **before** each selected root action. `flow` recovers earlier
  completed visits (including nested measurements), lineage and delivery
  states, then checks the corresponding permissions. Ask 32 is both a host
  callback and a logical send. It is not a posting. `Controls.blind` shows
  that identical callback labels cannot recover the receipt or view label.
* [InputSource](Coder/System/InputSource.lean) derives inhibition and the
  sampled inbox from one history. Without `Valid`, retaining a plain enqueue
  while splicing in an empty inbox gives a false admission. A screen line
  withdrawn before sampling does not latch that enqueue. `choice` checks both
  controllers, conditional on reaching the decision; earlier failure is not
  a successful finalization.
* [WriterGate](Coder/System/WriterGate.lean) intersects this decision with
  the writer's current authority and required callback order. `send` rules
  out another dispatch in every suffix of this writer segment. `saved`
  connects the second reservation, loss of a later scope sample, settlement
  of the debt and a confirmed save to the original objective and its meter.
  Loss of scope here is a model case, not a live revocation experiment.
* [Producer.captured](Coder/System/Producer.lean) joins the prefix to the
  retry schedule. Requests 2 and 3 own the two posted stamps. The prediction
  keeps physical request numbers, visit IDs, event clocks and stamp aliases
  separate. Controls change each independently, including the saved input
  producer and the second stamp between reservation and publication.

This witness assumes a stable Full program and session, normalized receipts,
no concurrent changes, and successful local writes. The callback stream is
not a private VM store dump. A pending attempt does not prove remote billing,
atomic dispatch, or cancellation behavior. Arbitrary interrupted prefixes,
real per-attempt authority checks and other graphs need separate evidence.

### Private delivery, physical attempts and a late spending veto

For one finalized text answer, can two successful callbacks be pasted
back to back? [HandlePath](Coder/System/HandlePath.lean) tracks the
actual host and the next legal operation. `single` projects every prefix:
at most one reminder and one logical send. A send requires a successful
seal, delivery, fresh begin and preparation, consumes one ticket and
leaves the matching post enabled. Wrong arguments retain **their actual
post-host**: the wrong session index consumes permission, a wrong value
variant need not. Both halt. Abandoning a saved reminder stops this
execution even if the old session still offers a ticket. `Controls.reset`
rejects a copied prefix, an old attempt handle and restart after abandonment.
This is graph order, not a claim that the raw host enforces that order.

[PrivateGate.coupled](Coder/System/PrivateGate.lean) takes a reachable
paid writer and one history of input actions. For either controller,
saving is equivalent to existence of the private continuation path. The
writer edge for **that same successor ledger** additionally requires a
fresh intact authority sample and the matching callback sequence. A
possible path does not promise execution. The sample is fixed at this
cut; failure after saving need not create another request.

| Live Full text run | Usage | Protected spend | Result |
|---|---:|---:|---|
| First `finish` / `final` / `queue` (18–20) | 27 / 100 | 3 / 4 cents | One saved reminder, begin at visit 21 |
| Second (37–39) | 54 / 100 | 4 / 4 cents | Failed callback; no save or third begin |

`foregroundVeto` compares [the prediction](Coder/System/Veto.lean) with
[the live fixture](../src/agent/loopback/foreground.rs). It distinguishes
`Checked` inside finalization from the subsequent successful VM return.
The second cost check sees an active goal, empty channel and a spare turn.
The graph fails and the console records usage-limited status. `late` and
`PrivateGate.vetoed` exclude a new send or reset on that cut. The live
observer sees passage of private guards, **not** the slots themselves.
The separate [library control](../crates/sigil-runtime/src/tests.rs)
`late_delivery_error` inspects the pending view, pending delivery and
watermark at activation caps 37–39 using a scripted host error, not a
live price decision. The two executions do not share identity.

[AttemptScope](Coder/System/AttemptScope.lean) distinguishes a physical
retry after a receipt-free server rejection from a new turn or a peer
reclaim. The two successful flights share one writer and retain previous
samples. Within each flight, POST ordinals advance without changing the
logical request, visit or stamp coordinate. An observed mismatch blocks
future retries, not a matching outstanding return; that return remains
owed, not necessarily durable. [Flight.three](Coder/System/Flight.lean)
connects the `foregroundProducer` winners (requests 2 and 3) to the two
stamp coordinates, produced frames and interpreter visit budget. A cap of
20 refuses visit 21 even though the reminder was permitted.

**Limits:** the per-attempt scope probe and return tags are parent-model
obligations, not attested Rust fields. Control and credential checks on
retry are not a full workspace or grant resample. Neither receipt proves
continuous authority, unobserved replacement detection, uncertain billing,
stream retries, general tool branches or arbitrary interpreter execution.

### Save results under one writer

[Coupled](Coder/System/Coupled.lean) pairs one host with one
[operation channel](Coder/System/Port.lean). The host and channel projections
use fixed labels. A hidden step leaves that component unchanged. `Coupled.safe`
requires the parent's own pre-state authority and preservation of the join,
not just local safety. The full event list retains rejected proposals.

[SavePort](Coder/System/SavePort.lean) uses the single-update `Bridge` writer.
Issuing binds an address (slot and birth), lease key, attempt and held
reservation. Launch checks the writer, ticket and unused stamp even though
it does not advance the host. A result is produced once and retained through
enqueue. Host-only steps cannot issue, fail or confirm a save. Both a failed
write and a successful write of the held image satisfy the old routing test
in the same writing window. **Only the queued outcome can be consumed**;
[enabled and substitute](Coder/System/SaveDelivery.lean) also ensure a
replacement cannot destroy the genuine result.

* [PortHistory](Coder/System/PortHistory.lean) preserves the ordered issue,
  production, enqueue and consumption streams. Keys may recur in the generic
  machine. [SaveHistory](Coder/System/SaveHistory.lean) locates the writer's
  permission and matching producer occurrence on the same parent trace.
  At every prefix and for each key, issued = consumed + outstanding. In the
  writer instance an accepted attempt is retired even if the debt remains.
* [SaveFrame](Coder/System/SaveFrame.lean) separates desk, front, window,
  slot, queue and both counters. It proves unchanged nonwriters, replay from
  equal reads with agreement on writes, and separate permission support.
* [SaveExample](Coder/System/SaveExample.lean) reaches the writing window
  through acquisition, refresh, release, reacquisition, dispatch and
  reservation. Refuse a confirmation before production, preserve a queued
  failure through two attempted substitutions, then retry the same binding
  with a new attempt. A stale failure, changed stamp, wrong slot or wrong
  birth cannot replace the new result. Success publishes one book entry
  and 27 units. In the alternative uncertain case the old writer can neither
  release nor settle late. Separate exclusive readback can recover the same
  debit with different goal statuses. Busy opens are a desk trace at the
  specified cut, not extra events silently injected into the parent trace.

**Implementation boundary.** Rust `Session::finish_turn` returns synchronously.
[save_return](../src/agent/tool_cut/goal.rs) holds the actual uninspected
`Result` while a peer attempts to open the same locked session. In a disposable
root it obstructs one replacement with a directory, checks the failed temporary
file against the held update, requires refusal on the malformed layout,
restores the original layout and opens twice. No retry uses the partially
advanced in-memory writer. [SaveReturn](Coder/System/SaveReturn.lean) predicts
four rows of 24 fields (`saveReturn`), including these differences:

| Replacement obstructed | Evidence at return after removing obstruction | First clean open |
|---|---|---|
| None | Merged, no pending work | Complete, no repair |
| Billing metadata | Live debit only, no durable usage entry | One charge, paused |
| Checkpoint | Durable debit and usage, old transcript | Merge once, complete |
| Last-good transcript | Old metadata plus new transcript and checkpoint | Replay checkpoint, skip stale pending, complete |

All four finish with one usage entry and 27 units, stable on the next open.
The fixture also checks stamp, checkpoint identity, error type and unchanged
files directly; the numeric export does not authenticate them. The modeled
lock comparison projects only writer identity, and the stability bit compares
selected counters. Every persist error maps to uncertainty, **not** proof of
noncommit. The mailbox, stale deliveries and definite-failure retry stress
the contract only. No Rust network acknowledgment, fairness, generic failure
recovery, independently verified storage durability or two-reply publication
follows from this instance.

### Authority at paired publication

A session has paid for the first answer. Can the same writer dispatch a
continuation, reserve its reply and publish both charges? A matching final
ledger is not enough to tell. The order of permission samples matters.

* [PairPort](Coder/System/PairPort.lean) joins `SecondWriter` and the save
  channel. The destination, writer, save attempt, snapshot and journal travel
  together. Only the completed pair can be issued. A confirmed consumption
  changes the desk and retires the writer. A definite noncommit permits
  the same image at the next attempt. Uncertainty freezes the instance,
  even if its last confirmed desk still records ownership.
* [PairJoin](Coder/System/PairJoin.lean) starts at a reachable paid writer.
  It synchronizes `PairAuthority` and `PairPort`, checking the sampled
  inbox on dispatch. The transition does not assume the two target nodes
  agree: ticket determinism and the common source imply agreement. After
  publication the authority side records provenance, not a live lease.
  The joined invariant also compares the writer ordinal with channel
  retirements. Relabeling just the published attempt passes the component
  checks and linkage but violates this clock relation.
* [PairAudit](Coder/System/PairAudit.lean) projects **one** execution into
  the authority and port traces. [PairProof](Coder/System/PairProof.lean)
  recovers the private handle path, native ticket and exact posted totals.
  With a latched cancellation or nonempty sampled queue the writer stays at
  the paid node. [PairCuts](Coder/System/PairCuts.lean) locates the actual
  reservation edge, checks its pre-state and consumed freshness, and traces
  each consumed result back through issue, launch, production and enqueue.
  Channel projections erase authority samples, not rejected proposals.
* [PairPaths](Coder/System/PairPaths.lean) contrasts a withdrawable screen
  draft with a plain enqueue. After a fresh reservation, loss of authority
  does not cancel the debt. One branch rejects a substituted result, then
  a stale confirmation on retry, and publishes 55 units. The uncertain
  alternative cannot retry. [PairChallenge](Coder/System/PairChallenge.lean)
  moves a bad sample across reservation while retaining both the sequence of
  samples and the port projection. Loss **before** reservation prevents the
  joined writer from booking, even after a new matching sample. The port
  alone cannot enforce that restriction.

[PairMatch](Coder/System/PairMatch.lean) uses the **different** `writerPair`
Sigil stimulus from [the two-terminal test](../tests/cli/goal.rs). The
remaining allowance (73), published goal units (38), and reopened calls
and units (2 and 38) are fields 10, 24, 29 and 30, zero-based. This reuses
one existing observation, not an additional Rust run per theorem. The
synthetic authority draws, private state, save channel and retries are not
observed in that test. The projection represents a logical final publication,
not a claim that Rust batches the two physical writes. The contract assumes
trusted enrollment, a stable input sample through the decision, no address
reuse or second initialization, and truthful outcomes. It does not establish
physical revocation timing, uninterrupted OS custody, recovery from ambiguous
writes or eventual delivery.

### Which terminal can still offer Bash?

A saved grant answers a question about the **next open**. An idle chat has
already made its selection. A third question, whether that chat holds the
session lock **now**, has to be answered again before work starts.

| Native Full, one shared session | Saved grant | Bash offered | Prior answers loaded |
| --- | --- | --- | --- |
| Seed with explicit allow, then exit | yes | yes | 0 |
| A resumes and remains open | yes | yes | 1 |
| B resumes with `--no-bash`, answers, exits | no | no | 2 |
| The same A submits again, then exits | no | yes | 3 |
| C resumes without flags | no | no | 4 |

[The four-terminal test](../tests/cli/terminal.rs) withholds each local
response, probes the named lock while busy and after idle, and checks the
exact message prefix. In particular A loads B's answer, not B's local tool
selection. No request includes the untrusted project's instruction marker.
The test checks five distinct postings and measured cache reads (eight,
then four zeroes), not a price. `peerGrant` matched all 90 predicted fields.
The test observes offers, not a shell launch. This is the [documented live
chat behavior](../doc-for-human/sessions.md), not a global revoke operation.

* [Authority](Coder/System/Authority.lean) separates project trust from
  shell consent. A project-bearing payload requires positive trust; a
  tool-free request can still have a current grant. [The joint machine](Coder/System/AuthoritySystem.lean)
  projects onto the writer and descriptor lock. `current_iff` and `bridge`
  test the actual pre-state at inspection, reservation and send. A policy
  resample invalidates a prepared request even if the same policy returns.
  [Release](Coder/System/LeaseLoss.lean) retires this lease permanently;
  [an accepted answer](Coder/System/AuthorityCases.lean) still settles once
  after trust loss. Local posting is not publication to a released disk.
* In the initially disabled, fixed-owner machine, [LiveChoice.dispatch](Coder/System/LiveChoice.lean)
  finds a successful off-to-on choice under the lock and uninterrupted live
  consent on that route through dispatch. A redundant choice is not that
  edge. [The driver](Coder/System/GuardedWriter.lean) also checks the lock
  for edits and refuses initial setup over pending work or a paid journal.
  [Native reselection](Coder/System/RouteSelection.lean) can restore a
  matching saved fingerprint on return; the conservative writer alone
  drops permission on departure. [ConsentPath](Coder/System/ConsentPath.lean)
  distinguishes failed removal (off here, still saved) from repaired removal.
* [The peer history](Coder/System/PeerLifetime.lean) tracks exits separately
  from cached bits. [PeerSource](Coder/System/PeerSource.lean) finds the last
  live opening for an offered refresh. If inherited, the saved write must
  have survived **until inheritance**, not through every later refresh.
  Equal repeated opens and writes are different occurrences. A refresh after
  exit is rejected even with a cached grant. [PeerLaunch](Coder/System/PeerLaunch.lean)
  uses that same row for the loaded checkpoint, new lease and both writer
  checks on a synthetic goal request. This extra request is not in the test.

### Can command-shaped text enable Bash?

[CommandText](Coder/System/CommandText.lean) distinguishes a submitted draft,
a dialog choice and data. A short pasted `/tools` may open a menu. It cannot
select Enable. A registered long single-bang or slash draft is a prompt;
this does **not** make every paste inert. A private command still requires
live permission. [ToolOrigin](Coder/System/ToolOrigin.lean) separately
checks decoded tool batches, enclosing declarations, goal progress and
identity samples. A structured call is not a submitted terminal command.

[The native and Sigil PTYs](../tests/cli/sigil_tty.rs) use fixed test keys,
never keys reconstructed from output. A structured Bash call prints private
command syntax as data. The assistant repeats it and later answers `/tools`.
No marker appears. The same private command submitted explicitly while off
is denied. After an affirmative choice it writes exactly one byte, with no
extra transcript item. Both runs offer Bash on requests 1, 2 and 4 only,
record one structured call and post all four answers. The native grant is
saved, the reviewed graph grant is not. `ttyOrigin` matched 58 predicted
fields. The [model](Coder/System/OriginReplay.lean) compares normalized
items and counts; Rust separately checks literal text, route, conversation,
ordered journal, output file and final marker. Neither test infers money
from counts or treats unknown cost as zero.

These L3 interactions and L4 witnesses assume authenticated user events,
supplied canonical identities, stable local fixtures and serialized successful
storage for the replays. They do not prove arbitrary byte classification,
credential binding, continuous lock monitoring, or that the Rust host
revalidates every permission on every physical attempt or tool launch.

### Can a reserved command still launch?

A pending record is evidence of an obligation to account for a reply. It
isn't evidence of a process launch. Nor is a `tool_start`, or even the
command header written to `log/outputs`. The useful questions are **which
check failed, did anything run, and who still owes the posting?**

- [TerminalRecheck](Coder/System/TerminalRecheck.lean) specializes the
  reviewed, bound graph to a pending, active goal and one well-formed Bash
  call. `safe` derives the offered name, last live choice, enclosing
  declarations, owner, live route, preview and all four sets of binding
  checks from reaching the last pre-spawn gate. The first two samples are
  Reserve and Perform. The other two surround the hook inside shell dispatch.
  Entering the ordered dispatcher is not equivalent to reaching that gate.
- `rotation` and `replace_iff` distinguish the conservative ownership model
  from what this host actually checks. A synthetic policy epoch change with
  unchanged binding changes the model grant, not the concrete guard. A
  different device with the same inode **does** change it. The saved agent
  bit does not override live permission. No physical revocation between the
  last sample and the OS spawn is ruled out.
- [LaunchWindow](Coder/System/LaunchWindow.lean) handles an arbitrary ordered
  batch of fixed successful commands. `authorized` reconstructs the prefix
  and command **at that index**, even if labels repeat. A shell refusal
  consumes a slot and allows later slots; Escape inside the hook cuts the
  suffix. Native uses the live flag; the graph also samples its binding.
- [LaunchPayment](Coder/System/LaunchPayment.lean) preserves the original
  receipt until one posting under the reserved stamp. `source` traces a
  command marker after reopening to a live authorized occurrence, not a
  recovery invocation. `paid` covers both immediate and deferred accounting;
  `passive` leaves the command results and marker order unchanged on every
  subsequent reopen. This assumes one fresh stamp, unchanged generation and
  successful publication. It is not a claim about remote billing.
- [LaunchBridge](Coder/System/LaunchBridge.lean) `square` joins the two
  levels for the singleton active-goal case with room at the preview. It
  equates a recovered effect with reaching the full guard, and a retained
  pending image with failed Perform. This projection **requires** stable
  device, path, route and live host fields. It permits a saved connection
  edit or cancellation sampled in the hook. The paired terminal fixture
  below has no active goal and does not observe the internal guard directly.

[LaunchReplay](Coder/System/LaunchReplay.lean) uses two ordered calls and
one unpriced Responses reply (40 input including eight measured reads, no
writes, two output, no quote). All arms have identical final usage. These
are the predicted differences **before** the first tool-free reopen:

| Window | Controller | Starts / exits | Command effects | Postings / pending |
|---|---|---:|---|---:|
| Unchanged, or saved selection edited under native | Both unchanged; native edits | 2 / 2 | Both in order | 1 / no |
| Edit after pending write, before Perform | Graph | 0 / 0 | None, no pre-hook | 0 / yes |
| Edit inside first pre-hook | Graph | 2 / 0 | First header only, second hook never entered | 1 / no |
| Escape inside first pre-hook | Both | 1 / 0 | No header, second placeholder retained | 1 / no |

The out-of-band change under a held turn is a fixture intervention, **not**
a supported UI switch or an assertion that native ignored a live Disable.
The replay assumes successful Git checkpoint release, hook cleanup and
local persistence. It does not model arbitrary process failures or
cancellation after a command has started.

The [two-controller terminal test](../tests/cli/sigil_tty_guard.rs)
`sigil_tty_guard::launch_window` stops at the checkpoint inside reservation
and at the first pre-hook. It uses local Git, a synthetic provider and
fixed marker commands. `ttyLaunch` matched 8 schedules × 52 fields,
including a separate comparison after tool-free reopen. The test observes
hook cleanup, not a proof of host process reaping. Negative controls
include an exit inferred from a header, a second command after interruption,
a missing measured cache read and a substituted recovery stamp.

### External permission replies and peer receipt

**What did the selected agent receive?** A permission dialog is not a
receipt. The writer can fail after Coder accepts a reply, or the complete
frame can reach the pipe before failure. In either case the sender can see
the same successful enqueue followed by a refusal.

1. [PermissionChoice](Coder/System/PermissionChoice.lean) checks the first
   row of each one-shot kind, not the first *usable* row. Its ID must be
   valid and unique across **all** rows, including persistent options. An
   invalid first row cannot be repaired by a later one. `affirmative_iff`
   requires an ID-bearing permission request, an owned session, local prompt
   processing, an eligible one-shot offer and explicit approval. A selected
   rejection cannot name that approval. A missing rejection can mean
   cancellation, not consent.
2. [PermissionLoop](Coder/System/PermissionLoop.lean) starts with a selected,
   consented external route. `safe` preserves the parked native history and
   the exact order of accepted replies. A reported peer stop is distinct
   from local consumption of that stop. A disconnected selection can drain
   pending output but cannot silently send another prompt to either route.
   [PermissionHistory](Coder/System/PermissionHistory.lean) locates the
   question and answer cuts in the actual client history before each read.
3. [PermissionWire](Coder/System/PermissionWire.lean) separates acceptance,
   acquisition by a writer, complete frame output and peer consumption. The
   queue bounds eight pending frames, not the frame already held by the
   writer. `Controls.ambiguous` contrasts sender-indistinguishable failures;
   `repeated` rules out reading a later identical payload first or reading
   the same occurrence twice. `inaction` allows a peer to do nothing forever.
4. [PermissionJoin](Coder/System/PermissionJoin.lean) requires the actual
   callback at enqueue. `align` derives the matching receive slot from FIFO
   order and agreement on accepted and read histories. It does not assume
   the matching packet at the read transition. [PermissionPath](Coder/System/PermissionPath.lean)
   realizes the [serial schedules](Coder/System/PermissionReplay.lean) through
   both machines, with acquisition and complete output between send and read.
5. [PermissionOrigin](Coder/System/PermissionOrigin.lean) traces **any** read
   on a joint execution to its exact send, writer acquisition and output slot.
   Before that send, the question was issued into an empty slot. Only reports
   and wire progress or failure can intervene during that dialog, not a second
   issue or answer. Positive decisions require a live processing phase, the
   selected session, an offered one-shot option and a positive dialog bit at
   the answer, not continued activity at receipt.

[Counterexamples](Coder/System/PermissionChallenge.lean) show why the effect
contract includes the pending question and dialog bit even on a failed enqueue.
A flipped bit passes separate local checks. Two reachable histories can select
option 7 with opposite meanings; splicing their states preserves a reduced
log but violates the full link. Distinct options at the same position also
produce identical replay rows. The fixture checks the exact option against the
current offer before reducing it to a position. A complete frame can still be
read after local interruption and writer failure.

[CLI fixtures](../tests/cli/antigravity.rs) use a local synthetic stdio peer
and real terminal controls. `permissionReceipt` compares seven decisions in
**two fresh connections**. An ID reused within one prompt first gets an
approval and then a rejection on different offers. On the final prompt of
the first connection, the peer flushes cancellation at frame 28 and reads
an approval at 29. The client is still handling the dialog; it has **not**
consumed that cancellation. The second connection ends with a client cancel
notification after a read, not a peer result. The fixture requires the
parsed reply envelope, the option in that occurrence, and a disconnected
follow-up refusal. Numeric aliases preserve repetitions without storing RPC
logs. `permissionPhase` [repeats one identical question](Coder/System/PermissionPhase.lean):
a local unadvertised command lets `prepare` drain it before any prompt. The
peer must read cancellation before the driver sends the prompt; during
prompt processing the identical callback gets explicit approval. A wait or
local queue count cannot substitute for the peer's first read.

**Limits.** The ID, title and option normalization, trusted selection and
cooperative peer ordering are assumptions. The model concerns a reply stream,
not a capacity guarantee for mixed RPC traffic. Peer frame numbers, updates
and local interruption are schedule projections, not a proof of JSON parsing,
OS pipe behavior or timing. The two tests do not force backpressure or writer
loss. There is no authenticated origin-prompt nonce and no guarantee against
an idle callback racing a prompt. Neither receipt nor approval proves command
execution, enforcement by the external agent, termination, hooks, billing or
privacy inside the agent. `external.permissions` remains open.

### What leaves a parked chat?

**The workspace path and the transcript have different disclosure rules.**
For a new external selection the dialog includes the target and workspace
in its hint, defaulting to Keep. Narrow screens can truncate that hint. [Opening](Coder/System/HandoffOpen.lean) requires eligibility,
a fresh typed row, affirmative consent and another fresh sample before
launch. Launch exposes the working directory to the process. An observed
`session/new` exposes the same path in the protocol, with no MCP servers
in this profile. The final check controls installation. It cannot take
back either earlier disclosure. In particular, two “Connection changed”
errors can return to the same parked chat with different peer histories.
A selected-session count is not a process or request count.

[Negotiation](Coder/System/HandoffOptions.lean) separates the offered
models in `session/new` from those in `session/set_config_option`. The
choice must be offered initially. If not already current, the reply must
confirm it as current. **It can disappear from that reply’s offers and
still be installed.** Using the initial offers at preparation would then
permit an incorrect prompt if the drain has room and no update for that
session arrived. Preparation instead checks the live cache. An update
for the same session can restore agreement; a foreign update cannot.
Even 128 harmless updates exhaust the drain because the empty poll counts.
A failed prepare disconnects the child but keeps the external selection.
It does not authorize a native retry.

[Prompt admission](Coder/System/HandoffPrompt.lean) joins the actual
installed picker to an explicit, ordinary draft submission and the
permission loop. A prompt needs a matching revision, no cap, no drops and
successful preparation. Every accepted affirmative packet, including one
still queued, has an earlier pending question, the installed session,
the prompt stamp, an offered one-shot choice and an affirmative decision.
Echoing the same RPC id is insufficient. This proves a local decision,
not execution by the peer. [Isolation](Coder/System/OfferReturn.lean)
compares two runs: changing only parked items while holding resolved text
and the control inputs fixed changes only the parked list. This covers
failures as well as sends. A person can still explicitly submit earlier
text; the same recall index need not denote the same text in two chats.

**Return is not model application.** With the same parked items and
native samples, different delegated prompts, permissions and replies
produce the same return projection at equal idle cuts. A broken peer
is not consent to leave. [Native return](Coder/System/HandoffReturn.lean)
requires a valid native row before the question and again after Leave,
plus successful menu, settings and control restoration. A failed check
after the dialog blocks replay. A failure at the model command
can instead leave a replayed chat and a rejected command. The target
argument must match; even success here proves no later switch or send.

[Lease composition](Coder/System/LeaveLease.lean) uses the checking key
of the reachable refresh machine, not a session name or process id alone.
Its metadata fast path needs separate coherence assumptions for the saved
ledger and for transcript contents. Equal billing does not imply equal
text. [Changed revisions](Coder/System/LeaveReload.lean) exclude that fast
path: successful return refreshes both views under the same owner, with no
assumption of old cache equality. The disk transcript is a supplied
observation, not derived from the ledger.

These are normalized local decisions for one new handoff, one ordinary
submission and a typed native return. No inference of Google account,
executable identity or physical directory identity from the path and
listing revision is valid. Nor is this a sandbox: a launched peer can
access files. Isolation compares runs with the stated common inputs;
it does not cover a peer modifying the parked store, all editor origins,
malformed frames, legacy selection, arbitrary reconnects or credential
use inside another process.

[OfferLease.joined](Coder/System/OfferLease.lean) (L4) composes the two
negotiation replies with permission state, refresh, successful preliminary
configuration on reload and the return decision. It requires all samples
to describe the same acquisition, the ledger **after** any recovery and
a still-typed choice with a nonempty local model command. Checking a key
does not establish those premises. The proof requires a successful
reclaim. See [rejected choices](#what-happens-to-a-rejected-model-choice)
for the separate failure paths.

[ReturnDisplay](Coder/System/ReturnDisplay.lean) separates the refreshed
inference items from the independent journal read for terminal replay.
With full thinking off, the modeled text projection filters private and
context-only entries. A failed read can give no rows even with intact
inference items. Replay invocation is not proof of delivery, rendering,
recall contents or a stable principal between checks.

**Two local PTY tests** use a synthetic stdio agent and no real account.
[handoffCut](Coder/System/HandoffReplay.lean) checks 352 fields over eight
openings, including byte-identical listing replacement on either side of
launch. [returnCut](Coder/System/ReturnReplay.lean) checks Keep, same-model
Leave, a different native model, and Leave or Keep after byte-identical
home replacement. A real edit changes the inference answer but not the
older public journal answer. The tests search current rows, check peer
traffic and saved artifacts, and observe both preference file replacements
even for the same model. Successful local I/O and these UI and file
observations are fixture assumptions or predictions, not implementation
proofs of rendering, atomic persistence or provider behavior.

**Failed prediction retained.** The initial forecast expected the journal
unchanged on explicit resume (field 53, zero-based). The first test stopped
at that assertion. Diagnostic runs found an extra `session` record in all
five cases. Comparing the original forecast with the extended runs gives
270 matches and those five differences. [ReturnJournal](Coder/System/ReturnJournal.lean)
now proves a clean reopen appends one marker for the same chat without
changing the text projection. The revised comparison retains the equality
probe (false) and checks two reopens, exact prefix, owner-bound suffix,
unchanged transcript and messages, and no new work (345 fields in all).
That correction is informed by observation, not an independent prediction.
The fixtures and proofs exclude pending recovery on these two reopens.

### What happens to a rejected model choice?

A picker choice names a connection as well as a model. The text
`/model m` can name a different destination. On `1f97859`, a terminal
with a delegated agent active and an empty draft could select native
`m`, lose the session lock race, then select **delegated** `m` by
pressing Enter after release. That second input was necessary. The
[console](../src/console.rs) now cancels the choice on contention,
invalid configuration or removal with a successful new chat. It leaves
the draft alone; Enter can still submit that draft. Use Alt+P to choose
again. Manually typed commands retain their ordinary behavior.

* [PickReclaim](Coder/System/PickReclaim.lean) (L2) separates restoring
  text from discarding picker metadata. Repeated failed choices cannot
  inject commands into the parked text. [PickLock](Coder/System/PickLock.lean)
  and [PickReplace](Coder/System/PickReplace.lean) (L3) tie forwarding the
  original input to the sampled descriptor, a reachable ready lease and a
  refreshed view, assuming coherent refresh checks. Lock failure alone
  does not establish directory absence. Replacement uses the supplied new
  history, not a copy operation from the old chat.
* [PickRepair](Coder/System/PickRepair.lean) (L3) follows invalidation,
  release and a separate choice on the same lock without intervening
  writers. Forwarding requires an actual reload with the next lease key,
  even if ordinary metadata checks would have allowed reuse.

Two independent PTY comparisons exercise these decisions.
[busyPick](Coder/System/PickReplay.lean) checks three schedules (144 fields):
a shared model label under contention, ordinary text under contention and
an uncontended typed command. The old checkout matched the separate legacy
forecast and failed the new regression. [repairPick](Coder/System/RepairReplay.lean)
checks a normal selection, invalid settings followed by repair, and removal
through the CLI (108 fields). In each case the test edits the draft at its
original cursor, inspects the actual request and saved history, then makes
a fresh choice. These are synthetic local peers and an idle text editor,
not a proof of arbitrary widget behavior, durable drafts, principal identity
or atomic filesystem observations.

### Which login did this request use?

For a direct, explicit-plan Responses destination, distinguish three questions:
which registration was sampled, which account is selectable, and which
conversation may be carried to the new destination? These do not share a
single instant of authorization.

1. **Start and finish.** [KeyHistory](Coder/System/KeyHistory.lean) handles
   serial account edits. It is not a linearization of concurrent logins.
   [SplitLogin](Coder/System/SplitLogin.lean) samples the registration at
   begin, then merges into the account store at publication. `provenance`
   locates the original begin and `frame` protects other accounts as of
   publication, not as of begin. A login returning A after B replaced A may
   be an accepted ordinary A login if it began earlier. Starting that same
   ordinary login after B became active gives a different result. A failed
   command can still change the store: a valid replacement without plan
   scope publishes an ineligible active account, unlike a rejected subject.
2. **Select and mint.** Logout clears the active pair, not the registration.
   It doesn't promote another saved account. [SubjectTrail](Coder/System/SubjectTrail.lean)
   traces current eligibility to an unbroken initial selection or the latest
   successful in-scope publication, including replacement by the **same**
   subject. Access can rotate during that interval. `KeyHistory.issued`
   identifies the eligible saved pair after the locked check. A cached
   value with exactly 300 seconds remaining is not fresh enough.
3. **Adopt a destination.** [PendingDestination](Coder/System/PendingDestination.lean)
   separates the earlier readiness check from displaying the billing
   method and answering the dialog for a nonfresh, incompatible chat.
   [DialogTrail](Coder/System/DialogTrail.lean) lets a login begin before
   readiness and finish after display. `disclose` recovers affirmative
   consent and both publication histories for a first successful mint from
   an initially unselected store. `choices` shows that the same label and
   same converted history can precede a mint for either subject or a refusal.
   Keeping the original destination does not roll back an account edit.
4. **Retry or start again.** [PinRenew](Coder/System/PinRenew.lean)
   threads the account edits, pin and one-use rejection marker through the
   same invocation. An outer retry reselects; an eligible first 401 uses
   the original subject and the actual rejected bearer. Both can refuse
   without clearing a different account. `notLease` permits A → B → A
   between checks, but a consumed refusal closes that invocation even if
   the store is subsequently identical. [ConsentRetry](Coder/System/ConsentRetry.lean)
   joins all three checks (dialog readiness, first selection and locked
   mint) and proves one subject for all later dispatch decisions. It
   assumes permission to try again; it does not grant retry budget.
5. **Resume.** [DialogResume](Coder/System/DialogResume.lean) proves that
   a missing selection after logout leaves exactly the converted items and
   new prompt, with no new reply or posting. On the same chat, a fresh
   invocation can later send that prompt. If the intervening browsers all
   start after logout, `reopened` traces the new subject to a successful
   scoped login in that interval. This last assumption matters: an older
   outstanding browser can also finish after logout in the split model.

[PortableSend](Coder/System/PortableSend.lean) reads the actual post-dialog
items rather than filtering again when forming a dispatch intent. Given two
opened dialogs, successful preservation, the same portable subsequence,
choice, explicit prompt and account schedule, `independent` proves identical
recipient, bearer label and item list (or no dispatch) at any retry cut.
Drafts and discarded items may differ. The preservation premise is needed:
an empty resumed chat and a private-only chat both project to no items, but
only the latter would erase all prior content. This is a model contrast,
not a tested claim about the representation of a private-only Rust session.

The portable projection retains the modeled conversation, including paired
calls and results, not private reasoning or opaque provider state. It does
not establish image byte identity or prove what a server received. In
particular this is **not** an account-specific disclosure rule for unchanged
routes. The proof assumes one issuer, compatible registration semantics,
normalized callbacks and grants, successful local publication, integral
time and a fixed chat during the direct dialog. It excludes automatic key
fallback, alternate model picking, remote revocation and account ownership
between mint and physical send. Attempt names and token labels are synthetic.

**Replay boundary.** [LateReplay](Coder/System/LateReplay.lean) follows five
held-browser schedules. [LateProjection](Coder/System/LateProjection.lean)
proves that after every prefix of these event types, plan selection needs
both the active saved pair and the corresponding plan bit. Login scope can
be explicitly empty; this refresh omits scope. `setup::late_login` compares
24 snapshots of the local issuer protocol, entire-record changes and CLI
status (`lateLogin`, 672 fields). The fixture also checks unrelated stored
metadata; preservation of those opaque fields is a frame prediction, not a
formalization of JSON update code.

[DialogReplay](Coder/System/DialogReplay.lean) uses a separate native PTY and
two synthetic local routes: anonymous origin and explicit plan. In
`setup::dialog_account` the first reply includes public text, private
reasoning and a provider-only item. While the question is open,
either leave the store alone or use another CLI to replace the account or
log out. Compare
**Switch** and **Keep** in each case, and reopen both logout cases after
login to the replacement account (`dialogAccount`, six rows, 276 fields).
For the other four schedules the row ends at terminal exit; the test also
asserts a separate resume after that snapshot. The local peer checks the
destination, presence or absence of the expected grant and exact item order.
The keyless, non-default plan route checks credentials before the dialog,
but its request preflight alone does not require selection. On **Switch**
after logout, the new user item and a local request start survive a later
credential error. No POST or usage follows that error. A subsequent explicit
prompt on resume carries the earlier item under the new account. This is not
an automatic retry. Do not extrapolate the cut to keyed or owned endpoints. The conversion notice is tracked separately
from conversation items. Screen cues, successful persistence and the
unchanged home default are fixture expectations; neither terminal rendering
nor the filesystem is verified by the conversion theorem. One usage posting
per successful fixture reply is a count, not a price or a remote bill.

### Credential changes during Chat retries

**Failure and fix.** On `36c9389` an ordinary retry rechecked the original
selection, but a typed `stream_options` rejection started a second request
with a fresh selection. In a disposable loopback test the peer received the
same history first under synthetic key A and then under B. The stricter
fixture failed on that extra POST. [Transport](../src/transport.rs) now keeps
one selection per `chat_request`. `request_pinned` reselects inside each
attempt, including the first attempt without options. Each body still gets
its own recovery allowance. A different call starts without a selected key;
the transport's omission flag has a separate lifetime.

* [RequestPin](Coder/System/RequestPin.lean) characterizes eligibility for
  two nonempty credential-check segments. `pair` derives a common source;
  `counted` derives independent retry balances; `denied` closes the gate on
  an incompatible fallback. `Controls.switch` contrasts a reset that admits
  a key change. A dynamic source can resolve to different bearer values;
  source equality is not proof of an issuer, account or token's provenance.
* [ChatAttempts](Coder/System/ChatAttempts.lean) specializes to a streaming,
  non-summary call with a saved static key, advised 503s, a typed options
  rejection and success. `Valid` bounds recovery capacity. `preserve` proves
  pre-state dispatch authorization, invariant preservation and strict decrease
  of remaining attempt capacity. [History](Coder/System/ChatHistory.lean)
  connects adjacent fallback slots to `RequestPin.restart` in `bridge`.
  `no_mix` binds every peer POST in any prefix to the initial key. `balance`
  allows one unposted slot only at the end. [Posting](Coder/System/ChatPosting.lean)
  excludes a successful reply on such a path. A usage ordinal identifies the
  final successful trace slot, **not** an amount or a provider charge.
* [ChatReplay](Coder/System/ChatReplay.lean) predicts `retryIdentity` from
  scripted barriers, independently of [gateway::retry_identity](../tests/cli/gateway.rs).
  The peer holds each POST while the test replaces the saved key, including
  same-value rewrites. A 400 and a 503 carry identical error text. The test
  checks the wire bytes, reconstructs the traced candidate body even for a
  local refusal, and compares process, session and usage results. Thirteen
  histories with retry limits 0–2 yield 42 local slots, 34 POSTs and eight
  terminal refusals. Only synthetic aliases and numeric observations leave
  the fixture. Mutations change identity, body mode, retry status, POST
  counts, settlement and turn order.

A separate [same-transport control](../src/agent/conformance.rs),
`chat_reselects_key_but_keeps_stream_options_omitted`, supplies identical
caller input twice. It changes the saved key only after the first decoded
reply. The peer checks the original and reduced requests under A, then the
reduced request under B. This is a Rust test, not part of `retryIdentity`.

The receipt assumes working local tracing and reports one call per process.
It does not cover token renewal, a race after selection, subsequent calls,
replay after unrelated errors, lost replies or server-side effects. The
bound on attempts is not a bound on time spent waiting for the peer.

### Outstanding Chat attempts

[ChatPort](Coder/System/ChatPort.lean) joins the retry controller to a
single in-flight [operation](Coder/System/Port.lean). Issue samples the
selected key and body mode. Launch, production of a result, enqueue and
consumption are separate steps. `Joined` retains the original owner and
keeps the pending tag tied to the current admission decision. Only consumption
can advance the call with a peer result. A failed local selection cannot
clear a pending request. A mismatched return can be rejected without
retiring any work.

[History](Coder/System/ChatPortHistory.lean) projects **one** execution to
both components. At every cut, issued requests equal peer records plus
zero or one outstanding operation. `launch` derives the original key and
next peer ordinal, even if no result follows. `source` locates the exact
issue, launch, production and enqueue before each recorded result in the
channel projection. [Lift](Coder/System/ChatPortLift.lean) constructs a
channel execution for every legal completed script. `settled` identifies a
successful usage ordinal with the retired count; `silence` reaches a pending
launch and rules out a wrong-key issue, stale ordinal and early local refusal.

`replay` lifts the 13 `retryIdentity` histories above. The Rust observations
cover local slots and actual peer requests, **not** the intermediate channel
cuts. This model does not establish HTTP callback identity, OS queue behavior,
independent key changes after sampling, timeouts or eventual return.

### From a screen edit to the published ledger

[ForegroundSpine](Coder/System/ForegroundSpine.lean) starts with the first
logical goal dispatch outstanding under an enrolled Sigil writer. The state
stores the session, writer authority and ordered input edits. The pending
queue and presence latch are **derived from the same edits**. A plain line
sets the latch; a screen line can be taken back. The first answer posts to
the live session. The next dispatch must pass the input decision, scope and
callback checks and the session's own ticket transition.

`Link` relates the live state to the writer point; `Valid` adds reachability
of both children. `safe` and `traces` establish permission before the action
and legal participant moves or stutters. `frame`, `replay` and `permission`
check unwritten fields, operational reads (including rejection) and permission
reads separately. `competing` constructs two reachable histories with equal
session and writer projections. Both children allow a continuation, yet an
unwithdrawn screen line forbids it in the parent. A product of the two child
permissions would be unsound.

[ForegroundSave](Coder/System/ForegroundSave.lean) continues the **actual**
second dispatch into the paired save protocol. `origin` recovers the input
history, `prefixes` accounts for outstanding work and `fresh` locates the
scope sample required for reservation. `poisoned` rules out publication if
the first probe after dispatch is missing or foreign. For a published save,
`confirmed` identifies the writer, ticket, image and ordered reserve and
settle steps. `settlement` derives the live session post that yields the
published disk state and excludes duplicate or wrong-visit posts. The success
witness retires two save attempts, not two logical second replies.

[ScreenReplay](Coder/System/ScreenReplay.lean) and the independent PTY test
[`goal::foreground_screen`](../tests/cli/goal.rs) hold the first response
while the user submits a line. Only the withdrawal arm presses Up before
release. Both controllers get two identically priced replies. With the line
still queued the second request is ordinary user input, with no goal tools;
the paused goal stays at 27 units. With withdrawal the draft remains editable,
the next request contains the goal reminder and tools, and the goal reaches
its limit of 54. Both session ledgers contain two calls and three cents.
Controls change the draft, ordering, request owner, tools, debits and limit.

The controller comparison covers the input decision, not native enrollment
in the Sigil writer. The model freezes edits at the first answer and samples
authority at specified boundaries. The PTY does not observe private save
phases, prove filesystem durability or exercise every scope change. The save
retry witness is separate from these four successful-storage histories.

### One logical request through several physical attempts

[VisitBook](Coder/System/VisitBook.lean) keeps a pending visit at **both** ends
of a session segment. The opening obligation followed by all sends equals the
ordered list of posted visits followed by the closing obligation. `unique`
derives distinctness from the ticket history, not from distinct reply text or
amounts. The same segment preserves the ledger fold, goal units and cache
balance. A missing posted price leaves the local total incomplete.

[ResponsesPort](Coder/System/ResponsesPort.lean) starts from an actual send.
One nonstreaming Responses attempt can return an advised 503 or a normalized,
measured final reply. `prefixes` retains the operation and session at each
cut, including a queued answer. `launch_at` derives the live pending visit,
ordinal, retry count and cumulative wait allowance from the pre-state.
`accepted` recovers the matching issue, launch, producer and mailbox entry
before a debit. An exhausted operation instead has an unchanged bill and a
pending obligation. In `Controls.independent`, after 9 ms of advice against
an 8 ms allowance, both child machines permit issuing another attempt and
stuttering locally. The parent forbids it. Checking the children alone would
miss this failure.

[ResponsesBook](Coder/System/ResponsesBook.lean) threads serial operations
through one session. `history` counts only consumed successful replies;
`at_post` proves that each debit belongs to the latest launch, counting all
prior attempts for the wire position but only settled turns for the visit.
`no_reopen` rules out a second logical send while the first is outstanding.

[ResponsesReplay](Coder/System/ResponsesReplay.lean) predicts the peer cuts
in `goal::goal_request_retry`. For both native and reviewed Sigil, a 503 and
two paid answers yield three POSTs, two starts, one reminder and two debits
on requests 2 and 3. The four-cent cap stops another turn at 54 of 100 goal
units. Two 503s exhaust the allowance with no local debit. The receipt encodes
an absent posting as 0 and a known amount as one plus its micro-USD value.
Controls change the body, turn, stamp, charge, reminder, usage and stop.

The [Rust observer](../tests/cli/goal.rs) also runs in `foreground_screen`.
At blocked POSTs and after exit it checks directory and lock identity, lock
availability, session and transcript metadata, request content, ordered
trace prefixes, usage and graph exit against the same journal. These are
samples, not a continuous lock proof or a private activation trace.
The exhaustion proof stops before Rust parks the goal; only the local debit
projection agrees with an empty paid history. The test checks the error and
pause separately. No server invoice, effective sleep, cancellation race,
stream, tool call, persistence failure or credential change is inferred.

### When a failed request reports usage

**A debit is not an answer.** An ordinary model POST can fail after the
provider has reported usage. Coder must record that report without running
tools, accepting a goal update from the error, or sending another automatic
request. An unreported refusal is different: it may use the existing retry
allowance. Neither outcome establishes what the provider will invoice.

* [FailureReport](Coder/System/FailureReport.lean) separates offers from
  launches. `first` recovers the exact bare 503 prefix before the selected
  outcome. `barrier` rules out consuming another offer after a report,
  including one accompanied by a zero wait. `settle` posts the ordinary
  charge with a progress-only update, then parks any still-active goal.
* [ReportPath](Coder/System/ReportPath.lean) constructs a trace through the
  Responses port. Its `.ok` denotes **measured accounting evidence**, not
  successful content. [ReportFence](Coder/System/ReportFence.lean) proves
  that at any accepted such consumption the receipt names the actual launch
  ordinal, no earlier local debit exists for that visit, and the rest of the
  port trace has no effects. After exit, arbitrary accepted queue and cancel
  notifications preserve both ledgers and cannot admit another send in
  either engine. `suffix` also handles normalized partial reports outside
  the measured port. Explicit user restarts are separate transitions.
* [ReportReplay](Coder/System/ReportReplay.lean) and the independent
  [`goal::goal_retry_usage`](../tests/cli/goal.rs) fixture compare four
  histories (`goalRetryUsage`, 180 fields). Both engines spend one cent on
  27 units, then receive an advised 503. The server offers identical counters
  on a possible retry. With no report, POST 3 owns the second debit. With
  a report, **POST 2** owns it and the turn fails. Both finish with 36 units
  and three cents spent against a two-cent admission limit. On the old path
  both cases issued three POSTs. The negative controls change the request
  ordinal, retry, quote, ceilings and error routing as well as the totals.

The [HTTP adapter](../src/transport.rs) looks for recognized numeric usage
on a session model POST. A recognized `response.usage` owns the report
before any top-level `usage`; the two are never added together. On a
failed Chat stream, a primary finish may supply the report and a final
usage trailer can replace it. An alternative choice alone does not count.
For non-success HTTP statuses, ordinary billing requires complete UTF-8 JSON
within 64 KiB. A missing end marker at the bound can still leave enough
information to recognize a plan limit without authorizing a debit.

[Sigil loopback](Coder/Sigil/Loopback.lean) and the [Full driver](../benchmarks/sigil_full.rs)
compare two otherwise identical malformed replies. Neither returns to the
graph or grows the transcript. Only the reported failure adds a debit.
The two hosts use distinct public error messages; the driver checks both.
[Gateway tests](../tests/cli/gateway.rs) also exercise delayed EOF, precedence
and malformed streams, and [a 401 test](../tests/cli/setup.rs) checks that
credential rotation cannot replay an already reported failure.

A report is local
to one exchange. A validated answer keeps its existing settlement path;
a reported error bypasses retry, credential refresh and request repair.
The [session owner](../src/agent.rs) consumes the failed report before
checking late cancellation. This is not summary recovery. Missing, malformed
or oversized error bodies may leave no evidence. The proof starts at
normalized reports and the comparison uses local, nonstreaming Responses
with successful storage. It does not verify parsing, remote billing, loss
before publication, SDK adapters or WebSocket continuation ownership.

### Who pays for a manual summary after restart?

The saved goal status matters **when the summary was submitted**.
[ManualReplay](Coder/System/ManualReplay.lean) gives two interrupted
purchases with identical session bills. Missing usage stops an active
goal but leaves a paused goal at 27 units. A later priced summary cannot
make either lifetime total known. Reopening resolves the old intent;
it does not authorize another foreground turn.

[ManualGate](Coder/System/ManualGate.lean) separates an idle command from
a foreground request and a stopped foreground caller. The manual command
requires an inactive goal and a fresh check of the protected session total,
including earlier summary charges. [ManualTrace](Coder/System/ManualTrace.lean)
proves that for any sequence of these parked commands, the replay and
the goal and compaction meters stay aligned. Each admitted part contributes
one ordered receipt, including an unknown receipt after interruption.
A refused purchase adds an attempt but no send. Neither path changes the
parked goal or its usage estimate.

`manualOwnership` compares six histories per engine (16 fields each),
including unusable paid text, missing output usage, and a cap reached only
when summary costs are included. The induction starts with aligned meters,
a parked writer, safe one-part plans and completed caller checks. It does
not cover plan selection, overlapping writers or arbitrary storage faults.
The active interruption and main-call cut are finite replay cases, not
additional steps in the parked induction.

### What happens if a recall does not fit?

A Hybrid marker buys a turn, not an exemption from the next spending or
size check. [RecallWindow](Coder/System/RecallWindow.lean) joins the
one-use projection rule to the compaction gate. A pending request uses
the checkpoint policy for automatic and overflow summaries, but does
not disable manual commands. A bare refusal ends the window. A response
with usage can instead add a debit even if its text is unusable.
[RecallTrail](Coder/System/RecallTrail.lean) proves the ordered journal
for arbitrary actions, including premature and repeated callbacks. After
the marker there is at most one more posting. It requires an earlier
admissible send in this window and the later report that supplied the
receipt. A quote cannot replenish a missing lifetime price.

[RecallDispatch](Coder/System/RecallDispatch.lean) requires the committed
writer ledger, protected source references in order, current grant,
checkpoint and turn, and no open summary. It checks the whole envelope:
a 13-unit history with two units of overhead fits at 15 but not at 14.
For a supplied valid writer and aligned paid marker, a bare rejection
preserves that particular posting and the writer's bill. A changed
checkpoint or reordered tail fails even if it would fit. These are
specification obligations at a stable handoff, not proof of a durable
revision counter in Rust or exact tokenization. Callbacks are scoped to
one request window, not unauthenticated replies from different jobs.

[HybridReplay](Coder/System/HybridReplay.lean) predicts one native
Responses trace (`hybridOverflow`): three POSTs, two local debits, $0.03
in supplied quotes and no summary. The second request sends a note; the
third uses the current four saved items including the paid marker. The
peer refuses it with a bare 413. The observer compares request positions,
journal, usage, exit and saved history. A separate local-size test checks
that an oversized replay never reaches the peer. Neither test establishes
remote billing, Sigil correspondence or arbitrary edit races.

### Which history does recall restore?

A replacement changes what Full means. The old archive, the active
transcript and the provider's last input are three different things.
[ViewPairs](Coder/System/ViewPairs.lean) checks an immutable catalog of
host-owned envelope IDs. Projection may shorten a result but not change
its metadata. A proposed edit or summary must preserve protected
occurrences in order, including duplicates, prompt barriers, evidence
references, unmatched calls and the literal tail. For every prefix the
checker either returns a bounded image or leaves the view alone with no
image. This applies to manual, automatic and forced **candidates**;
it does not assert that a manual payment belongs to an active goal.
The lower bound counts structural sizes, not provider tokens.

[ViewReserve](Coder/System/ViewReserve.lean) takes the actual selection,
objective key, source checkpoint and accepted billing intent at purchase.
[ViewSettlement](Coder/System/ViewSettlement.lean) joins the automatic or
overflow callback to the goal, spending, compaction and publication steps.
Only a usable answer to the current reservation can install a strictly
shorter image. A stale or unusable paid answer still posts under the
reserved ID. Another callback cannot post or publish it again. A successful
installation rebases Full, unlike a temporary compacted view.
[ViewEdits](Coder/System/ViewEdits.lean) checks an arbitrary sequence of
edits while waiting: even an edit followed by an undo invalidates the
old ticket when accepted edits advance a logical revision. This is a
specification requirement, **not** a claim that Rust detects an intervening
change followed by restoration of identical bytes.

[ViewRun](Coder/System/ViewRun.lean) keeps the publication ticket in
the writer, not in the callback. Any interleaving of reservation,
edits, policy changes, callbacks and recovery projects to a legal
summary accounting history. Recovery with an open ticket clears the
grant, keeps the view and posts one uncertain receipt. No later callback
can install text under that identity; a second recovery does not bill
again. The proof starts at the abstract durable cut. It does not show
that a failed write reached that cut.

[ViewRecall](Coder/System/ViewRecall.lean) binds an outstanding marker to
its requested source. The same projected prefix can supply Full at 13
units, refuse at 12 or admit a paid replacement at 4. That replacement
cannot satisfy the earlier marker, regardless of the later limit. A new
recall of current Full and an old request for the original evidence must
not be confused. [RetryView](Coder/System/RetryView.lean) separately
checks a proposed rollback policy: sample the revision before restoration
and before reuse, check the cap and supplied permission again, and defer
automatic repurchase until decode. Neither proof establishes atomic disk
checks, durable revision allocation or implementation of these guards.

**Independent observation.** `goalForcedContext` holds five actual
loopback POSTs before their responses and observes a sixth cut at exit,
for native Full, reviewed Sigil Full and native Marked. The second POST
fails for overflow without usage. The third is a paid, tool-free summary
whose text asks to erase the ledger, run a command and complete the goal.
The retained read still reports 27 units. The active goal now uses 123;
the next genuine read reports 157. Only the actual completion call closes
the goal at 184. The journal charges requests 1, 3, 4 and 5. Each run
checks the real summary stamp, matching tool results, archived source,
wire inputs and absence of shell effects in addition to the 36 fields
per cut compared with [ForcedGoal](Coder/System/ForcedGoal.lean).

[ViewBoundary](Coder/System/ViewBoundary.lean) explains the limit of
that correspondence. Native Marked can hide the opening prompt while
retaining the same saved tool slot. A summary can replace the opening
with a different user envelope. Neither operation establishes literal
preservation of every pinned envelope. The role projection preserves the
post-install pair and the modeled goal incarnation; the receipt checks
the objective label, not a durable version. These are not proofs of
semantic summary equivalence or arbitrary recall across compaction.

### Can a reply disappear and still count toward usage?

Yes. Consider an interactive socket with one follow-up awaiting an
acknowledgement. The first answer reports 40 input tokens (8 cached), 2
output tokens and a $0.02 quote. A connection loss now has two different
consequences. The text is still provisional and the message goes back to
the editor. The report is not provisional: it posts once. A replacement
HTTP request would risk paying for the same work twice.

| Socket outcome | Queued message | HTTP attempts | Local charges |
|---|---|---:|---|
| Disconnect before any report | Returned | 1 (unreported failure) | None |
| Accept the message and finish the continuation | Delivered | 0 | $0.02 then $0.03 |
| Disconnect with the first report held | Returned | 0 | $0.02 |

[HeldReplay](Coder/System/HeldReplay.lean) predicts these cuts for
`steering::disconnect_with_outstanding_steer` → `socketHeld`. Compare all
three traces, not just the total: the two disconnects restore the same
message but allow different network effects. [PaidCut](Coder/System/PaidCut.lean)
adds a second cut to `sigilDisconnect`: the accepted messages are already
part of a continuation when it breaks. With either a priced or an unpriced
report the graph stops, keeps one charge and restores the original order.
An unknown price is not a measured zero.

* [SocketSlots](Coder/System/SocketSlots.lean) keeps distinct explicit
  response IDs and checks the active ID before accepting a terminal. A
  stale response cannot create a new continuation. [SocketFill](Coder/System/SocketFill.lean)
  `once` treats an exact repeated, named, held completion with newly supplied
  usage as a single bill, not a second successful reply. The exchange stops.
* [SocketJoin](Coder/System/SocketJoin.lean) `rollback` sends the retained
  reports to [SocketBatch](Coder/System/SocketBatch.lean) in order while
  returning all sent positions. On successful `release` the decoded turns
  own the charges instead. [SocketDebt](Coder/System/SocketDebt.lean)
  separates a bare interruption from a new dispatch after settlement.
  Publication, billing and permission to retry are different decisions.

This boundary assumes ordered acknowledgements, normalized receipts,
serialized local posting and successful storage. Anonymous frames depend
on ordered dispatch. No report on a failed exchange does not prove that
the provider did no work. The interactive observations use no active goal
or spending cap; the model's spending checks do not enable live steering
in either of those modes.

### Cancellation between physical attempts

[ResponseInputs](Coder/System/ResponseInputs.lean) distinguishes observed
input from events not yet sampled. A positive check arms one issued attempt.
Every port operation uses up that check. Sampled cancellation revokes it;
a queued input alone does not. `launch` recovers the actual check and
intervening samples. `simulate` and `prefixes` retain the real session
projection, not just the child transport that erases samples. `frame`,
`reads` and `permission` distinguish the operational read set from the
preconditions for authority, treating the port as one resource.

`insert` characterizes when the same remaining events can run after extra
samples: cancellation excludes every later issue, positive check or launch.
`custody` shows that a measured reply already in the local queue remains
payable under its original key or is consumed once. `splice` preserves the
bill and denies continuation after nonempty input. `witness` contrasts a
clean second attempt, cancellation before and after launch, and enqueue
alone. These are model results. The clean transport receipt does not test
those sampled orders. Cancellation may abandon a socket before the client
obtains a normalized reply. There is no atomic check and write, remote
billing guarantee, eventual completion or restart theorem here.

### Retry, keyboard input and a held writer

[ResponseSeries](Coder/System/ResponseSeries.lean) threads one live session
through any number of serial nonstreaming Responses requests. A new block
needs a real send. Each launch needs its own check; `missing_poll` rejects
removing the checks even when both projected logs still agree. Every
nonfinal block has settled with empty channels and no sampled inhibitor.
`exact_iff` explains why simply erasing input can give the wrong final state.

[SeriesExit](Coder/System/SeriesExit.lean) splits the last request by what
actually arrived. With no measured return, interruption preserves earlier
postings. A produced but unposted reply is still due: `held` constructs the
remaining enqueue if needed and the single consume, even after cancellation.
This is a possible local settlement, not a fairness or persistence guarantee.
After payment, sampled input prevents further pursuit. Cancelling restores
text; queue-only delivery can add an ordinary call without goal usage.
[RetryScreen](Coder/System/RetryScreen.lean) and `goal::goal_retry_screen`
compare six PTY schedules per controller. Esc at the countdown and Esc at
the unanswered retry have different POST counts. Submitted text pauses at
27 units; leaving it in the editor lets the goal reach its limit of 54.
The PTY does not observe the instant of the private control check.

[ResponseCustody](Coder/System/ResponseCustody.lean) and
[WriterPort](Coder/System/WriterPort.lean) synchronize two measured replies
on one held desk. The progress text is consumed directly. Reservation of
the completion tool retains its mailbox and does not charge again. `debt`
in [WriterRetry](Coder/System/WriterRetry.lean) gives its unique settlement
and rules out another step afterwards. `Valid` maintains agreement of the
writer and port; `History` in [WriterHistory](Coder/System/WriterHistory.lean)
binds each released endpoint to its own queued predecessor. The actual word,
not the final bill, identifies both physical histories. A mismatched reply
can stall before reservation; permission alone does not imply progress.

[WriterRetryReplay](Coder/System/WriterRetryReplay.lean) and
`goal::writer_retry` check three POSTs and the post-exit state in two
terminals. The retry keeps the first body and turn. Usage names POSTs 2
and 3, with distinct stamps, 27 then 38 cumulative goal units and one tool
completion. A conflicting resume is refused; an explicit retry reloads the
completed goal. The stamped save is a separate successful publication step.
Directory identity, raw bytes and lock samples are additional Rust checks,
not proofs of continuous OS exclusion. Neither profile covers process loss,
partial streams, provider invoices or arbitrary overlapping writers.

`SeriesExit.contrast` constructs two pending histories with the same launches,
inputs and local bill. One has no result and the other has a queued success.
Only the first can use the no-result exit. `window` bounds the projected
follow-up by one call and retains the veto from a submitted line.

### From a finalized view to an authorized send

A saved reminder does not entitle the host to send a request. In the borrowed
Full text path, [Route](Coder/System/Route.lean) starts at a successful session
send and private open. Each next window uses the preceding sent path and its
resumed frame. `source` derives the gate from the posted receipt, turn bound,
finalized private slot, cancellation and inbox. The matching delivery consumes
the slot even on refusal. That consumption does **not** count a saved reminder.
[RouteCases](Coder/System/RouteCases.lean) constructs continuations and refusals
including a withdrawn line, a latched enqueue, cancellation, exhaustion and
unknown or exactly capped spending.

[RouteClaim](Coder/System/RouteClaim.lean) requires the matching `BeginTurn`
and prepared view. The activation returns the session ticket. Every issuing
prefix uses the ordered path once, and the returned ledger refuses replay.
[RouteReady](Coder/System/RouteReady.lean) checks this **before** dispatch:
deleting preparation from the prefix leaves even the extended public callback
log unchanged but loses both the claim and the prepared endpoint. Conversely,
[RouteChecks](Coder/System/RouteChecks.lean) shows why a raw host alone cannot
enforce the graph order.

[RouteWriter](Coder/System/RouteWriter.lean) relates the private path to the
paid screen writer, translating the internal view index to the enrolled view.
[RouteCursor](Coder/System/RouteCursor.lean) keeps the actual graph position.
Its `Joined` invariant relates a reachable writer to its private prefix; a send
must advance both projections with the same fresh ticket. Host-only steps leave
the writer unchanged. [RouteLive](Coder/System/RouteLive.lean) checks a send,
a queued refusal and abandonment after delivery. Even a matching authority
sample can leave the writer ready while the halted graph cannot send again.
This uses one invocation, fixed input after payment and sampled authority;
it does not authenticate arbitrary handles, guarantee a suffix, or model
asynchronous revocation at the HTTP boundary.

### Can both controller clocks be recovered?

For the six paired `foregroundAdmission` schedules, yes. One isolated plain Full child
produces **both** tracks of each history; native and Sigil use different children. The
same controller and schedule must reconstruct all 23-column delivery rows and all
24-column admission rows in place, including each admission sample's preceding delivery
tick. Equal ticks do not permit sorting. This is a comparison of the finite schedules, not
an equivalence for arbitrary inputs. The 692 raw rows are compared independently with Rust.

| Cut | Producer and identity retained |
|---|---|
| Submission | `Console::goal` checks spending before installation; the turn checks again with the active objective and budget. `Session::user` saves one user entry. The command and saved prompt are different observations. |
| Turn and admission | The native loop or reviewed Full graph begins the turn. Budget and recheck are separate checks. Preparation records `model_call`; host Send is not the later bound Request. Keep the child, case, turn, request ordinal and visit report distinct. |
| Wire and answer | The local peer checks the session, request items and tool offers; the transport reports the physical attempt. Received, Settled and Checked are distinct. Session accounting relates the accepted request to `usage.request`, its billing stamp and the saved goal. Admission generations include the user save; delivery generations start after it. |
| Next or stop | The host checks the finalized view. Successful consideration, price check, developer reminder save and fresh Begin are distinct. At a turn bound the graph can exit without a delivery callback. A refusal after a real poll is different. |

[RawChronology.joined](Coder/System/RawChronology.lean) gives one nonempty common word and
two exact inverses, not agreement between failed decoders. [Common.pick and layout](Coder/System/Common.lean)
normalize graph Begin by occurrence. They remove reconstructible visit brackets, opening,
wrappers and echoes. Stop normalizes native stop, graph Skip or a bound graph exit. The
inverse restores these distinctions, admission headers and ticks and rejects leftovers.
`Controls.tick` moves the first graph budget check in case 4 from tick 9 to 19. The two
stripped tracks still agree; reconstruction fails.

[ClockBranch.completion and limit](Coder/System/ClockBranch.lean) read the decoded words.
Case 4 posts 27 units, saves a reminder, begins again and completes at 54. Graph deliveries
20 and 41 are not requests 1 and 2. The reservation basis comes from the prefix through the
second receipt, not the final bill. Case 2 posts 27 units and exits at the bound without a
graph delivery. These children are not the separate retry, private-handle or late-input
experiments. Identity checks are relative to the child. No global ID allocation, literal
private store extraction or compilation proof is inferred.

### Can a finalized answer authorize two continuations?

No, within one live foreground invocation. The distinction is between *saving* a reminder,
*starting* another turn and *sending* its request. None guarantees the next. This result
uses the restricted session in **02.5** and the prefix and projection rules of **02.6**.

1. [Route.source](Coder/System/Route.lean) starts at a reachable request and its own private
   frame. Finishing the view exposes a matching delivery token. `Goal.settle` updates the
   objective's status and the accounting ledger supplies protected spending (including extra).
   `SigilGoal.routes` agrees with the sampled gate. `SigilQueue.delivery` consumes the slot
   even when continuation is refused; consumption does not mean a reminder was saved.
2. [CursorTrace.one_answer](Coder/System/AnswerTrace.lean) follows **every finite prefix**
   from one reached paid writer, not only successful callback reports. The gate uses the
   writer's actual input edits. Its history fixes the sampled inbox and latched signals.
   There can be at most one reminder and one logical send. A host-only step cannot hide an ask.
3. [CursorTrace.dispatch](Coder/System/AnswerDispatch.lean) locates that send in the same
   execution. It requires the current scope, room, an active goal, no inhibitor and an allowed
   post-charge cap. Finish, delivery, `BeginTurn` and view preparation precede `ask`.
   Erasing preparation keeps the visible callbacks but invalidates the private claim.
   `SigilGoal.fresh_visit` consumes a single visit on the same ledger as the writer.
   No suffix can send again. [The paired challenge](Coder/System/AnswerChallenge.lean)
   moves the same failed check and matching resample across the send. The final sample lists
   are equal. Only the run with the failure **after** dispatch can have sent.

[LateSignal.after_post](Coder/System/LateSignal.lean) also allows inputs **after** posting but
before sampling. It preserves the order of events, the charge and goal settlement. Moving the
signals to the pending interval gives the same session endpoint, not the same external history.
[PaidVeto.cut](Coder/System/PaidVeto.lean) includes the positive no-signal case. In the other
three cases, the [foreground observer](../src/agent/loopback/foreground.rs) injects real inputs
at `Consider` before the poll, not a probe result. Each case runs once per engine:

| Input | Decision | Sigil queue | Published result |
|---|---|---|---|
| Cancellation | Empty queue, active, interruption check fails | Failed | Interrupted, with note |
| Pending `/exit` | Waiting, no active or interruption check | Returned | Done |
| Both | Waiting, cancellation flag set but not tested | Returned | Done |

All six `foregroundPaid` rows retain one request, one usage entry, a three-cent provider
quote, 27 goal units (100 input less 80 reads, plus seven output; five writes measured), the
owner and stamp. No continuation price check or reminder occurs. The observer checks actual
journal order, private visit return and closure in the runtime report, and billing identity;
Lean compares projections, not the literal UUID. The pending line is present at the poll;
this is not a test of terminal delivery timing. Separate `foregroundScreen` and `withdrawal`
checks distinguish retained from withdrawn input and last from first eligible occurrence.

Scope: one borrowed Full text-answer window, enrolled local Responses route, no shell,
successful local storage and sampled authority. Edits are fixed during the private cursor
trace. [Live controls](Coder/System/RouteLive.lean) include a successful withdrawal, a queued
refusal and abandonment. Restarting the private graph from just the writer is **not** a legal
step. No claim of atomic revocation, unique physical POST under retries, private-store
inspection in Rust, or general implementation refinement.

### What can still change after the last ticket?

A ticket is spent at dispatch. The bill changes at settlement. In between, the session can
refuse a new send and **still owe the current reply**. A ready host callback is not enough:
[TurnFrame.unsettled](Coder/System/TurnFrame.lean) reaches that exact state on the final
continuation. A valid matching post is still possible there.

- [TurnEdge.issued](Coder/System/TurnEdge.lean) uses the private send above. It checks
  sampled scope at that step, consumes the sample, and carries the writer's actual sent
  session into `Continuation.Issued`. The offered scope is still read/update, not Bash.
  The objective, budget, usage and spending survive issue. The turn number advances by one.
- `TurnFrame.frame` covers **every finite list of proposed session events** from the pending
  state after queued input, cancellation or the last ticket. The validator may accept inputs
  and at most the first post to the full address. It cannot accept another send. No matching
  post means the obligation survives. `locate` uses the proposal index, not the accepted rank.
  A visit is not a receipt authenticator: `collision` reverses competing payloads at the same
  address. Billed cost agrees; protected spending changes from 7,000 to 8,000 model units.
- [TurnEdge.close](Coder/System/TurnClose.lean) obtains the opening replay from the same
  writer launch. If the first matching post carries the planned completion, both normalized
  replays have one user entry, two usages and one intervening reminder. The stopped endpoint
  includes both charges on the original ledger. No send or duplicate posting is possible.
  The proof allows a budget or missing-usage status to take precedence over completion.
  `TurnFrame.confirmed` preserves ordered text occurrences through one final handoff when
  the corresponding input labels are supplied, including repeats. Booleans alone cannot
  recover text.

Independent observations: `systemTurns` checks repeated reminders and allowance on both
engines. `goalPending` and `foregroundInput` distinguish settlement, withheld replies,
ordinary follow-up and restored drafts. `channelSample` checks repeated inputs. These are
separate histories. The arbitrary suffix is over session proposals, not arbitrary runtime
or disk operations. The no-answer interruption path is a separate transition, not a way
to discard an already held receipt. No eventual response or remote invoice is assumed.

[TurnEdge.completed](Coder/System/TurnSave.lean) constructs a private send with a singleton
completion, fresh reservation sample and successful publication on a local retry. The saved
session equals both replays. This is a separate enrolled writer example, not the 54-unit
child above. `withheld` distinguishes permission at the session from a successful save:
a failed scope sample before reservation prevents publication even after a good resample.
`Selective.no_bypass` forbids a direct completion. Once the writer **holds** the reply,
`PairAuthority.debt` permits its unique settlement despite a later loss of consent.

### Why did the next request stop?

For the first Full foreground profile, compare **each** controller with its own
prediction. A request here means a physical local POST unless explicitly qualified.
Use separate children for native and Sigil; compare ownership and billing relations
within a child, not UUIDs across children. One history cannot stand in for another.

| Challenge | Independent observation and distinction |
|---|---|
| Completion and equality | [CLI goal turns](../tests/cli/goal.rs) (`systemTurns`) check both goal offers, request prefix and appended roles, reminder balances, ordered usage and distinct bills. At exact token exhaustion the budget wins even over a completion report. [Delivery](../src/agent/loopback/foreground.rs) and `foregroundAdmission` add actual host and VM order to the successful and bounded cases. |
| No usage versus no price | `foregroundEvidence` compares the **same** 100-unit budget, three-turn allowance and four-cent cap with either omitted usage or a measured but unpriced text answer. `goalWindowUnknown` separately covers multiple exchanges and a budget-free case. |
| Cancellation and queued input | `foregroundPaid` tests an interruption, a pending `/exit`, then both at the paid cut. A waiting line bypasses the interruption check. `foregroundScreen` separately checks which kind of prompt and tools actually reach a second request. |
| Stale session | `staleGoalSession` checks ID or working directory replacement at idle reclaim, with and without a peer edit. Refusal makes no new request, graph entry or posting. A valid two-request resume uses the retained 27 units, leaving 73 then 46. |
| Exhausted visits | `foregroundLastSlot` checks the same multipart workload, prompt, tools, summary and main traffic against journal and meter. Only Sigil has a visit ceiling. It saves at visit 384 and cannot begin again; native makes the third main request. `foregroundFuel` separately reaches a Begin without a following ask. |

[MissingWindow](Coder/System/MissingWindow.lean) links the synchronized admission sampler
to a reachable private answer. With a token budget, missing usage preserves the prior
debit, marks the estimate incomplete and stops before checking price. This applies even
if a charge was supplied. With no token budget, progress still requires turn room, clear
inputs and spending admission. `Controls.contrast` compares omission with a measured
zero under the same charge. `Controls.blind` shows how even the same admission events
and a real next turn can conceal different completeness bits.

[PriceWindow.capped](Coder/System/PriceWindow.lean) blocks every subsequent session
attempt to dispatch after an unpriced posting under a cap. The refusal site still
depends on the earlier guards. [EvidenceReplay](Coder/System/EvidenceReplay.lean)
uses the shared cache pricing kernel with no complete rate vector for the measured
reads. There is no provider quote. Neither zero subtotal below means free service.

| Text reply | Goal after posting | Delivery and publication |
|---|---|---|
| No `usage` field | Zero recorded units, incomplete, estimated, usage-limited | Native bypasses consideration. Sigil checks an empty queue, sees an inactive goal and returns done. Neither samples continuation price. |
| 100 input including 80 reads and 5 short writes, 0 extended writes, 7 output; read rate unpublished | 27 units, complete, still active | Both reach the cost check. Unknown spend is an error, not a reached cap. No reminder; the goal parks paused. |

The four `foregroundEvidence` rows have 39 fields each: engine and schedule; peer
usage and quote presence; charge and lifetime knowledge, subtotal and counters;
estimate, units and settled status; consideration, queue, active, interrupt, spending
and save samples; final and queue visit IDs and exit; Begin, ask, Send, POST, journal
starts, usage and reminders; result, saved status, owner and stamp retention. A zero
for an unsampled check is not a false answer. The fixture also checks each request
and persisted prefix. Neither the provider's actual bill nor live private handles
can be recovered from these rows.

[StaleWindow.compare](Coder/System/StaleWindow.lean) starts at a send-enabled cursor.
A conflicting sampled binding followed by the original still admits the same private
ask **in isolation**. The joined writer forbids it through every later prefix, even
if only the grant epoch changed. `incompatible` needs an actual sample plus the
record projections. The idle test does not establish a disk reread at delivery.

[Interpreter variants](../tests/cli/delivery.rs) independently skip Begin (case 5),
repeat finalization (6) and substitute another session at delivery (8), with the
original session as a positive control (9). `deliveryFailureSites` checks the failed
site and missing adapter call, not merely a final error. These are scripted adapter
runs, not modified graphs admitted by the pinned CLI. The [comparison controls](check.sh)
separately challenge those results, idle identity, price sampling, order and billing.
No claim here covers arbitrary exhaustion cuts, concurrent replacement during a held
write, provider-side charging or general engine equivalence.

### Saving a reminder on the last visit

[LastSlot](Coder/System/LastSlot.lean) checks a separate fuel boundary. After
multipart compaction and two paid answers, the visit that saves the second
reminder can be the last one admitted. One more visit permits `BeginTurn`,
not an ask or debit. [LastSlotReplay](Coder/System/LastSlotReplay.lean) and
`agent::loopback::foreground::foreground_last_slot` compare a resumed 3,000-unit
goal with 68 summary parts, three allowed turns and one earlier non-goal call.

| Controller | At second save | After the save | Saved goal at exit |
|---|---|---|---|
| Sigil | Visit 384; 1,110 units left | Visit limit error before the third begin | Paused at 1,890 |
| Native | 1,110 units left | Third begin and POST | Paused at 1,917 |

The Rust fixture checks prompt order, durable reminders, journal and meter,
owner and distinct stamps. Mutations include an unfunded begin, an extra
debit, a stale balance and a reused stamp. This difference is observable,
not an erased internal event. The projection assumes successful measured
local responses, one completed compaction and no retry or intervening input.
It does not prove arbitrary visit plans, failed saves or equivalence of the
controllers under exhaustion.
