# Coder whole-system consistency plan

**Goal:** prove that Coder's subsystems preserve each other's invariants when they run together. A valid local transition must not leave another subsystem in an invalid state, authorize an unintended effect, or make an execution impossible to account for.

**In progress:** the [system hierarchy](verification/system.md) and [first foreground proof](verification/Coder/System.lean) cover a restricted profile, not all of Coder. **Next in parallel:** extend [qualified Rust evidence](verification/system.md#qualified-rust-contracts) to effects (**01.1**, **10.2**); connect actual session/visit keys and stale delivery (**02.1**, **03.4**); join [summary retries](verification/system.md#summary-retries-and-recovery) and [single-update recovery](verification/system.md#durable-goal-recovery) to ordinary requests, streams, goal metering and failed storage operations (**05.1**–**05.2**, **06.1**–**06.4**). The final target is **12**, not a theorem count or a passing example.

[Existing guarantees and gaps](verification/README.md#proof-coverage-and-gaps) · [Verification rules](AGENTS.md) · [Sigil implementation plan](doc-for-agent/implementation-plan.md) · [Reviewed graph](benchmarks/sigil/coder.sgl)

## What counts as done

For a reviewed revision and an explicit set of supported profiles, establish four separate claims:

1. **Safety.** Every reachable state satisfies the system invariant. Every emitted effect was allowed **when dispatched**, and every observable trace prefix respects the protocol. Include errors, abandonment, restarts and concurrent inputs, not just successful final states.
2. **Composition.** Each component sees either a legal step of its own model or no change to its observable state. Each assumption a component makes about another is proved by the producer. Unmet assumptions are open work, not implicit guarantees.
3. **Progress.** Under stated scheduling, storage and response assumptions, admitted work advances or reaches a defined stop. Without those assumptions, prove bounded admission, cancellation and safe handling of uncertainty. Do not promise that a model will solve an arbitrary task.
4. **Implementation correspondence.** Every supported implementation path has a reviewed mapping to the specification. Distinguish a proof over the model, a proved implementation refinement, an exact source check, finite replay and an external assumption. Never substitute one for another.

### Tracking rules

- Keep IDs stable. Append new work under its phase. A dependency must be satisfied before a dependent claim can close, even if development overlaps.
- For a checked item, add a link to the artifact and evidence at the relevant revision. Record a blocker or counterexample beside the item. Reopen affected items when an assumption, producer, consumer or implementation changes.
- For each behavioral item require **all** of: stated preconditions and failure semantics; an audited Lean proof; reachable positive and denied witnesses; independent Rust observations; a deliberately broken case rejected for the intended reason; and passing gates. Planning and inventory items require their named reviewable artifacts instead.
- Use this evidence format: `ID | revision | contract and theorem | Rust entry point and receipt | negative control | assumptions / open gaps`. Keep secrets, real sessions and private paths out of evidence.

## Parallel delivery strategy

Treat phase numbers as stable references, not a serial queue. “After” is a **proof dependency for closing a claim**, not a reason to delay independent work. Close smaller profile-specific items against their own declared dependencies; never infer completion of the larger phase from them.

| Workstream | Start independently | Join condition |
|---|---|---|
| Inventory and assurance | 01, 10, 12.4 | Identity, effect and assumption changes invalidate their consumers. |
| Composition | 02, 03, 11.1 | Publish the shared event and state contract. Join only with producer proofs and reachable witnesses. |
| Authority | 04, 07.3, 09.3 | Agree on grant lifetime, identity and dispatch point with the composition workstream. |
| Accounting and recovery | 05, 06 | Develop pricing, context and storage separately. Join on logical request, attempt and durable receipt identity. |
| Scheduling and interfaces | 08, 09 | Develop schedules and observers against the same event schema. Join after isolation and failure semantics are reviewed. |
| Integration | 07.4, 11, 12 | Reconcile all profiles, replay independent observations and require an independent final review. |

One writer per shared contract, audit list, receipt plan or root import. Work in separate leaf modules; let Lake schedule imports. Use independent MBX targets for concurrent Rust builds. Never modify an executing gate, overlap writers to the same Lake tree, or reuse receipts from another revision. Parallelize cases, not the causal order of events within a case.

## 00. Existing foundation — not whole-system completion

- [x] **00.1** Record the starting point at `3cab731`: [model imports](verification/Coder.lean), [axiom and import audit](verification/Audit.lean), [test ownership](verification/rust-tests.txt) and [implementation gate](verification/check.sh). The audit covers imported model theorems, not all Rust functions.
- [x] **00.2** Identify the first reusable proofs: [Design](verification/Coder/Design.lean) composes transport and agent steps; [Product](verification/Coder/Product.lean) covers selected launches; [Goal](verification/Coder/Goal.lean) and [Sigil.Goal](verification/Coder/Sigil/Goal.lean) cover settlement and continuation gates. [Goal tests](tests/cli/goal.rs) supply independent observations. These models do not yet share one reachable history.

### First integration evidence

Development run on `aa29271` plus the working changes, not a clean release attestation. `make -j2 check-system` passed: 693 Rust results plus the minimal TLS rerun, 31 source checks, 281 behavior comparisons and 469 mutations. No optional reference suite was present. [Reproduction and artifact names](verification/system.md#reproducing-the-first-checks).

| ID | Contract | Observation and control | Open boundary |
|---|---|---|---|
| 01.5 | `System.Hierarchy`, `Audit.lean` | `inventory::system_functions` detected a missing baseline; 213 source files and 2,349 explicit declarations matched | File and name multiplicity, not qualified semantic identity |
| 02.6 | `combine`, `commute`, `foreground_safe` | Separate synchronized local trial with six isolated processes agreed with `systemGoalHistory`. Isolated proof mutations for pending admission, owner and duplicate debit failed. | Disjoint resources; the synchronized trial and proof mutations are additional development probes, not permanent gates. |
| 03.5 | `Session.engines_agree`, `Session.witnesses` | `goal::system_goal_history` → `systemGoalHistoryAgrees`; wrong order, extra prompt and duplicate debit rejected in the gate | Normalized final responses, no retries or shared shell effects |

### Proof and guide navigation

- `make proof-index` → `target/verification/proof-index.tsv`: [level, domain, role, declaration, source, attribution and feature links](verification/system.md#abstraction-levels). Filter by claim, for example `rg -F 'Coder.System.Session.Joined' target/verification/proof-index.tsv`.
- `make proof-index` also writes `target/verification/contract-index.tsv`. Filter column 5 for `missing`; [check the evidence boundaries](verification/system.md#qualified-rust-contracts) before relying on any `replay` row.
- `make -j2 check-docs` → run the [agent checklist](doc-for-agent/features.md) before the full gate. [Guide ownership](verification/features.tsv) is checked separately from formal coverage. `gap` is visible debt, not permission to skip documentation.

Development evidence for 01.6 and 09.5 (base `1b6893b` plus working changes): 122 registered command keys, 30 without a related theorem. Invalid L6, a predicate in a theorem slot and an unowned warm-cache inventory change were rejected in isolated probes. `documentationChecks` matched the real `/goal` section and four negative inputs; the full gate checked 695 Rust results. After the inventory reader fix the same observations passed all 31 source checks, 282 behavior comparisons and 471 mutations again. No L5 result is claimed.

## 01. Establish the coverage inventory and trust boundary — after 00

- [ ] **01.1** Create a versioned coverage matrix. Enumerate every workspace binary, library, production module and function, feature-gated path, external adapter and operational script. Map each to an entry point, state owner, effects, Lean contract, evidence level and gap. Separate tests, generated code and experiments from shipped behavior; record exclusions with reasons. Start with the call path in **03**.
- [ ] **01.2** Enumerate supported combinations: interactive TUI and plain chat, print and standalone tasks, ACP/editor, native and each reviewed Sigil host, external agents, Scope, voice, offline benchmarks, installation and release. Include platform, provider, feature and permission combinations. Give unsupported combinations explicit rejection behavior.
- [ ] **01.3** Draw the producer–consumer graph. For each shared resource list who creates, reads, changes, invalidates and recovers it. Record the consumer's assumptions, producer's guarantee and a witness that both can hold together. Identify cycles that require joint induction rather than circular assumptions.
- [x] **01.4** Extend the [foreground assumption register](verification/system.md#assumption-register-for-the-foreground-profile) to all profiles. Register trusted boundaries: Lean kernel and allowed axioms, Rust compiler and libraries, evidence capture, OS locks and durability, clocks, process control, network, provider reports, model judgment and external services. Specify what is assumed, observed and enforced for each. Link each assumption to the claims it affects.
- [x] **01.5** Establish source-level ownership for the first inventory: [all imported model modules and workspace source roots](verification/Coder/System/Hierarchy.lean), [explicit declaration baseline](verification/system-functions.txt), [AST drift test](tests/cli/inventory.rs) and [residual gaps](verification/system.md). This is not the qualified function-to-effect matrix in 01.1.
- [x] **01.6** Attribute abstraction levels L0–L5 independently of domain, role and proof strength. Check [module defaults and individual annotations](verification/Coder/System/Levels.lean) against Lean's environment and expose the [searchable proof index](verification/ProofIndex.lean). L5 must never be inherited.
- [ ] **01.7** Review mixed modules declaration by declaration. Tag remaining invariants and correct defaults where a local lemma, interaction theorem or fixture differs from its neighbors. Review each future L5 claim against 11.2–11.4, not just the attribute.

**01.1–01.4 development evidence** | `ff1d4f9` plus refresh and ownership changes | [197 production module boundaries](verification/coverage/modules.tsv), [26 scoped joint edges](verification/coverage/joint.tsv), [profile decisions](verification/coverage/profiles.md) | 148 selections: 71 positive local paths, 72 specific refusals and five unresolved. The 258 profile–assumption links include Copilot recovery; the new CUDA/Vulkan entries concern separate lint targets, not executed GPU support. Missing, duplicate and redirected module ownership are challenged independently. An inherited module boundary is not a review of individual effects; the 1,897 unlinked production declarations still need contract review.

**01.4** | `749aa3a` plus `boundaries-v1` | [trust register](verification/coverage/assumptions.md), [records](verification/coverage/assumptions.tsv), [checker](verification/coverage/boundaries.py) | 12 conditional global boundaries and 22 profile keys with 257 direct links across all 148 profile rows, including denials and unresolved outcomes. Every record names affected claims and separates assumptions, observations, enforcement and gaps. Removal, swapped evidence and changed source anchors require review. Inventory only: this discharges no trust premise or open profile.

**01.3 / 01.7 development evidence** | `749aa3a` plus [resource graph](verification/coverage/resources.md) and reviewed System annotations | 52 resources, 192 source owners, three cyclic groups. Not all edges have joint witnesses. The first mixed-module pass reviewed 161 declarations and confirmed 83 attribution changes against the rebuilt index, including the `Turns.Chain` history invariant. Other modules remain open.

**01.2 development evidence** | `749aa3a` | [profiles-v1](verification/coverage/profiles.md) records 148 source-reviewed selections across eleven families (68 supported paths, 72 specific rejections and eight unresolved cases). [The checker](verification/coverage/check_profiles.py) rejected all 16 mutations. This is not runtime evidence. Mixed recovery, service compatibility, external delegation, concurrent viewer switches, GPU combinations and Windows remain unresolved. No rejection is inferred from an absent row.

**01.1 / 10.4 development evidence** (`8526155` plus reviewed coverage pins): [coverage-v1](verification/system.md#versioned-coverage-matrix) joins manifests, modules, lexical guards, scripts, state owners and replay obligations. `make coverage-matrix` checked 3,099 rows, including 2,374 declarations (429 test-only, 39 with 48 replay links, 1,906 remaining without links). All 17 controls failed as intended, including coordinated deletion from the inventory and index; the restored positive control passed. External anchors and effect attribution remain partial. The matrix does not resolve every build combination or establish the truth of a replay.

**Exit:** every inventoried path is classified, including `unmodeled`. Missing coverage is visible and cannot disappear by removing a row.

## 02. Define the shared system contract — after 01

[System.lean](verification/Coder/System.lean) imports the composition proofs under `verification/Coder/System/` and is imported from [Coder.lean](verification/Coder.lean). Keep component models independent of the system root. Reuse their transition functions; do not implement a second agent in Lean.

- [ ] **02.1** Define `System.State` as component states plus explicit relationships. Identify authoritative owners for workspace, session and revision, goal version, grant epoch, turn, Sigil visit, logical request, physical attempt, tool slot and billing receipt. Define freshness, reuse, fork and invalidation rules. Do not equate distinct identities just because fixtures use the same integer.
- [ ] **02.2** Define `Init`, `Step`, `Reachable`, observable events and effect traces. Separate user intent, internal decisions, external attempts, acknowledgments, durable commits and observations. Represent partial failures and unknown outcomes. Distinguish an invalid operation from an allowed operation that failed.
- [ ] **02.3** Define `System.Valid` as local validity **plus cross-component relations**. Include ownership, authority, causal ordering, matched tool results, session isolation, durable accounting, goal continuity and observer noninterference. Define `EffectAllowed` on the pre-state and effect; a valid post-state alone cannot excuse a forbidden action.
- [ ] **02.4** For every event family declare its read/write set and permitted effects. Prove local simulation for participants and unchanged projections for others. At asynchronous boundaries model pending messages, not an imaginary atomic update across processes.
- [ ] **02.5** Prove initial validity, single-step preservation and trace-prefix safety for the first supported slice. Provide reachable witnesses for successful work, refusal, recovery and a stopped run. A system that refuses everything must fail the acceptance tests.
- [x] **02.6** Implement reusable [safety and projection rules](verification/Coder/System/Composition.lean) and [disjoint interleaving](verification/Coder/System/Interleave.lean). Instantiate them for the foreground profile in [System](verification/Coder/System.lean). Shared external resources and storage failures still require their own proofs.

**01.4 / 02.5 / 06.5 evidence** | `749aa3a` plus first-slice and pending-image changes | [checked attempts, recovery and trust boundaries](verification/system.md#checked-attempts-and-recovery-prefixes) | `agent::tool_cut::goal::pending_image` → `pendingImageAgrees` (12 histories) | five receipt controls and 18 boundary mutations. `check-docs` and `check-system` passed (31 sources, 296 comparisons, 549 mutations; matching manifests). The disk projection alone does not determine recovery. This evidence predates the explicit reservation and shared-writer changes.

**02.2 / 02.5 development evidence** | `749aa3a` plus [executable attempts and first-slice prefix proofs](verification/system.md#checked-attempts-and-recovery-prefixes) | `Attempts.witnesses`, `Slice.safe_slice`, `Slice.prefixes`, `Slice.handoff`, `Challenges.valid_iff`, `Image.recover` | `agent::tool_cut::goal::pending_image` → `pendingImage` | deny-all broke the success witness, a substituted owner broke authority, and a second merge broke durability. [Disk alone is insufficient](verification/system.md#what-must-survive-a-crash); receipt origin is assumed. Phase 01 prerequisites and full implementation correspondence remain open.

## 03. First complete slice: `/goal` → Sigil → provider → next turn — after 02

Start with one session, Full context, a local Responses fixture, no shell, one progress reply and one completion. Use [the console](src/console/goal.rs), [native loop](src/agent.rs), [Sigil host](src/agent/loopback.rs), [interpreter](crates/sigil-runtime/src/lib.rs) and [session](src/session.rs) as the implementation boundary.

- [ ] **03.1** Trace submission → admission → request → receipt → goal settlement → view finalization → `DeliverNext` → fresh `BeginTurn` or stop. Map each observation to its actual producer and identity. Compare native and Sigil traces after erasing only documented controller-internal events.
- [ ] **03.2** Derive `SigilGoal.Gate` from reachable session, queue, activation and ledger state rather than independently supplied booleans. Compose `Goal.settle`, `SigilGoal.routes`, `SigilGoal.fresh_visit`, `SigilQueue.delivery` and `Spending.policy`. Prove one finalized answer permits at most one continuation and never a direct jump to `ask`.
- [ ] **03.3** Prove a continuation preserves the objective, remaining turn allowance, session spending, permission scope and queued user input. It is not a new user prompt. A stop prevents new goal effects; settling a previously issued request remains possible.
- [ ] **03.4** Replay both engines with completion, budget equality, missing usage, cancellation, queued input, a stale session and exhausted visits. Check actual request count, tool offers, prompt prefix, journal order, goal status and use of the same ledger. Mutate the owner, duplicate a finalization and skip `BeginTurn`; reject each independently.
- [x] **03.5** Join normalized final replies, ledger admission and owner-bound continuation for a fresh tool-free run. Check [reachable positive and denied witnesses and native agreement](verification/Coder/System/Replay.lean), [the six real histories](tests/cli/goal.rs) and [mutations](verification/check.sh). See [the producer–consumer matrix](verification/system.md#first-profile-producer--consumer-contracts) for what is abstracted. This does not close 03.4.

**03.3 / 03.4 / 08.3 development evidence** | `749aa3a` plus pending-input changes | [PendingInputs.settlement, interrupted, queue_handoff and Progress.fair_stop](verification/system.md#pending-inputs-and-terminal-handoff) | `goal::pending_goal_input` → `goalPendingAgrees` (eight PTY histories) | five receipt controls plus lost draft, forged post and erased queue model defects. `check-docs` and `check-system` passed on an unchanged manifest (31 sources, 295 comparisons and 544 mutations). One text draft, sampled inhibitors; logical response fairness is not transport liveness.

**03.2 / 03.3 / 08.1 development evidence** | `749aa3a` | [Turns.history, fresh_finish, replay, reminder](verification/system.md#repeated-foreground-continuations) and [RestartIsolation.noninterference, suffix, capped_denial](verification/system.md#disjoint-restart-histories) | `goal::system_goal_turns` → `systemTurnsAgrees` (12 histories), `agent::tool_cut::goal::restart_isolation` → `restartIsolationAgrees` (paired recoveries on both controllers) | nine receipt controls plus isolated stale view, missing settlement and journal order edits | stable windows and separate single-writer roots only. `check-docs` and `check-system` passed (31 source checks, 294 comparisons and 539 mutations, unchanged manifest). No FIFO, simultaneous shared writes or physical transport guarantee.

**03.2 / 10.1 development evidence** (`1519e4f` plus reviewed footer fingerprints and visit-pair lint fix): [Delivery](verification/system.md#one-finalized-answer-one-continuation) `available`, `ordered_send` and `send_authorized` connect one settled Full answer to a single authorized send. [The runtime probe](tests/cli/delivery.rs) → `deliveryWindowAgrees` checked one continuation, two normal stops and six invalid routes. Seven controls include a foreign session, duplicate finalization and skipped `BeginTurn`. The system gate passed 31 source checks, 286 behavior comparisons and 492 mutations. [Refinement](verification/Coder/System/Refinement.lean) preserves ordered observations **between models**. The adapter is scripted; mapping real queue events, durable session IDs and logical tickets to interpreter visits remains open.

**First acceptance trace:** 100 input tokens, 80 reported reads, 5 writes included in input and 7 output consume 27 goal units. At a 27-unit budget there is no second send. With room, two such replies consume 54 units, not two user prompts. Repeat with a spending cap that independently blocks the second send. These numbers are token units, not a price.

## 04. Authority and information flow — after 03

- [ ] **04.1** Compose workspace trust, session lock, user consent, command origin, route identity and grant lifetime in `System.Authority`. Require current authorization at observation, reservation and dispatch as appropriate. A graph, tool output, pasted text, recovered transcript or model reply cannot grant itself authority.
- [ ] **04.2** Cover Bash, manual commands, MCP, hooks, ACP, Git/worktrees, file operations, images, skills and external agents. Check command arguments, resource identity and destination, not just tool names. Prove grant attenuation across nested graphs, summaries, agents, forks and switches.
- [ ] **04.3** Prove credential and history isolation across login, refresh, logout, provider conversion and Antigravity handoff. Define permitted disclosures explicitly. Test stale selections, replaced paths, changed accounts, mixed batches and revocation between reservation and launch.
- [x] **04.4** Prove that stopping a goal cuts off later calls in its ordered batch, including with Bash enabled. Verify both rejected and explicitly authorized effects with independent filesystem markers. [Ordered batch contract](verification/system.md#ordered-goal-batches), building on the logical session in **03.5**.

**04.4 evidence** (`c95999a` plus working changes): [GoalBatch](verification/Coder/System/GoalBatch.lean) `ordered_cut`, `limit_cut`, `post_cut` and `witnesses` connect the stop preview to the logical session ledger and both admission paths. [Native and reviewed Sigil](tests/cli/goal.rs) `goal::ordered_goal_batch` → `goalBatchAgrees` matched ten terminal histories. [Five permanent controls](verification/check.sh) rejected late and missing launches, status replacement and launches at token equality or missing usage. `make -j2 check-system` passed: 696 Rust results, 31 source checks, 283 behavior comparisons, 476 mutations. One decoded, reserved batch with a fixed host grant; grant provenance, mid-batch revocation and recovery remain open under 04.1–04.3 and 06.

## 05. Accounting, provider cache and context — after 03; coordinate with 04

- [ ] **05.1** Unify logical requests, retries, streamed attempts, summaries, tool replies, provider quotes and durable charge identities. Prove no double settlement and no silent deletion of a known or uncertain charge. Separate admission limits from a guarantee about the cost of an in-flight reply.
- [ ] **05.2** Join goal token accounting to session spending. Count non-read input and output once; distinguish measured zero, missing reads, invalid splits and missing usage. Check summary parts, retry, restart, model change and budget exhaustion on the completion reply.
- [ ] **05.3** Use `Coder.ProviderCache` and `Pricing.estimate` for every price or savings theorem and register it in `CacheAudit`. Include plain input, measured or unknown reads, short and extended writes, output and per-request rate tiers. Check stable prompt prefixes, cold and warm paths and counterexamples where a shorter prompt costs more.
- [ ] **05.4** Compose Full, projected and compacted context, recall, edits, rejected edits, manual and forced compaction. Preserve authoritative objective version, grants, pending tool pairs, evidence references and billing identity independently of summary prose. Fail safely if pinned context cannot fit. Do not assume summaries are semantically equivalent.

**05.1 / 05.3 development evidence** (`ed459b3` plus quote changes): [Session.protected_floor and quote_blocks](verification/Coder/System/Replay.lean) propagate provider quotes to both controllers. `goal::goal_quote_boundary` → `goalQuoteBoundaryAgrees` checks six [cache-priced histories](verification/system.md#provider-quotes-and-admission). Dropping the quote broke `protected_floor` in an isolated model. Five receipt controls failed as intended; the system gate passed 31 source checks, 289 behavior comparisons and 512 mutations. This covers admission after a normalized final reply, not wire conversion, arbitrary tiers or a cap on in-flight cost.

**05.1 development evidence** (`8375c1e`): [SummaryAttempts](verification/Coder/System/SummaryAttempts.lean) `first_billable`, `once`, `suppress` and `overshoot` join an ordered retry prefix to one durable charge. [The local Responses test](tests/cli/compaction.rs) `compaction::summary_attempt_identity` → `summaryAttemptsAgrees` follows a 429 with reported usage on error, a 503, process termination or success, then two reopens each. Nine controls challenge identity, cost, cache reads, suppression, receipt loss and duplicate charges. The system gate passed 31 source checks, 287 behavior comparisons and 502 mutations. [Scope](verification/system.md#summary-retries-and-recovery): fresh stamp, supplied retry advice and amounts, single writer and atomic metadata. Ordinary calls, streams, quotes and tool replies are not yet unified.

**05.1 / 06.2 / 07.2 development evidence** (`b63e66a` plus handoff changes): [GoalResume.handoff and capped_after_recovery](verification/system.md#unknown-charges-across-recovery-and-resume) carry unknown spending through arbitrary explicit restarts. `agent::tool_cut::goal::goal_handoff` → `goalHandoffAgrees` matched both controllers at two recovery cuts, including a later priced response. Five controls challenge lost usage, lost subtotal, false price completeness and both capped attempts. Both gates passed on an unchanged manifest (31 source checks, 292 comparisons and 530 mutations). One reserved update, atomic persistence, no competing writer or unrelated charges.

**05.2 / 07.2 development evidence** (`b63e66a`): [GoalResume.preserve and history](verification/system.md#restarting-under-a-different-model) compose saved usage, lifetime spending and explicit restarts. `goal::goal_resume_model` → `goalResumeModelAgrees` matched six local model-switch histories. Five controls challenge lost usage, lost cost, journal order, admission at the cap and exhaustion on completion. Both gates passed with an unchanged source manifest (31 source checks, 291 comparisons and 525 mutations). One final reply per admitted resume, same provider, successful persistence; distinct run keys for stale-reply rejection remain an assumption.

**05.2 development evidence** (`ed459b3` plus token conservation changes): [Session.balanced, foreground_balanced and Recovery.balanced](verification/system.md#goal-and-session-token-totals) relate goal units to the session ledger through admission, reply, cancellation, interleaving and one reserved restart. `goal::goal_cache_evidence` → `goalCacheEvidenceAgrees` matched 18 two-turn histories. Crediting invalid reads, replacing missing output with zero and clearing the estimate flag each broke isolated proofs. Eight observation controls passed in a clean-manifest gate (31 source checks, 290 behavior comparisons, 520 mutations). Fresh goal, normalized counts, no saturation or unrelated charges. The index now distinguishes multiple receipts for a single function (32 replay links on 31 of 2,364 declarations); stale, duplicate or lost secondary links are rejected.

**05.2 / 06.1 / 07.2 development evidence** (`8375c1e` plus recovery changes): [SummaryGoal](verification/Coder/System/SummaryGoal.lean) `reconcile` and `repeated_open` connect one unresolved submission to the original goal **before** parking. [The restart test](tests/cli/compaction.rs) `compaction::summary_goal_recovery` seeds active capped, paused capped and active uncapped goals at a real interruption boundary. Two reopens per case matched the model. Parking first and marking an inactive goal as estimated each broke `reconcile` in isolated probes. These are [seeded recovery states](verification/system.md#goal-status-during-summary-recovery), not end-to-end foreground histories, arbitrary storage failures or a proof over all summary parts.

## 06. Persistence, recovery and migration — after 04–05

- [ ] **06.1** Define `System.Recovery` over the journal, transcript, metadata, pending tails, snapshots, configuration and billing receipts. Specify commit points and which durable prefix survives each allowed storage failure.
- [ ] **06.2** Inject process loss before and after reserve, dispatch, return, result persistence, debit, journal append, merge and publication. Prove recovery is idempotent, does not relaunch an uncertain effect, and settles each recoverable charge once. Represent an unknown external result honestly; do not claim exactly-once execution for arbitrary shell commands.
- [ ] **06.3** Compose restart, lease contention, lock replacement, fork, rewind, undo, trash, worktree moves, migration and failed provider conversion. Prove no cross-session writes, revived permissions, erased spending or unattended goal restart. Test a second recovery and a stale writer.
- [ ] **06.4** Check failures at the actual filesystem boundary: partial writes, out-of-space errors, rename failures and concurrent edits. Document which guarantees depend on OS or filesystem semantics and which are enforced by the application.
- [x] **06.5** Compose goal status, session admission, per-stamp usage, journal repair and transcript generation for one reserved goal update. Prove that a saved preview alone cannot commit completion, that a durable stop survives, and that repeated recovery never posts again or enables an unattended continuation. Depends on the restricted **03.5** and **04.4** profiles; does not close **06.1–06.4**.

**02.5 / 06.3 development evidence** | `ff1d4f9` | [reservation, transfer and sampled writer identity](verification/system.md#from-reservation-to-writer-reacquisition) | `goal::lease_handoff` → `leaseHandoff`, `goal::lock_identity` → `lockIdentity` | six controls per receipt, including stale usage, unsolicited retry and writes after replacement. With five Rust test threads, both gates passed on unchanged files (31 sources, 298 behavior comparisons, 561 mutations). The earlier missing PID in the SDK compaction fixture did not recur; cause not established. Excludes post-validation path changes, unreliable locks and torn writes.

**06.5 evidence** (`6ab91cc` plus working changes): [Recovery](verification/Coder/System/Recovery.lean) `durable`, `completion_boundary`, `usage_once`, `repeated` and `witnesses` → [native and reviewed Sigil child processes](src/agent/tool_cut/goal.rs) `goalRecoveryAgrees`. Ten histories cover five process exits per engine, an additional exit during receipt repair in the debit cases and two clean reopens each. [Six controls](verification/check.sh) rejected lost completion, promotion of a preview, lost journal entry, duplicate debit, stale merge and unintended restart. `make -j2 check-system` passed: 697 Rust results, 31 source checks, 284 behavior comparisons and 482 mutations. [Boundary](verification/system.md#durable-goal-recovery): one writer, one stamp, atomic metadata, no arbitrary filesystem failures or external effects.

## 07. Full goal lifecycle and Sigil semantics — after 04–06

- [ ] **07.1** Prove `System.Goal` for arbitrary legal histories of create, inspect, pause, edit, replace, resume, block, complete and clear. Specify conflict precedence for user commands, stale replies, budget exhaustion and completion. Bind updates to the correct session and objective version.
- [ ] **07.2** Preserve the goal through compaction, provider changes, retries, tool failures, cancellation and recovery. Separate a model's completion report from independently accepted evidence. Prove the minimum blocked-turn rule and reset on resume; name the assumption about recognizing the same real-world obstacle.
- [ ] **07.3** Connect the Sigil loader, type and guard checks, host binding, activation ledger, nested frames, finalization and exits. Prove fresh inputs, deterministic routing where required, bounded visits, no stale publications and no fallback to a more privileged controller. Cover invalid programs as well as accepted ones.
- [ ] **07.4** Prove observational agreement for common native and reviewed Sigil profiles over arbitrary supported traces. Record intentional differences explicitly. Generalize safety to other validated graphs primitive by primitive; graph validity alone is never permission to run on a real workspace.

## 08. Concurrency, transport and progress — after 06–07

- [ ] **08.1** Model interleavings of editor input, queues, steering, retries, streaming, tools, summaries, background tasks and observers. Identify local commit points. Prove independent events commute and conflicting events serialize, reject or reconcile without stale writes.
- [ ] **08.2** Cover timeouts, partial streams, duplicate acknowledgments, disconnects, provider fallback, late results, task lease expiry, process shutdown and cancellation races. Prove no stale result reactivates work and no pending input is lost or delivered twice.
- [ ] **08.3** Give a decreasing measure for bounded work and explicit fairness assumptions for waits. Prove stop, timeout or progress under those assumptions. Check deadlock and starvation risks separately. Use deterministic schedules and reduced failing traces as regression fixtures; distinguish bounded searches from general proofs.

## 09. User-facing and external boundaries — after 04 and 06; close with 08

- [ ] **09.1** Compose CLI parsing, TUI/plain input, drafts, command completion, paste, attachments, voice, manual output and editor protocols. Prove text cannot silently become a command, a local operation cannot become a provider prompt, and stale callbacks cannot alter the next session.
- [ ] **09.2** Prove Scope is read-only with respect to execution. Compare traces with observation on/off, late attach, reconnect, dropped packets, saved sessions and selection changes. Display uncertainty or missing events instead of inventing successful work. Keep native rendering and accessibility checks separate.
- [ ] **09.3** Specify contracts for provider APIs, OAuth, SDKs, MCP servers, external ACP agents, voice helpers and OS services. Check malformed data, identity changes, unavailable services and denied permissions with local fixtures. Do not treat a fixture as proof of third-party internals.
- [ ] **09.4** Cover startup, configuration precedence, installation, updates, release policy, benchmark workers and offline planners. Prove test, cache, candidate and release isolation. Check installed artifact selection and failures in disposable roots. Keep signing and publication under separate explicit approval.
- [x] **09.5** Check the advertised command surface against [human guide sections, Rust owners, proof links or explicit gaps and visual decisions](verification/features.tsv). Require [the documentation policy](verification/Coder/System/Documentation.lean), [real Markdown and CLI checks](src/terminal/tests/guides.rs), negative controls and a [short agent workflow](doc-for-agent/features.md).
- [ ] **09.6** Extend automated coverage to keyboard-only features, nested command flags, settings and desktop controls. Review screenshots for accuracy, accessibility and privacy. Replace each `gap` with a specific reviewed contract and evidence, never a merely adjacent theorem.

## 10. Rust correspondence and continuous coverage — start with 01; close after 09

- [ ] **10.1** Define `System.Refinement`: map concrete Rust state, events and effects to Lean projections. Account for internal steps that do not change observable state. Show that initialization, successful and failed transitions, and observable effects agree; do not erase unmatched effects during normalization.
- [ ] **10.2** Prioritize implementation-level proofs for authority, dispatch, billing, recovery and scheduling decisions. For each function record whether correspondence is proved, source-checked, replay-tested, assumed or missing. Where proof requires a different implementation boundary, isolate the decision and verify the adapter separately.
- [ ] **10.3** Bind receipts to tests, inputs, build features and revision. Capture actual wire traffic, journal entries, durable state and effect markers independently of predictions. Preserve order, multiplicity, identities and unknowns. Check missing, extra, forged, duplicate and stale evidence.
- [ ] **10.4** Add CI coverage checks for new entry points, effects, profile combinations, unowned functions and broken contract links. Require a reachable witness and a targeted negative control at every critical boundary. Mutation failure must be a semantic rejection, not a timeout or build failure.

## 11. Compose the complete system — after 07–10

- [ ] **11.1** Close the producer–consumer matrix from **01.3**. For every pair of interacting transitions prove the required compatibility, including when one fails. Check multi-party cycles such as goal → compaction → billing → recovery → resume by induction on shared histories.
- [ ] **11.2** Prove `System.init_valid`, `System.step_preserves`, `System.reachable_valid` and `System.effects_authorized` across the full event and profile inventory. Include competing sessions and all finite prefixes of long-running executions. No catch-all transition may hide an unmodeled effect.
- [ ] **11.3** Prove projection, isolation and conditional progress results. Show unrelated sessions remain unchanged except for explicitly shared resources. Prove legal success paths exist. Mutate each shared invariant independently and retain the smallest failing trace.
- [ ] **11.4** Connect the top-level result to implementation refinement for the stated domain. Publish separate conclusions for proved model safety, proved implementation coverage, observed conformance and unresolved assumptions. A replay-only path blocks an unrestricted implementation-wide claim.

## 12. Acceptance and maintenance — after 11

- [ ] **12.1** Review the inventory against the actual release candidate. Require no unclassified functions, omitted transitions, unexplained mismatches, unreviewed assumptions or unowned boundaries. List every residual gap with affected claims, owner and next action. An unresolved in-scope obligation keeps its checkbox open.
- [ ] **12.2** Reproduce both verification gates independently and `make check` on the exact candidate. Run the supported platform/profile matrix, cold and warm cache controls, failpoint schedules and negative controls. Record revision, toolchain, platform, commands, evidence and exclusions. Never weaken an assertion or remove a failing case to pass.
- [ ] **12.3** Have an independent reviewer challenge assumptions, vacuous proofs, missing outcomes, normalization, trust dependencies and release isolation. Require a concrete counterexample attempt for each critical claim and publish the reviewed guarantee with its limits.
- [ ] **12.4** Make drift detection permanent. A changed contract must reopen dependent proofs and receipts. New features must enter the inventory and the shared preservation proof before the whole-system guarantee is renewed.

## Verification workflow for each implementation milestone

Run from the repository root. The [parallel target](Makefile) overlaps the independent model gate and Rust lint, then runs the same conformance gate as `make check` **once**, after both succeed. It keeps the model gate independent of Rust, preserves MBX isolation, and defaults to ten workers per tool. For a discrepancy, save a minimal sanitized reproduction, identify whether the requirement, model, adapter or implementation is wrong, and rerun every impacted gate after repair.

```sh
export MISE_AUTO_INSTALL=0 MISE_EXEC_AUTO_INSTALL=0
export LEAN_NUM_THREADS=10 CARGO_BUILD_JOBS=10 RUST_TEST_THREADS=10
mise exec -- make -j2 check-system
```

For focused reruns use `make lean-verify-model` or `make lean-verify-implementation-conform-to-model` separately. `make check-serial` is the control for comparing evidence and mutation scheduling, not a substitute for the independent model gate.

**Completion rule:** safety must follow from the composed transition system, not from a collection of individually green checks. If the model is proved but the implementation bridge is incomplete, report exactly that and continue the open work.
