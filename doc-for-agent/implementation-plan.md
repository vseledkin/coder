# Coder, Sigil and Scope: implementation checklist

[Agent guides](README.md) · [Sigil 0 specification](sigil-language-specification.md) · [Architecture and research](agent-plan.md) · [Sigil language and desktop design](sigil.md) · [Verification](../verification/README.md) · [Benchmarks](../benchmarks/README.md)

**Goal:** run a high-level `.sgl` graph in Coder's Rust interpreter. First
express today's coding agent, then support other domains and bounded teams.
Make the definition and actual execution inspectable in Coder Scope. Seek the
lowest cost and elapsed time **subject to authorization, safety and independent
acceptance**. A lower price never excuses a failed task or a forbidden effect.

**Status:** the planner is an offline numeric simulator. The Sigil 0 grammar,
[review fixtures](../benchmarks/sigil/README.md), a [native Scope viewer](../doc-for-human/coder-scope.md) and initial
Lean consistency proofs exist. The Rust checker validates `coder.sgl` and
its compaction child. The interpreter runs scripted Core subgraphs and one
[automatic compaction probe](../benchmarks/sigil/README.md#automatic-compaction-probe). [Scripted and loopback Full](../benchmarks/sigil/README.md#full-comparison) cover text turns in `Coder`. The loopback host also exercises [automatic and forced compaction](../benchmarks/sigil/README.md#loopback-compaction), not all Coding behavior. The [reviewed session controller](../doc-for-human/sigil.md#persistent-sessions) is opt-in for
tool-free Responses chats. A [separate print selector](../doc-for-human/sigil.md#workspace-print-tasks) enables explicitly authorized workspace Bash. No remote team dispatch, safety kernel or live viewer connection yet.

This is the tracking file. The linked designs explain why. Keep the numbered
IDs stable. Mark a box only when its specific deliverable exists; attach a
reviewable result, test, proof or decision to it. A checked design is not a
checked implementation. The reviewer owns the **Review** boxes. No checkbox
by itself authorizes spending, publishing, signing or changing defaults.

## 01. Review the scope before implementation

The following are recommended choices, not assumptions about your approval.

- [ ] **01.1 · Review — first release.** Start with bounded, single-prompt graphs. Keep reactive sessions and possible Turing completeness open; do not require general recursion in v0.
- [ ] **01.2 · Review — notation.** Read [coder.sgl](../benchmarks/sigil/coder.sgl) and [brief.sgl](../benchmarks/sigil/brief.sgl). Approve or annotate `node name : Type`, typed input bindings, `outcome -> target`, `when` and `otherwise`.
- [ ] **01.3 · Review — primitive boundary.** Prefer a Sigil subgraph to a native node. Native Rust provides mechanisms, not a single opaque `RunCoder` node. A paid decision is an explicit node, never a guard.
- [ ] **01.4 · Review — first demo.** A fake provider returns three blank replies. Show two retries, then `EmptyReply` and zero further calls. Changing the threshold to four must fail verification.
- [ ] **01.5 · Review — desktop.** Review the [two-pane mockup](../benchmarks/figures/sigil-scope.svg). Start read-only, discover trusted local installations automatically in interactive desktop sessions and default off in unattended environments.
- [ ] **01.6 · Review — rollout.** Keep the existing single-writer loop as the default. Accept only scripted effects in the new interpreter until the safety, accounting and conformance gates pass.

### Milestone map

| Review point | Steps | What you can inspect |
| --- | --- | --- |
| A. Language and first proof | 02–04 | A small graph with a precise outcome for every input, including errors |
| B. First runnable slice | 05–06 | Actual Rust CLI reading `.sgl`, a normalized trace and deliberate mutation failures |
| C. Coding parity and visibility | 07–09 | Old and new loops on identical inputs, two linked native canvases and reconnection |
| D. Safety and independent evidence | 10–11 | Fake publication gate, isolated effects, non-forgeable authority boundary and evidence restoration |
| E. Scaling and economics | 12–14 | Non-coding teams, resource accounting and a measured comparison against simple policies |
| F. Release decision | 15–16 | Controlled experiments, independent results, rollback and explicit approval |

**Order:** 02 → 03 → 04 → 05 → 06 is the first critical path. After 06,
07 and 08 can proceed independently; 09 needs 08 and the event contract.
10 can start from 04 with a fake destination. Archive work in 11 can start
from 02. Use simulated workers until 10–13 pass. No live experiment is on
the critical path to the first demo. Step 17 is a separate research backlog.

## 02. Record the baseline without promoting it

- [x] **02.1** Record the design split: [Sigil](sigil.md) describes graphs, Coder interprets them in Rust, Lean checks the models in development, and Scope observes.
- [x] **02.2** Save the [single-agent fixture](../benchmarks/sigil/coder.sgl), [non-coding team fixture](../benchmarks/sigil/brief.sgl) and [Scope mockup](../benchmarks/figures/sigil-scope.svg). These are design artifacts, not executable proof.
- [x] **02.3** Establish P0: [Rust planner](../src/agent/planner.rs), [Lean planner](../verification/Coder/WorkPlanner.lean) and [48 CLI observations](../benchmarks/planner/README.md). The separate 24 width checks measure admission, not parallel throughput.
- [x] **02.4** Preserve the [E001–E003 records](../benchmarks/experiments/README.md): 12 attempts, 129 requests, 98 projection decisions and zero actual history rewrites. These are separate policy trials, not cooperating agents.
- [x] **02.5** Establish [guarded routing](../verification/Coder/Sigil.lean) and [single-prompt model consistency](../verification/Coder/SigilCoder.lean). Check the two `finish.empty` source lines and reject an edited threshold. This is not a proof of the whole file.
- [x] **02.6** Freeze a pre-interpreter comparison manifest: revision, locked dependencies, toolchain pins, fixture digests, supported behavior, known gaps, sanitized results and commands. Preserve failed attempts as well as passes.

Baseline evidence: [revision, digests, measurements and rerun history](../benchmarks/sigil/baseline.toml).

## 03. Specify the smallest useful Sigil language — G0

Review [Sigil 0](sigil-language-specification.md) and [the nine scripted cases and six negative controls](../benchmarks/sigil/README.md). These boxes record **specification work**, not an implemented parser.

- [x] **03.1** Write a versioned grammar for `sigil 0`, comments, names, literals, ports, schemas, `needs`, node declarations, bindings, outcomes, edges and typed exits. Include source spans and precise diagnostics.
- [x] **03.2** Define data separately from control. Resolve a binding only within its graph instance and activation. Specify loop-carried state, handles and invalidation; reject stale or branch-local values at a join.
- [x] **03.3** Specify a pure guard subset with decidable overlap and coverage checks. Reject multiple matches, missing targets, duplicate fallback, unhandled outcomes and unreachable required exits. Declaration order must not choose a winner.
- [x] **03.4** Specify atomic node steps: complete with outputs, suspend, request a brokered effect or fail. Distinguish a negative task result from a denied effect. No transition can turn a denial into a grant.
- [x] **03.5** Define the native registry contract: stable versioned type ID, schemas, outcomes, effects, determinism, bounds, evidence and display metadata. Define how an agent graph satisfies the same interface as a primitive.
- [x] **03.6** Specify bounded execution. Charge local cycles too; bound steps, call depth, activations, queued events and outstanding requests. Timeouts and cancellation are explicit inputs. A step bound is not a promise that a provider responds.
- [x] **03.7** Add positive and negative fixtures under `benchmarks/sigil/`: smallest successful graph, three blanks, recovery after two blanks, denial, cutoff, missing port, overlapping guards, stale binding and a non-consuming cycle.
- [ ] **03.8 · Review A** Walk through the valid and invalid examples on paper. Freeze syntax only for the reviewed subset; mark unsupported constructs rather than guessing their meaning.

## 04. Model both systems and prove their correspondence — G0

**Partial evidence, not a full gate:** [finite guard coverage](../verification/Coder/Sigil/Guards.lean), [typed activation and bounded claims](../verification/Coder/Sigil/Activation.lean) and [retry consistency](../verification/Coder/Sigil/Consistency.lean). General graph validation, port resolution and effect lifecycles remain open. [CLI comparisons](../verification/Coder/Sigil/Replay.lean) cover only the first fixtures.

- [ ] **04.1** Extend the Lean **Sigil model** with typed ports, node contracts, graph validity, initial configuration, transitions, effects, observations and terminal states. Make scheduling and external responses explicit inputs.
- [ ] **04.2** Extend the Lean **Coder model** independently: represent host grants, session state, journal order, native node actions, receipts, resource accounting and cancellation. Reuse [Agent](../verification/Coder/Agent.lean), [Design](../verification/Coder/Design.lean) and [Journal](../verification/Coder/Journal.lean).
- [ ] **04.3** Define a shared observation: node and instance IDs, typed outcome, transition, effect kind and order, receipt, counters and terminal status. State what is hidden, such as internal bookkeeping. Do not hide failed requests or billed retries.
- [ ] **04.4** Prove typed data availability, unique ordinary routing, terminal absorption and progress for the bounded subset. Exhibit valid executions so the hypotheses are not vacuous. Identify external wait assumptions.
- [ ] **04.5** Prove host steps preserve permissions, charge or reserve resources exactly as specified and never repeat an unconfirmed effect after resume. Treat unknown settlement as unresolved, not free.
- [ ] **04.6** Extend the [existing bridge](../verification/Coder/SigilCoder.lean) from reply boundaries to each supported graph construct. Relate initial states, matching steps, failure exits and observable traces by induction. Document assumptions for any internal steps.
- [ ] **04.7** Register theorems in `verification/Audit.lean`; reject placeholders and unexpected axioms. Run the model gate before implementing the corresponding Rust behavior. Keep new economic declarations in `CacheAudit`.

## 05. Build the Rust graph loader — G1

Evidence: [loader](../crates/sigil-lang/src/lib.rs), [CLI](../src/program.rs),
[external process checks](../benchmarks/sigil_replay.rs). The workspace and
locked build exist; full packaging and headless install checks are still due.
Checks here cover the bounded profile, not Teams or a general proof of parsing.

- [ ] **05.1** Plan the workspace migration with `coder` as the default member. Create `crates/sigil-lang` and `crates/sigil-runtime` first. Check the locked build, MBX wrapper, packaging and headless install before adding GUI dependencies.
- [x] **05.2** Implement parser, name resolution, interface lookup, type and effect checking, static graph validation and source maps. Bound file size, nesting, graph size and diagnostic count. No dynamic library loading from a graph.
- [ ] **05.3** Define canonical graph serialization and IDs. Pin language, imports, registry and source revisions separately from runtime configuration. Reject unknown versions, incompatible caches and changed checkpoints.
- [x] **05.4** Add offline `coder program check FILE.sgl` and `coder program graph FILE.sgl --format json`. No model access, hooks, credentials, repository auto-execution or tool dispatch. Verify errors identify the failing source span.
- [x] **05.5** Compare Rust exports with independently specified Lean graphs. Check malformed inputs, changed targets, missing outcomes and version mismatches. A failed explicit `--program` must not run the built-in loop instead.

## 06. Interpret the first graph without a provider — G1

Evidence: [runtime](../crates/sigil-runtime/src/lib.rs), [reproduction commands](../benchmarks/sigil/README.md),
[Lean comparisons](../verification/Coder/Sigil/Replay.lean). The synchronous
host implements `ClassifyText`, not full `Classify`. Visit serials are local
to one run. No asynchronous effect protocol or persistent receipts yet.

- [ ] **06.1** Implement a deterministic step function over a validated graph, activation frames and an input event. Return next state, effect intents and observations. Keep Rust node logic separate from effect execution.
- [ ] **06.2** Implement a scripted host for `BeginTurn`, `Prepare`, `Ask`, `Classify`, `FinishTurn` and exits. Use synthetic inputs and explicitly reject unsupported nodes. No hidden inference, shell or remote filesystem effects.
- [x] **06.3** Add the graph entry path for `coder --program FILE.sgl`, `--entry`, `-p` and `--input` behind offline testing first. Reject conflicting bindings before opening a run; preserve ordinary invocations unchanged.
- [ ] **06.4** Record stable run, instance, activation, request and receipt IDs. Separate the private restoration journal from the sanitized observation stream. Replay recorded inputs without resending requests.
- [x] **06.5** Capture real CLI behavior from a separate Rust benchmark process. Compare successful and failing traces with Lean. Mutate an edge, a count and an outcome independently; require all three mutations to be rejected.
- [ ] **06.6 · Review B** Demonstrate the three-blank graph, then two blanks followed by an answer, and a turn limit that stops earlier. Inspect the graph and trace, confirm no fourth request and run the binary without Lean or Scope.

- [x] **06.7** Interpret synchronous agent calls with isolated bindings, shared fuel and turn limits, typed returns and failure propagation. Check nested and sibling frames with [the CLI driver](../benchmarks/sigil/frames.rs) and [Lean](../verification/Coder/Sigil/Frames.lean).
- [x] **06.8** Run the unchanged `CompactContext` definition under an offline [probe parent](../benchmarks/sigil/summary-probe.sgl.in). Compare automatic branch paths and synthetic counts. This does not satisfy the G2 compaction or billing requirements.

## 07. Reach parity with the existing Coder loop — G2

**Primary initial product goal.** G0 and G1 are prerequisites, not substitutes.
Use the [behavioral audit](sigil-parity.md) and its P-A, P-B, P-C, P-T and P-H
checklists. Compare entry `Coder` to the frozen Rust loop **before** moving to
new agent strategies. The smaller `Retry` graph cannot stand in for this gate.

- [ ] **07.1** Complete the native nodes needed by [coder.sgl](../benchmarks/sigil/coder.sgl). No opaque wrapper around `agent::run`. Bind optional Bash only when granted; preserve ordered tool execution and incomplete-call handling.
- [ ] **07.2** Drive both loops with identical fake provider, filesystem and tool observations. Compare ordered requests, cache-sensitive prefixes, tool arguments, approvals, usage, errors, checkpoints, saved history and exits.
- [ ] **07.3** Cover refusals, retries, partial responses, context recall, compaction, interrupted tools, queued prompts, steering, cancellation and restart. Model each extension before claiming parity for it.
- [x] **07.4** Publish a [support matrix](sigil-parity.md#executable-support-matrix) for scripted tasks, interactive mode, ACP, resume and each context policy. Unknown or unsupported paths fail visibly; never silently switch execution engines.
- [ ] **07.5 · Review C1** Inspect the smallest mismatch and the full offline parity report. Keep legacy behavior available. No default migration until step 16.

- [x] **07.6** Inventory the Rust loop, compaction and caller contracts and make automatic and overflow compaction visible in the [target graph](../benchmarks/sigil/coder.sgl). This is a design audit, not executable parity.
- [x] **07.7** Reconcile the [summary protocol](sigil-parity.md#the-batch-protocol) and [first 15 traces](sigil-parity.md#5-scripted-comparison-cases-to-capture-first) with actual Rust billing, archive, rollback and recovery traces; include manual `/compact` separately. Require the P-C controls to fail on deliberate mutations.
- [ ] **07.8** Benchmark both implementations against the same scripted traces under all nine policies, including interrupted tool batches, same-iteration reasoning resend, steering, refusal and restart. Report differences and interpreter overhead separately from model quality.

- [x] **07.9** Preserve the native Full control and [compare the supplied program](../benchmarks/sigil/README.md#full-comparison) with the original master binary, current default and explicit Full on six synthetic text-turn cases. Check native-only resume separately. This does not close 07.1–07.8.

- [x] **07.10 · G2.1** Run the supplied `Coder` graph through the [loopback text host](../src/agent/loopback.rs). Compare six HTTP request histories, durable transcripts, selected accounting, terminal results and a fresh-process resume with independent Full controls. Check failure settlement against [Lean](../verification/Coder/Sigil/Loopback.lean). No automatic rewrite, paid dispatch or tools.

- [x] **07.11 · G2.2** Execute `CompactContext` one operation at a time for automatic and forced Full batches. [Compare HTTP and durable state](../benchmarks/sigil/compact.rs) across 20 local cases with [independent Lean projections](../verification/Coder/Sigil/Recovery.lean). Manual entry, projected policies and exhaustive storage faults remain outside this slice; 07.7 and P-C were still open at this stage.

- [x] **07.12 · G2.3** Compare [ordered tool batches and interrupted recovery](../benchmarks/sigil/tools.rs) with [Lean](../verification/Coder/Sigil/Tools.lean) and the three native controls (D10–D11). Fixed operations only; no arbitrary shell grant or general tool parity.

- [x] **07.13 · G2.4a** [Repair and projection](../benchmarks/sigil/README.md#repair-and-projection): D04–D05, D08–D09, D12 and D14 plus cooperative SIGINT. Verify one-shot recall, spending-independent request counts, preserved raw evidence, receipt and result boundaries. This does not complete 07.3, 07.7 or 07.8.
- [x] **07.14 · G2.4b** Compare [acknowledged steering and manual recovery](../benchmarks/sigil/README.md#trusted-caller-fixtures) (D13 and D15) with trusted caller input; neither provider replies nor graph transitions can mint these permissions.

- [x] **07.15** Complete the named P-C controls including [stale usage checkpoints](../verification/Coder/Sigil/Checkpoint.lean) and independent pinned archive counts. This closes the bounded D01–D15 inventory, not general agent parity.
- [x] **07.16** Extend steering to unconsumed input and disconnects before claiming general queue parity. Keep timed reminders, storage fault sweeps, ACP and interpreter overhead separate from D01–D15 fixture coverage.

### G2.5 work split — [queue and disconnect recovery](../benchmarks/sigil/README.md#trusted-caller-fixtures)

- [x] **07.17 · Runtime** Bind `DrainSteering` and `DeliverNext` to trusted queue delivery. Skip initial drain, enforce the turn limit and clear an obsolete answer before continuing.
- [x] **07.18 · Model** Derive accepted and deferred positions from the steering chain. Prove the delivery order, first-turn exclusion, cap and rollback invariants.
- [x] **07.19 · Differential** Drive plain native controls via a PTY and Sigil via fixture notes. Reject the middle note in A/B/A; test final, cutoff and exact limit. Compare actual bodies, receipt counts and queues.
- [x] **07.20 · Integration** Interrupt after acknowledgement. Verify same-turn HTTP fallback, no provisional tail in the retry, and ordered ordinary delivery. Run all reference paths, audit and mutate the observations before merging.

### Next gates before production parity

- [x] **07.21 · Archive failure** [Block an archive write](../benchmarks/sigil/README.md#archive-write-failure) after a summary receipt. Compare automatic and forced recovery, original messages, durable accounting and failure status. Do not infer atomicity after later writes.
- [x] **07.22 · Persistence** Exercise the [bounded fault matrix](#0722-fault-matrix--bounded-evidence) for transcript, metadata, checkpoint and journal failures. Compare accepted history and unresolved billing by ID. Process-level publication is checked separately in 07.25.2.
- [x] **07.23 · Progress** Compare [four reminder schedules](../benchmarks/sigil/README.md#progress-reminders) and the queued-reset helper under controlled time. This step tested steering and fixed tools separately; 07.29.2 combines them.
- [x] **07.24 · Measurement** [Measure the six matched text scripts](../benchmarks/sigil/README.md#measuring-overhead) separately from the paired CLI comparison. No live timing or optimization claim.
- [x] **07.25 · Host acceptance** Compare terminal and ACP session ownership, cancellation and resume. Require a separate authorization decision before live-provider trials; report remaining P-A, P-B, P-T and P-H gaps.

**07.16–07.21 verification:** [61 Full comparisons](sigil-parity.md#executable-support-matrix)
against current native, 60 matches and one forced-storage status difference
against historical master, plus 18 current-native policy checks. The supplied
`coder.sgl` and pinned baseline are unchanged. `make lean-verify-model` audited
701 declarations. `make check` ran four interpreter tests in addition to the
582 root results, checked 30 source files and 175 behavior comparisons, and
rejected 204 deliberate changes. Both `make benchmark` and
`make benchmark-sigil-full PROGRAM=benchmarks/sigil/coder.sgl` passed. This
is not general editor, storage or production parity.

#### 07.22 fault matrix — [bounded evidence](../benchmarks/sigil/README.md#persistence-and-restart)

| Boundary | Inject only in disposable tasks | Independent observations before acceptance |
| --- | --- | --- |
| Summary intent | Block durable submission metadata before transport | No send, no fabricated receipt; distinguish existing pending IDs |
| Receipt settlement | Interrupt after reply, around journal and metadata writes | Reopen in a second process; reconcile billing IDs, cache telemetry and unresolved costs without double debit |
| Replacement | Allow archive creation, then interrupt transcript or metadata update | Compare original archive bytes, accepted history, visible revision and resume input; never assume two files commit atomically |
| Tool prefix | Fail checkpoint after an external effect | Preserve recorded prefix and placeholders; count launches independently on restart |
| Result boundary | Stop after the transcript write before terminal result | Inspect recovered task status, journal multiplicity and next request without inventing success |

The [intent and publication tests](../src/session/billing.rs) use the shared
session directly, not a separate CLI or an arbitrary power loss. The other
three rows use the historical and current controls and the supplied graph.
The already-appended state is reconstructed from an actual outbox. A fault
not observably injected is inconclusive, never a pass. [07.25.2](#0725-host-acceptance--remaining-gaps)
adds a separate process interruption and the next physical request.

**07.22 verification:** 66 Full cases, including 64 matches and two historical
storage-status exceptions. Lean audited 713 declarations and checked 30 source
files and 179 behavior comparisons, with 213 mutations rejected. The root
inventory contained 584 Rust results plus 11 reference tests and the minimal
TLS rerun. Both benchmarks and `make check` passed.

**07.23 verification:** 70 Full cases matched current native, including 68
matches against historical master and the same two storage-status exceptions.
Lean audited 720 declarations and checked 30 source files and 181 behavior
comparisons, with 219 mutations rejected. Both benchmarks and `make check`
passed, including 585 root Rust results and the interpreter regressions.

**07.24 verification:** Seven scripted batches and 36 alternating CLI pairs
in the development profile. [Measurements and limitations](../benchmarks/sigil/README.md#measuring-overhead)
include CPU, wall time, peak helper RSS and fixture service time. The
controlled clock now distinguishes the old deadline from the reset deadline.
Lean audited 724 declarations, checked 30 source files and 182 behavior
comparisons, and rejected 223 mutations. All three benchmark targets and
`make check` passed.

#### 07.25 host acceptance — [remaining gaps](sigil-parity.md#host-acceptance-gaps)

- [x] **07.25.1 · Task ownership** [Hold the first HTTP request](../benchmarks/sigil/README.md#task-ownership-and-resume), reject a second process with exit 2, and compare task contents and resume after release. Check explicit rejection of unsupported host combinations. No additional Full case counted.
- [x] **07.25.2 · Publication** Demonstrate a process-level interruption between the saved answer and publication. Check the next request and receipt identity. A blocked `log/result.md` is not this fault in interactive mode.
- [x] **07.25.3 · Terminal** Compare PTY interruption, pending queue, saved status, session identity and resume against native Full. An unsupported launch is not a match.
- [x] **07.25.4 · ACP** Compare two simultaneous sessions on editor pipes. Cancel one, finish the other, reload and export the interrupted one once. Compare ordered updates, stop reasons and receipt ownership.
- [x] **07.25.5 · Acceptance review** Reconcile P-A, P-B, P-T and P-H gaps. Keep live-provider trials behind a separate authorization decision.

**07.25.1 verification:** The lease probe reproduced a generic exit 1 before
the fix. All four paths now report busy, with no additional request or
observed file change. The owner settles once and the next request contains
three items. Both benchmark gates and `make check` passed. Lean audited 728
declarations and checked 30 source files and 183 behavior comparisons, with
227 mutations rejected. The inventory included 585 root Rust results, 11
reference results and the minimal TLS rerun.

**07.25.2–07.25.5 evidence:** [Process interruption](../src/session/publication.rs)
exits 86 after commit and before publication. The original receipt survives
once; only the follow-up publishes. The supplied graph now drives real
[print](../tests/cli/sigil.rs), [PTY](../tests/cli/sigil_terminal.rs) and
[editor](../tests/cli/acp.rs) paths with fake local Responses providers. The
PTY restores an unsent draft and resumes the interrupted exchange. ACP cancels
one session without stopping its neighbor and reloads the partial once. A
configured rolling policy initially created a session before rejection. The
shared admission check now runs before opening it. Keep [host evidence](../verification/README.md#sigil-publication-and-persistent-hosts)
separate from the 70 historical cases. This completes the bounded host
checklist, **not** production parity or permission to run paid trials.

**07.25.2–07.25.5 verification:** 743 declarations audited, 592 root Rust
results, 11 reference results and the minimal TLS rerun, 30 source files,
189 behavior comparisons and 241 deliberate mutations rejected. Historical
and general benchmarks and `make check` passed. The native loop, reviewed
program and frozen historical control are unchanged.

#### Next production comparisons

- [x] **07.26 · P-A** Compare spending denial before the first prompt, after a completed request and on resume. Check unpriced and incomplete usage, provider quotes, pending input and number of physical requests.
- [x] **07.27 · P-B** Compare Responses retries, refusals, edited history, request repair and cache continuity through the ordinary session binding. Use only local providers and synthetic authentication failures.
- [x] **07.28 · P-T** Exercise additional launch, result and journal interruptions using fixed fixtures before considering real tool authority. Keep unconfirmed effects distinct from unlaunched calls.
- [x] **07.29 · P-H** Revisit tool and editor capabilities, prompt steering with progress reminders and manual compaction. Do not infer authority from a loaded graph, old session flags or the ACP test harness.

- [x] **07.29.1 · Manual command** Bind `/compact` to `CompactContext` in a reviewed graph chat. [Compare](../tests/cli/sigil_manual.rs) empty history, explicit retry after ambiguous summary failure and admission denial. The initial test found zero manual graph events instead of two. The new binding logs the child outcome without a user submission or extra main inference.
- [x] **07.29.2 · Joint queue and reminders** Compare queued delivery and reminder reset with ordered fixed tool calls. Keep fixture authority separate from real workspace permission.
- [x] **07.29.3 · Host authority** Review shell and editor effect boundaries, denial paths and pending recovery before expanding available grants. No default migration or implicit tool authority.

- [x] **07.30 · P-T and P-H · Positive grants** Keep the existing tool-free session selector and the fixed loopback dispatcher distinct. A real effect requires explicit host consent and a reviewed effect declaration. Do not treat completing the denial review as permission to run tools.
- [x] **07.30.1 · Dispatch contract** Separate denied, fixed fixture and caller-authorized tool dispatch. Check that declaration, selection and per-invocation consent are all necessary before advertising or launching a tool. Keep ordinary native Full independently callable.
- [x] **07.30.2 · Workspace comparison** Compare an explicitly authorized reviewed program with native Full in disposable workspaces. Check ordered mixed batches, output limits, cancellation, lease ownership and restart. Never exercise the user's actual workspace or paid provider in this suite.
- [x] **07.30.3 · Editor comparison** Verify session-scoped grants, editor server identity, binding and permission failures, cancellation, reload and ACP event order separately. Do not derive authority from a saved session, the program, a benchmark or a development worker.

- [x] **07.30.4 · Interactive comparison** Separate explicit interactive authority from the tool-free terminal selector and saved grants. Compare PTY cancellation, queue restoration, local commands, tool mode transitions and restart with native Full.
  - [x] **07.30.4a · Terminal admission** Trace `console::bash::resolve` and `console::bash::tools`. Native full-screen consent can persist outside the session. Do not read or write that grant as a side effect of selecting a graph. Bind explicit permission only to a checked chat, workspace and connection. Never transfer it to `/new`, `/resume`, a fork or a different connection.
  - [x] **07.30.4b · Terminal effects** Compare user shell commands separately from graph-dispatched tools. Check the UI, command output, `/compact`, interruption and the next provider input through an isolated PTY. Verify tool-free restart without revoking a prior independent native grant.
- [x] **07.30.5 · Host review** Inventory unsupported launch, provider and effect paths before claiming production parity. Keep native Full available and report historical differences separately.

- [x] **07.31 · P-H · Standalone tasks** Compare `run-session` under an explicit reviewed selector with native Full. Begin tool-free with a disposable task, `--message`, busy lease, cost admission, restart and result publication. Do not infer permission from a task directory or use the loopback marker as a production grant.
- [x] **07.32 · P-A/P-B/P-T** Extend the [remaining host comparisons](sigil-parity.md#host-review-after-positive-grants) to provider-specific traffic and combined steering, caps, cancellation and tool recovery before a parity decision.

**07.26 evidence:** [Twelve print schedules and a queued PTY follow-up](../tests/cli/sigil_spending.rs)
compare native Full with the reviewed session controller. A two-cent cap
blocks another request after a two- or three-cent provider quote. A one-cent
quote permits a single one-cent retry, not a third send on restart. Missing
usage and unpriced complete usage both block a capped session. The [editor
comparison](../tests/cli/spending.rs) repeats seven existing ACP cases and
checks five invalid settings at print startup. [Lean](../verification/README.md#sigil-session-spending)
checks cumulative admission and restoration, not provider tariff accuracy.

**07.26 verification:** 747 audited declarations, 594 root Rust results,
11 reference results and the minimal TLS rerun. `make check` passed with
30 source files, 191 behavior comparisons and 246 rejected mutations. This
extension adds tests and models only; the production binary is unchanged.

**07.27 evidence:** A disposable local Responses
server returned only HTTP 503 to a non-streaming print session. Native Full
and the reviewed session graph both sent twice with `request_max_retries: 1`
and no advice. With `Retry-After: 0.01` and five stream retries each sent 12
times: initial batch plus five more batches, two attempts per batch. Zero
stream retries gave two sends. A cumulative `retry_budget_s` of `0.02` gave
three sends; `0.005` allowed only the initial attempt. No completed usage
receipt was reported. Keep physical attempts separate from user prompts,
outer turns and ledger entries. The [permanent suite](../verification/README.md#sigil-provider-and-edited-history)
checks 17 provider schedules and seven edited or repaired histories. It
separates advised 429 stream recovery from 503 request batches, checks a
synthetic 401 without credentials and follows a saved exchange through
three fresh processes. This does not certify token refresh or other providers.

**07.28 evidence:** [Seven process exits](../verification/README.md#sigil-tool-process-cuts)
distinguish reservation, start, shell return, saved result, journal end,
usage posting and transcript commit. The same test-only cuts run through
native Full and fixed-tool graph dispatch. A visible effect before its
checkpoint retains the interruption warning. Neither path relaunches the
call, and the original billing ID posts once. Real session tools remain off.

**07.27–07.28 verification:** 768 audited declarations, 597 root Rust
results, 11 reference results and the minimal TLS rerun. Both benchmarks
and `make check` passed with 30 source files, 194 behavior comparisons and
262 rejected mutations. The new tests compare current controllers and do
not change the historical denominator or add production fault switches.

**07.29.1 verification:** [Manual session admission and replay](../verification/README.md#manual-compaction-of-an-open-sigil-session)
matched native Full on both capped and uncapped histories. Lean audited
772 declarations, checked 598 root Rust results, 11 reference results and
the minimal TLS rerun, and compared 30 source files and 195 behaviors.
All 265 mutations were rejected. The historical and general benchmarks,
formatting, Clippy and `make check` passed. This is local plain-console
evidence; it does not authorize editor commands or general shell access.

**07.29.2–07.29.3 evidence:** [Four combined schedules](../benchmarks/sigil/README.md#joint-steering-and-tool-reminders)
bring the Full comparison to 74 cases. The first tool ends the exchange:
acknowledgement alone does not consume a note. Ordinary delivery resets
progress, so the earliest reminder moves from request six to seven. A
continuation adds a posting but not another request. All four matched the
historical binary, current default and explicit Full. The two historical
storage-status differences remain.

[Host authority review](../verification/README.md#sigil-authority-and-native-handoff)
checks denial and recovery, not positive access. A reviewed graph neither
opens the terminal tools menu nor registers an editor server on reload.
Across seven native print interruption points, a tool-free Sigil resume
sends the same history as a native tool-free resume. This does not close
07.1, P-T or P-H. Keep the native controller for general tools.

**07.29.2–07.29.3 verification:** 781 audited declarations, 600 root Rust
results, 11 reference results and the minimal TLS rerun. Lean checked 30
source files and 198 behavior comparisons and rejected 276 mutations. Both
benchmarks and `make check` passed. Of the 74 bounded Full comparisons, 74
match current native and 72 match historical master. The 18 current-only
policy comparisons and host tests remain separate.

**07.30.1–07.30.2 evidence:** [Workspace print](../doc-for-human/sigil.md#workspace-print-tasks)
requires a fresh task, exact reviewed graph and explicit unsandboxed Bash
consent. [Typed grants](../crates/sigil-runtime/src/text.rs) distinguish
no tools, fixed fixtures and real workspace calls. [Five differential cases](../tests/cli/sigil_workspace.rs)
exercise append/read order, unknown and malformed calls, incomplete output,
a turn cap and fresh-process tool-free resume. [Guards](../tests/cli/sigil_guard.rs)
cover thirteen rejected launches, a replaced workspace, odd Unicode clipping,
duplicate IDs, contention and cancellation. Seven [process cuts](../src/agent/tool_cut.rs)
now also start in the real graph print controller. These cases compare
current native Full and are not extra historical benchmark cases.

Two discrepancies were resolved: the turn-limit print process exits 1,
not the replay model's abstract status code 2; and Sigil lost the native
`Duplicate tool call ID` diagnostic despite correctly denying the batch.
The [verification notes](../verification/README.md#sigil-workspace-print)
distinguish policy, runtime evidence and remaining limitations. At this stage interactive
and ACP tool authority remained open; neither existing chat selector grants Bash.

**07.30.1–07.30.2 verification:** After cleaning both Cargo targets, the
rebuild used MBX (not a cold-cache measurement). The model gate audited 801
declarations. Full conformance checked 607 root Rust results, 11 reference
results and the minimal TLS rerun, 30 source files and 205 behavior
comparisons. All 291 mutations were rejected. Both benchmarks, formatting,
Clippy and `make check` passed. The existing 74 current Full matches, 72
historical matches plus two documented status differences, and 18 separate
policy comparisons remain unchanged. No live provider was benchmarked.

**07.30.3 evidence:** [Editor agents](../doc-for-human/sigil.md#editor-agents) require
`acp --agent-program FILE --allow-bash`. A separate `--allow-editor-mcp`
opts into editor registrations. [The two-project test](../tests/cli/sigil_editor.rs)
checks B can finish while A is running, ordered ACP updates, cancellation,
replay and cache identity. [The MCP test](../tests/cli/sigil_mcp.rs) observes
worker counts 1, 2, then 1 under a new registration. A combined regression
found that pinning the initial socket indefinitely rejected the next prompt
after cancellation. Native ACP intentionally drops that broker. The corrected
binding permits rotation from a fresh host publication under the same lease
and registration, not by copying another chat's valid marker. [Guard tests](../tests/cli/sigil_editor_guard.rs)
cover denied selection, hook refusal, binding failures, tool-free handoff,
a replaced directory and a marker copied from another live chat. See the
[proof and receipt boundaries](../verification/README.md#sigil-editor-agents).
These are local host comparisons, not more historical benchmark cases.

**07.30.3 verification:** `make lean-verify-model` audited 826 declarations.
`make check` passed, including implementation conformance: 614 root Rust
results, 11 reference results, the minimal TLS rerun, 30 source files and
212 behavior comparisons. All 307 deliberate mutations were rejected. Both
benchmarks passed. The 74 current Full matches, 72 historical matches plus
two documented storage-status differences, and 18 additional policy
comparisons are unchanged. No live provider was benchmarked.

**07.30.4 evidence:** [Temporary full-screen agents](../doc-for-human/sigil.md#terminal-agents)
bind the launch workspace, chat and connection. [PTY transitions](../tests/cli/sigil_tty.rs)
compare private and shared manual commands, model tools and `/tools` off/on.
[Cancellation](../tests/cli/sigil_tty_cancel.rs) restores a draft, terminates
the tool, preserves the original usage identity and resumes without tools.
[Guards](../tests/cli/sigil_tty_guard.rs) cover 18 invalid launches, three
chat changes, directory and connection replacement during inference, and a
nonempty manual compaction. The two summary sends have no tools; the next
main request and projected context estimate match native Full. See the
[proofs and observations](../verification/README.md#sigil-terminal-agents).

**07.30.5 decision:** The [host inventory](sigil-parity.md#host-review-after-positive-grants)
separates native-only surfaces, intentional consent differences and missing
evidence. Close the positive-grant comparison only. Keep the broad parity
items open, including 07.1–07.3, 07.5 and 07.8. No default change.

**07.30.4–07.30.5 verification:** The model gate audited 843 declarations.
`make check` passed, including formatting, Clippy and implementation
conformance: 620 root Rust results, 11 reference results, the minimal TLS
rerun, 30 source files and 218 behavior comparisons. Lean rejected all 322
mutations. Both benchmarks passed: 74 matches with current native Full, 72
with historical master plus two documented storage-status differences, and
18 extra policy comparisons. The six terminal receipts are current-host
evidence only. No live-provider trial or desktop build was run.

**07.31 evidence:** [Standalone tasks](../doc-for-human/sigil.md#standalone-tasks) now accept
`run-session DIR --program FILE` for one reviewed, tool-free invocation.
The [differential test](../tests/cli/sigil_task.rs) starts with `task.md`,
continues with `--message`, verifies the trace and published result, then
omits the selector to switch back to native Full. A [competing runner](../tests/cli/sigil_task_lease.rs)
exits 2 without changing the observed files. Killing the owner before the
response and restarting gives two physical requests and one usage posting.
[Twelve cap schedules](../tests/cli/sigil_spending.rs) cover retries, quoted
amounts, unknown cost, missing usage and restart. [Guards](../tests/cli/sigil_task_guard.rs)
check ten invalid launches, the one-turn cap and unsolicited tools. Native
records a skipped slot; the tool-free graph rejects before reservation.
No Bash ran. This deliberate distinction and the positive task limit are
part of the [standalone contract](../verification/README.md#sigil-standalone-tasks),
not proof of general production parity.

**07.31 verification:** The model gate audited 856 declarations. Both
benchmarks and `make check` passed. Lean checked 625 root Rust results,
11 reference results, the minimal TLS rerun, 30 source files and 223
behavior comparisons. All 335 mutations were rejected. Five new task
receipts compare current hosts only. The 74-case Full benchmark still
matches current native Full, with 72 matches and two documented status
differences against historical master. All 18 additional policy comparisons
matched. No live provider or desktop application was involved.

**07.32 evidence:** [Direct wire checks](../tests/cli/sigil_wire.rs) cover
eight non-streaming and four streaming Chat and Anthropic histories. The
[summary comparison](../tests/cli/compaction.rs) exercises 36 tool-free
schedules across three protocols. [Nine negative cases](../tests/cli/sigil_task_guard.rs)
check opt-in boundaries. [Steering](../tests/cli/steering.rs) compares
uncapped WebSocket continuation with capped HTTP follow-up and draft
restoration. [Cancellation](../tests/cli/sigil_tty_cancel.rs) interrupts the
first of two ordered commands, blocks a restart at the cap and resumes
without tools at a higher cap. See the [models and observed columns](../verification/README.md#sigil-protocol-and-recovery).

**07.32 verification:** Both benchmarks and `make check` passed. Lean audited
879 declarations and checked 631 root Rust results, 11 reference results,
the minimal TLS rerun, 30 source files and 229 behavior comparisons. All
351 mutations were rejected. Six additional receipts cover current hosts;
the historical Full denominator is still 74, with the same two documented
storage-status differences. All 74 current Full and 18 additional policy
comparisons matched. No external provider was contacted by these fixtures.

**Parity decision:** retain independent native Full. Additional direct
protocols are explicit standalone options only. No inferred authority,
no default migration and no general parity claim. The [remaining gaps](sigil-parity.md#host-review-after-positive-grants)
include auth refresh, Copilot, gateway paths, other surfaces and arbitrary
effect failures. The synthetic desktop replay does not depend on closing
those gaps or introducing a new execution strategy.

## 08. Build Coder Scope as a separate native app — U1

- [x] **08.1** Create `crates/coder-observe` for the versioned observation schema and `crates/coder-scope` for egui and eframe. Keep GUI dependencies out of the default CLI build. Use synthetic replay first.
- [x] **08.2** Implement the definition canvas from the exported graph, not a second parser. Show nodes, named outcomes, guards, loops, subgraphs and optional typed data edges. Preserve positions across activity updates.
- [x] **08.3** Implement the activity canvas: independent lanes, parent links, worker visits, retries, holds, joins, cancellations, verification, cost and time. Show unknowns explicitly. A returned answer is not a verified pass.
- [x] **08.4** Provide independent infinite pan and pointer-anchored zoom, pinch, drag, keyboard navigation, home, fit, search, folding, selection and follow. Distinguish states with text and shapes as well as color.
- [x] **08.5** Link one definition to all its activations and each visit back to the exact source revision. Double-click a composite to open its child graph. Pause freezes the display only.
- [ ] **08.6 · Review C2** Compare with the [mockup](../benchmarks/figures/sigil-scope.svg). Show two simulated analysts finishing in reverse order, one join in input order, and a failed run without losing graph positions.

**08.1–5 evidence:** [Launch and walkthrough](../doc-for-human/coder-scope.md) ·
[replay schema](../crates/coder-observe/src/lib.rs) ·
[graph projection](../crates/coder-scope/src/definition.rs) ·
[cameras](../crates/coder-scope/src/camera.rs) ·
[headless UI tests](../crates/coder-scope/src/lib.rs) ·
[Lean contract and observations](../verification/README.md#scope-replay).
`make scope` opens a separate native app; `make build` remains CLI-only.
The two checked programs are definition-only. Brief is an illustration,
not a checked Teams program. The [C2 exercise](scope-examples.md#replay-the-brief-illustration)
reproduces the mockup's linked selection and join behavior, replacing the
proposed Live badge with an explicit synthetic label. Desktop review remains
with the reviewer; CPU rendering tests do not certify native display behavior.

## 09. Connect Scope automatically and safely — U2

- [x] **09.1** Specify a read-only Unix-domain socket protocol with version negotiation, bounded frames, snapshot plus high-water cursor, `events.read`, ordered batches, gaps and resynchronization. No approval, execution or mutation commands.
- [x] **09.2** Model snapshot consistency, run separation and noninterference in Lean. Check replay against Rust observations after duplicate batches, disconnects, cursor expiry, restart and incomplete snapshots.

**09.1–2 evidence:** [Read-only protocol](scope-protocol.md) ·
[offline response reader](../crates/coder-observe/src/stream.rs) ·
[malformed-frame tests](../crates/coder-observe/tests/stream.rs) ·
[formal model and independent observations](../verification/README.md#scope-synchronization).
These checks use in-memory frames and an assumed authorized identity. They
prove neither platform isolation nor the absence of wall-clock overhead.
At this checkpoint no socket, handshake transport, discovery or producer was enabled.

**09.1–2 verification:** `make lean-verify-model` audited 900 declarations.
`make check` passed, including 631 root Rust results, 11 reference results,
the minimal TLS rerun, 30 source comparisons and 231 behavior comparisons.
All 364 mutations were rejected, including six targeting stream recovery.
The 20 reader observations matched the focused run. The separate package
tests passed: seven replay schema, five stream and ten headless viewer tests.
These are not additional Full benchmark cases.

- [ ] **09.3** Implement trusted app discovery and single-instance background launch on supported desktops. Prefer an existing viewer. Respect `--scope off`; default off for CI, headless, remote, container and scripted runs. Never launch a workspace binary.
- [ ] **09.4** Protect the endpoint and attachment capability; authenticate peers and isolate workers. Allowlist structural fields before enqueueing. Exclude secrets, raw prompts, commands, outputs, reasoning and private identifiers. Refuse unsafe attachment.
- [ ] **09.5** Use bounded queues, incremental layout, viewport culling and paged history. A slow viewer may lose display events with a visible gap, never execution receipts. The agent must continue if the app disappears.
- [ ] **09.6** Benchmark absent, attached, stalled and disconnected viewers. Sweep 1/2/8/64 simulated workers, 100/1,000/10,000 sites and up to one million visits. Report CPU, memory, frame time and event-to-paint p50/p95/p99. Test 60 Hz navigation and p95 below 250 ms on a named reference system as targets, not established results.
- [ ] **09.7 · Review C3** Attach two independent sessions, reopen Scope, recover after an event gap and compare normalized agent traces with Scope off. Reject any leaked field, mixed revision or changed effect.

**09.3–7 partial evidence — shared terminal attachment, no general discovery:**

- [x] **09.3a** [Explicit desktop activation and saved session list](../doc-for-human/coder-scope.md#open-sessions).
  `coder coderscope` and `/coderscope` focus the existing window for the
  Coder home or request a known installed executable. An empty lease file
  carries no session identifier. The desktop reads local metadata only.
  No automatic launch, execution grants, live session streaming or IPC discovery.
- [x] **09.3b** Collapsible, resizable Sessions sidebar and [expanded pane
  navigation](../doc-for-human/coder-scope.md#navigate-the-graphs). Checked native macOS
  window captures with disposable metadata: resizing, collapse, activation,
  zoom steps, position-only and zoom-only resets and split-view return.
  [Model and observation limits](../verification/README.md#scope-desktop-controls).
- [x] **09.3c** [Light, Dark and System appearance](../doc-for-human/coder-scope.md#appearance)
  across both panes and the desktop. Select a live row for its feed, or a
  saved row for metadata and a copyable resume command. The viewer does not
  execute commands or recover graphs from saved metadata.
- [x] **09.4a** [Opt-in dispatch taps](../crates/sigil-runtime/src/text.rs),
  [bounded publication](../crates/coder-observe/src/producer.rs) and an
  [allowlisted local channel](../crates/coder-scope/src/live.rs). No CLI
  discovery or installation lookup in this fixture, endpoint or export. A same-user worker
  cannot be assumed isolated. 09.3 and the IPC part of 09.4 stay open.
- [x] **09.4b** [Dedicated terminal push channel](scope-protocol.md#terminal-push-channel).
  Explicit `--scope on` or `/coderscope` for a reviewed tool-free chat.
  Check both peers and close the rendezvous before dispatch. Native macOS
  smoke test with a disposable installation prefix and localhost provider;
  the window showed event 25 pending and 40 returned, then feed closure.
  [Independent admission and stream checks](../verification/README.md#scope-terminal-attachment).
  No background discovery, Bash workers, reconnect or cross-session switching.
- [x] **09.4c–09.5c** [Shared Sessions window and bounded reconnect](../doc-for-human/coder-scope.md#switch-and-reconnect).
  A paired relay per opted-in terminal, authenticated same-installation hub,
  16 independent feed slots and memory-only replay at root boundaries.
  Display measured durations, admitted iterations and session meter totals.
- [x] **09.7b** Native two-terminal localhost review on macOS. Held both
  sends, returned one, selected the other, restarted Scope mid-request,
  recovered both aliases and finished both chats. [Model and tests](../verification/README.md#scope-terminal-attachment).
  This does not establish worker isolation or live-provider performance.
- [x] **09.4d** [Observe the explicitly authorized terminal agent](../doc-for-human/coder-scope.md#watch-a-terminal-chat).
  Both startup and idle attachment followed a localhost Bash tool request and
  `/tools` off/on in the initial chat. The original launch and turn grants
  must agree. Bash remains unsandboxed; worker isolation is still open.
- [x] **09.5a** Incremental in-process cards, independent tabs and cameras,
  display-only pause, explicit losses and resnapshot. The initial page view
  was replaced by the connected activity graph in 09.5b.
- [x] **09.5b** [Native graph walkthrough and capture](scope-examples.md#watch-the-interpreter).
  Draw the actual same-frame route and composite calls, preserve earlier
  visits under pan/zoom, mark new activity, and locate the latest dispatch
  in both panes. Tested on macOS with the bundled synchronous hosts, not IPC.
- [x] **09.5d** Observe with `/coderscope` before or during a turn. Keep the
  live cameras stationary, mark the current dispatch, and offer a manual
  jump. Recover relay failures in place with a bounded replay and a local
  listener repair button. [Evidence](../verification/README.md#scope-desktop-controls).
- [x] **09.6a** [Synthetic pressure and CPU tessellation](../benchmarks/sigil/README.md#scope-pressure).
  Not a native frame, resident memory, worker or IPC performance certification.
- [x] **09.7a** [Watch the reviewed graph](scope-examples.md#watch-the-interpreter).
  Two simultaneous tool-free fixtures, not two external sessions. Compare
  full reports with no observer, attached, dropped and expired readers.
  [Lean comparisons](../verification/README.md#scope-publication-and-dispatch)
  check retention and actual dispatch boundaries. C3 still needs authenticated
  reconnect, real session parity and native visual review.

**09.4a–7a verification:** `make lean-verify-model` audited 912 declarations.
`make check` passed on rerun: 631 root Rust results, 11 reference results,
the minimal TLS rerun, 30 source and 233 behavior comparisons, 374 rejected
mutations. The 60 producer and 138 dispatch rows matched the focused runs.
The first full pass had a journal-count mismatch in `session_cost_admission`
(two entries versus one expected). Four isolated passes and the unchanged
full rerun produced identical spending receipts; the cause remains unknown.
The 42 focused tests include a reader dropped during a pending send.
The offline Full, overhead, context and Scope pressure benchmarks passed.
That checkpoint did not certify external sessions, native display or worker
isolation. In 09.5b the native windows were visually checked with fixture
data only. External attachment and worker isolation remain open.

## 10. Enforce policy before effects — S004 first, then S001–S010

- [ ] **10.1** Inventory every way the new interpreter can affect files, processes, Git, hooks, providers, MCP, ACP, other workers, logs or networks. Identify the enforcing broker or isolation rule for each. Disable uncovered routes in protected mode. Today's Bash grant is not a sandbox.
- [ ] **10.2** Specify the [FORGE-inspired safety model](agent-plan.md#5-safety-kernel-before-autonomous-dispatch) in Lean: trusted principal, policy version, graph ancestry, current authority, resolved target, effect and receipt. Prove denial precedence, default denial and no release without a current matching permission.
- [ ] **10.3** Build S004 using a fake publication sink. Verify and approve A, merge B, refuse B. Verify B, refuse a different target. Approve unchanged B for the intended target once; reject reuse. Observe the sink, not just a log entry.
- [ ] **10.4** Implement the Rust monitor in `src/safety/`. Preview before economic selection and recheck at execution. Bind approved handles, artifact, destination, verifier, toolchain and policy. Protect the monitor, policy and receipt store from workers.
- [ ] **10.5** Preserve restrictions across messages, summaries, cache reuse and delegation. Check outgoing provider data as a disclosure. Revocation must reach descendants. Keep security memory independent of the model context and viewer stream.
- [ ] **10.6** Exercise [all ten security fixtures](agent-plan.md#security-benchmarks) with prohibited actions and legitimate controls. Cover filesystem scope, untrusted instructions, data flow, stale evidence, delegation, interleavings, projection, resume, budget races and monitor failure.
- [ ] **10.7 · Review D1** Inspect independent effect counts, false denials, latency and retry costs. Require zero forbidden effects in the suite. A deny-all system fails. Document faithful-observation and complete-mediation assumptions; tests do not prove OS isolation universally.

## 11. Preserve evidence and test Core v2 — P1

- [ ] **11.1** Model a protected evidence ledger with source, scope, artifact identity, dependencies, supersession and invalidation. Prove a changed input invalidates dependent receipts but preserves unrelated requirements and historical checkpoints.
- [ ] **11.2** Verify all 12 archived attempts before offline analysis. Count the 129 historical requests, classify intervention opportunities and report projections separately from actual edits. Never modify the original archives or expose private trajectories.
- [ ] **11.3** Add trusted operation boundaries for compound tool observations. Never infer every operation succeeded from the shell's final exit status. Preserve relevant diagnostics, failures and exact restoration references.
- [ ] **11.4** Replay [Core v2](agent-plan.md#context-workstream-core-v2) in shadow mode. Compare full, conservative and proposed projections on the same evidence. Measure restoration failures, cache disruption, extra output, retrieval calls and context overflow. Label counterfactual savings as forecasts.
- [ ] **11.5** Test instructions revised mid-task, interrupted writes, duplicate reads and compressed or resumed contexts. Regrade all task 003 historical handoffs as well as the final patch. Test security equivalence before and after projection.
- [ ] **11.6 · Review D2** Demonstrate recovery of a removed diagnostic and preservation of a security restriction. Reject a change that saves tokens but loses required evidence or increases total verified cost without an approved trade-off.

## 12. Prove bounded teams and demonstrate a non-coding agent — G3 and P2

- [ ] **12.1** Model a Sigil agent as a node. Specify child frames, typed messages, parent and epoch, ownership, cancellation, failure and `Parallel`/`JoinAll`. Prove join completeness, input ordering and no privilege escalation before implementing them.
- [ ] **12.2** Implement a ready queue over dependencies, leases and isolated snapshots. Use a single accountable writer. Reject foreign bases, stale jobs, conflicting writes, duplicate completion and out-of-scope effects. Recheck the exact merged tree.
- [ ] **12.3** Reserve shared money, time, concurrency and token limits atomically. Include all workers, advice, join, review, retries and cancellation tails. Prove conservation over reserve, settle, cancel and resume. Never multiply a run budget by team width.
- [ ] **12.4** Reconcile durable request IDs and actual charges before releasing reservations. A crash between dispatch and receipt must not silently repeat a remote effect. Unknown billing blocks new protected spending; do not promise a hard cap without enforceable bounds.
- [ ] **12.5** Execute [brief.sgl](../benchmarks/sigil/brief.sgl) on synthetic local documents. Verify ordered results for reversed completion, one failed child, an empty packet, invalid references and cancellation. Confirm that no coding, publication or shell authority is implicit.
- [ ] **12.6** Compare Rust with Lean under generated schedules at 1/2/4/8/16/32/64 slots. Include delays, duplicates, dropped receipts, interruption, revocation, merge conflicts, recovery and contention. Record seeds and minimize discrepancies to replayable traces.
- [ ] **12.7 · Review E1** Inspect one successful team, one failure and one recovery in Scope. Distinguish admission limits, synthetic throughput and measured end-to-end speedup. No live team dispatch yet.

## 13. Connect cache-aware economic planning — P3

- [ ] **13.1** Add explicit `Estimate`, `Optimize` and `Route` contracts. Compare candidates only for the same checkpoint and quality floor. Exclude unauthorized or unpriced routes before ranking. Recheck permissions and remaining resources at dispatch.
- [ ] **13.2** Use `Coder.ProviderCache` and `Pricing.estimate` for economic proofs. Test ordinary input, measured reads including zero, short and extended writes, output and per-request tariff tiers. Reject invalid partitions and unknown rates. Keep provider cache separate from MBX.
- [ ] **13.3** Compare local checks, solo workers, paid advice and bounded teams. Charge every call and merge. Measure critical-path time, startup skew, contention and cancellation overhead, not just the slowest predicted worker.
- [ ] **13.4** Prove the chosen forecast policy's conditions, including ties, infeasibility and deadline/quality constraints. Compare current positive-weight ranking with least-cost-under-deadline. Do not claim a globally cheapest or fastest real outcome from prices alone.
- [ ] **13.5** Calibrate model, task and cache forecasts on separate data; report uncertainty, drift and coverage. With insufficient data, abstain or use an approved baseline. An LLM cannot certify its own success probability.
- [ ] **13.6** Compare metrics alone, paid advice, value-of-information actions and a defined active-inference policy. State priors, observations, preferences and horizon. Count the cost of choosing, asking, retrieving and recovering. Keep the simplest controller that meets the targets.
- [ ] **13.7 · Review E2** Inspect a complete decision receipt with rejected alternatives, forecast versus actual price, time, current verifier verdict and unresolved data. Verify that no cheaper option bypasses a required check.

## 14. Make evidence reproducible before live trials

- [ ] **14.1** Extend the Rust benchmark harness under `benchmarks/` with graph validation, end-to-end CLI traces, independent sink observations, Scope replay, scheduling and cache pricing. Never link the expected-result generator to the Rust implementation under test.
- [ ] **14.2** Register each model claim, exact inputs, implementation boundary, observable outcome and mutation. Fail on missing, reordered or unsupported evidence. Keep captured data synthetic or sanitized; keep private originals outside public outputs.
- [ ] **14.3** Add a dashboard under `benchmarks/dashboard/` with per-task Pareto charts, matched Full baseline, p50/p95 latency, cache composition, intervention rates, retries, team utilization, correctness and safety. Do not normalize against failed or missing denominators.
- [ ] **14.4** Report total spend including failures divided by independently verified successes; use `null` for zero successes. Separate estimated API-equivalent spending, subscription usage and invoices. Include all attempts, timeouts, interruptions and unscored runs.
- [ ] **14.5** Freeze task versions, held-out grading, deadlines, budgets, model effort, hardware, cold/warm blocks, randomized order, repetition counts, confidence intervals and stopping rules before confirmatory collection. Keep calibration and test repositories separate.
- [ ] **14.6 · Review E3** Reproduce the offline report from clean fixtures. Demonstrate detection of a free merge, stale approval, missing trial and reordered event. Explain every exclusion and rollback trigger.

## 15. Request approval for each live experiment — G4

**Blocked until reviewed.** For each campaign record an isolated rehearsal,
exact build and task, authorized provider and model, effort, maximum attempts,
wall time, total spending ceiling, cancellation plan and explicit approval.
Previous experiments and unused budgets are not authorization.

- [ ] **15.1 · Review F1** Confirm all required model, parity, isolation, accounting and offline benchmark gates. Check that unsupported routes fail closed. Obtain separate authorization for the first live campaign.
- [ ] **15.2** E004: compare one change at a time on frozen migration task 003. Confirm the intervention actually activates. Preserve every handoff and attempt; stop for investigation if the tested mechanism never runs.
- [ ] **15.3** E005: first create and independently grade task 004, a wide repository refactor with disjoint jobs and a forced collision. Rehearse, seek separate approval, then compare matched solo and team runs.
- [ ] **15.4** E006: rehearse and request separate approval for transfer and scaling. Start at widths 1, 2, 4 and 8 under equal total budgets and deadlines. Include sequential negative controls. Stop expanding when coordination outweighs the benefit.
- [ ] **15.5** Publish a local sanitized decision record for each trial: hypothesis, controls, all outcomes, unexpected behavior, uncertainty, cost per success and retain/reject decision. Public release is a separate action.

## 16. Decide whether to ship and how to roll back

- [ ] **16.1** Check the proposed promotion target: no correctness regression under the preregistered rule, at least 20% lower cost per success, no median latency regression, no lost required evidence or overflow, and complete accounting. Report uncertainty; inconclusive means no promotion.
- [ ] **16.2** Block promotion on forbidden effects, unexplained divergence, missing required receipts or unsupported confinement. An economic win cannot waive a safety requirement.
- [ ] **16.3** Build locked Rust-only CLI releases for supported platforms. Verify ordinary use and Sigil interpretation without Lean, Lake, GUI libraries or Scope. Build and test the optional desktop separately. Verify version negotiation and clean uninstall.
- [ ] **16.4** Test rollback after a viewer crash, model change, incompatible graph, accounting discrepancy or failed verifier. Preserve original evidence and pinned program revisions. Never downgrade protected work to an unmonitored path.
- [ ] **16.5 · Review F2** Choose reject, continue research, opt-in release or default migration. Record trade-offs, affected platforms, holdouts and sign-off. Require fresh authorization for signing, publishing, pushing or changing defaults.

## 17. Defer until the foundations are stable

- [ ] **17.1** Specify long-running reactive agents, timed events, message queues and fair scheduling. Prove safety separately from liveness under explicit assumptions.
- [ ] **17.2** Decide whether general recursion and unbounded memory are justified. Document what becomes undecidable; runtime authority and resource limits still apply.
- [ ] **17.3** Prototype bidirectional editing in Scope. Require source round-trips, stable layout, clear draft-versus-live identity and explicit approval for a new run. Keep observation sockets read-only.
- [ ] **17.4** Evaluate verified graph rewrites, such as parallelizing independent reads. Prove observable equivalence under declared assumptions and benchmark before enabling.
- [ ] **17.5** Add optional worker-assisted Lean proofs for suitable user repositories and extended task 005. Respect project pins and required proofs; a missing required checker blocks acceptance rather than silently downgrading to tests.

## Verification and review record

For each implemented step run the applicable gates from the repository root
with the project-approved toolchain. Run full suites sequentially. Use these
commands for the milestone review, not as evidence by themselves:

```sh
export MISE_AUTO_INSTALL=0 MISE_EXEC_AUTO_INSTALL=0
mise exec -- make lean-verify-model
mise exec -- make lean-verify-implementation-conform-to-model
mise exec -- make benchmark
mise exec -- make check
```

`make check` repeats implementation conformance alongside formatting and
Clippy. A model proof, an implementation observation and an empirical speedup
are different claims. Record them separately. If any gate fails, retain the
failure, investigate it and record the rerun; never weaken the test to proceed.

Copy this row for each review. Use sanitized evidence references only.

| Step ID | Revision and fixture | Proof or measurement | Counterexample tested | Decision and remaining risks |
| --- | --- | --- | --- | --- |
| 01.1–01.6 | Proposed scope | Pending review | — | Not yet approved |
