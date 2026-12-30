# Coder parity audit: what the Sigil graph must reproduce

[Agent guides](README.md) · [Implementation checklist](implementation-plan.md) · [Sigil 0](sigil-language-specification.md) · [Target graph](../benchmarks/sigil/coder.sgl) · [Frozen baseline](../benchmarks/sigil/baseline.toml)

**First goal: reproduce the current agent before optimizing it.** Preserve the
original `master` at `24456e3` as the historical Full control. The later
`0157bac` snapshot records the pre-interpreter branch with a policy selector.
Keep the current native loop independently callable via `--context-policy full`.
[Reproduce the comparison](../benchmarks/sigil/README.md#full-comparison). Run the
same task, grant set, host configuration and scripted observations against two
independent control paths. Shared Rust adapters are appropriate. Calling
`agent::run` from a native `RunCoder` node would invalidate the comparison.

**Status:** this inventory covers the main loop and its immediate host
boundaries, not every Coder feature. The revised `.sgl` is a **design target**.
Rust validates both definitions and exports the graph: 31 + 11 sites,
54 + 21 outcome edges and two starts. The interpreter runs `--entry Coder`
under scripted Full, a [loopback-only Responses host](../benchmarks/sigil/README.md#loopback-text-host) and the [reviewed session profile](../doc-for-human/sigil.md#persistent-sessions). Six successful, empty, exhausted and cutoff histories compare the
HTTP graph with native Full on request JSON, transcripts, selected accounting,
results and a fresh-process resume. [Twenty HTTP compaction cases](../benchmarks/sigil/README.md#loopback-compaction)
exercise actual automatic and forced batches under Full. The loopback host
rejects tools unless [fixed fixture operations](../benchmarks/sigil/README.md#loopback-tools) are explicitly enabled (D10–D11). Separately, a
[synthetic parent](../benchmarks/sigil/README.md#automatic-compaction-probe)
now invokes the unchanged `CompactContext` child. Nine checked traces exercise
selected automatic branches of C01–C10. They assume measurements, cut decisions,
part observations, size comparison and transcript identity. They do not test
real accounting, storage or forced recovery. A separate integration test runs
`Coder` through two simulated summary sends, commit, post-check and main send.
None of these checks establishes complete D01–D15 parity. Keep
[retry.sgl](../benchmarks/sigil/retry.sgl) as a deliberately smaller fixture.

## 1. What the original nine-node sketch missed

1. **Three distinct context operations.** Projection changes what a request
   sees; recall temporarily brings original evidence back; compaction archives
   and replaces active history. They have different pricing and failure modes.
2. **Three independent counters.** An outer loop iteration is not a completed
   main reply or a provider attempt. Overflow and input repair can consume an
   iteration without a usable reply. Reasoning repair can resend inside the same
   iteration. Steering can settle several replies there. Summaries incur their
   own charges without incrementing the main-turn count. Sigil activation fuel
   is a fourth, interpreter-only counter: do not compare it to turns.
3. **Settlement before success.** A rejected, malformed, duplicate-tool or
   interrupted reply may still be billable. Never deduce cost from the presence
   of a final answer. A timeout is not evidence of rejection.
4. **Side effects before finalization.** Tool placeholders must be durable
   before launch. A valid early call may run even if a later call is cut off.
   A duplicate ID invalidates the batch before any tool starts.
5. **User changes during execution.** Edits, steering, queue ownership,
   cancellation and restart change which revision and inputs are authoritative.
   Treating all of them as one `DeliverNext` after an answer loses behavior.
6. **Surface contracts.** Console, resumed scripted work, standalone tasks,
   ACP and maintenance are different callers. User commands such as `/compact`
   are not model decisions. They require their own parity tests.

## 2. Ownership and observable contracts

The following tables extend the **Coding profile** registry, not the Core
profile. A row with several sites specifies their ordering. The graph controls
routes; the native adapter produces a typed observation. The trusted host owns
permissions, cancellation, receipt identity, filesystem checks and provider I/O.
A host fault stops the run unless the adapter explicitly classifies a recoverable
condition the reference handles. All unlisted failures propagate. An ordinary
model result cannot select a privileged recovery path.

`Session` and `Turn` are opaque handles. A `Turn` identifies one outer iteration
and its current attempt state. `BeginTurn` increments the outer loop counter,
not the provider meter. `OpenSession` in a host that already submitted a task
**binds** the existing session; it must not append the prompt again. For a
standalone scripted host it consumes the bound input exactly once. A host may
supply tool schemas only when allowed by the current surface and configuration.

### Startup, iteration and request

[Loop](../src/agent.rs) · [Context](../src/agent/context.rs) · [Control](../src/control.rs) · [Transport](../src/transport.rs)

| ID | Sigil site or owner | Reference behavior and comparison point |
| --- | --- | --- |
| A01 | Host → `open` | Validate route/model, auth, transport and session options; initialize tool exposure and model-specific request format. Capture effective prompt, instructions, tool schemas, cache and stream settings, not credentials. |
| A02 | `open` | Initialize `seen`, empty count, recall flags, forced-recovery latch and reminder state per invocation. Reset adaptive age. Clear incompatible Core anchors and note memory; projected policies disable mid-response steering. |
| A03 | `turn → edit → budget` | Host loop bound first, then interruption/deadline, pending transcript edits and cap check. With a cap, missing spend is an error and equality stops. Do not add a provider request on a rejected iteration. |
| A04 | `drain` | From the second iteration, deliver queued inputs in order before compaction. On failure, return the undelivered suffix to the queue. Reset reminders only after delivery. Preserve attachments and shell-output origin. |
| A05 | `gate → auto → recheck` | Skip both automatic compaction and its post-check when recovering from forced compaction or in a checkpoint policy. Otherwise check spend again even when automatic compaction returns unchanged. |
| A06 | `progress` | If due, insert a native reminder, also in rollback history. Clear transient summaries, update status and record the logical model-call boundary. No separate paid reminder turn. |
| A07 | `context → fit` | `Prepare` is **view construction only**. Derive full-history checkpoint or projected view. Include instructions and tools in the checkpoint input limit. Reject oversized pinned views before any request. |
| A08 | `ask` | `SendAttempt` requests the actual provider wire operation; preserve prompt prefixes, cache key behavior, effort, streaming, output limits, tools and provider-specific grouping. Expose attempt identities and resource observations. |
| A09 | `reason` | On the first `InvalidReasoning`, strip rejected material only if possible, discard the affected stream, rebuild baseline and view, then resend **once within the same iteration**. The turn handle records the retry bit. A second rejection goes to error processing, never a third send. |
| A10 | `prior` | Drain acknowledged continuations before handling the last result, even when it failed. Apply reasoning retention, summaries, cutoff notes and usage per completed continuation. Persist steered inputs, reset progress and observe elapsed timing. |

`SendAttempt` returns an opaque `attempt` on `returned` or first
`badReasoning`; it never exposes a raw response as graph instructions.
`RepairReasoning.unresolved` preserves that attempt for the ordinary error path.
`BeforeRequest` runs once per outer iteration. `Prepare` runs again on the
same-turn retry. The journal's logical call count must not be confused with
physical resends, stream retries or provider receipts.

### Decoding, recovery and settlement

[Decoders and execution](../src/agent.rs) · [Session](../src/session.rs) · [Usage](../src/usage.rs)

| ID | Sigil site or owner | Reference behavior and comparison point |
| --- | --- | --- |
| B01 | `decode` | Capture usage before consuming payload. Decode native tool IDs, text and cutoff; validate **all** call IDs across the invocation before dispatch. A duplicate in the same or a later batch is an unusable reply. |
| B02 | `refusal` vs `unusable` | Refusal resets the stream, emits refusal metadata and settles a turn with an empty tail. Another unusable completed reply records the charge and running metadata but does not dispatch tools. Never double debit. |
| B03 | `image` | On image rejection, prefer restoring a rejected edit for status 400; otherwise attempt eligible image removal. If neither works, propagate. On repair discard the stream and consume a new outer iteration. |
| B04 | `revert` | Invalid input only retries if an accepted rollback exists. Preserve later tool results with that revision. Do not run a tool again when reverting an edit. |
| B05 | `overflow → forced → recover` | Discard the current stream. Distinguish pinned overflow, repeated overflow, unsuccessful compaction and successful forced replacement. A replacement starts a new iteration, not an unconditional free resend. |
| B06 | `accept` | Clear the forced-recovery latch only on decoded success. Apply provider-specific reasoning retention before saving pending work, record summaries and update the usage checkpoint. Never use projected input size as measured full-history usage. |
| B07 | `classify → recall` | Only a complete, tool-free, eligible marker can recall, once per invocation. Set a one-request restoration flag, account the marker turn, reset the stream and continue. No canonical history replacement or second recall. |
| B08 | `classify` | Extract a valid note only on a completed exchange. Preserve native messages. Compute visible text separately, deliver or reset the stream, distinguish a final blank from tool-only or cutoff replies, and update reminders on ordinary nonempty paths. |
| B09 | `finish.empty` | Retain only user items in an empty final tail, account it, retry the first two consecutive blanks and stop on the third. A cutoff is not an empty reply. Recall takes an earlier return path; do not reset the blank counter there. |
| B10 | `finish → tail` or `final` | Record cutoff after tools; account and merge once, preserving concurrent edits and status-line behavior. Save before removing pending work. Finish a projection only for eligible completed turns with unchanged history. Check cancellation after ordinary settlement. |
| B11 | `queue` | A full-screen queue or the last allowed iteration returns the current final answer. Otherwise try in-run queued delivery and continue only when something was submitted. A final answer on the last slot may succeed. |

`DecodeBatch` exposes `receipt` on refusal/unusable, `rejection` on image/input
errors and `reply` on valid decode. `AcceptReply` passes a sanitized reply to
`Classify`. A tool batch takes priority over a cutoff in control flow; the cutoff
flag remains on the turn. `FinishView` is a no-op for non-projected, recalled,
incomplete or invalidated work. Its `ready` outcome does not imply acceptance.

### Tools, interruption and persistence

[Tool loop](../src/agent.rs) · [Shell policy and execution](../src/shell.rs) · [Session recovery](../src/session/recovery.rs) · [Hooks](../src/hooks.rs)

| ID | Owner | Reference behavior and comparison point |
| --- | --- | --- |
| T01 | `reserve` | Create a provider-native interrupted-result placeholder per call. Persist pending assistant items **and usage** and wait for file checkpoints before releasing the first tool. |
| T02 | `tools` | Check cancellation before each call. Decode arguments, issue tool-start and ACP notifications, allocate a unique output log, skip incomplete calls and malformed arguments on cutoff. Preserve order even when the provider accepts parallel tool calls. |
| T03 | Rust shell adapter | Enforce actual tool name, grant, configured environment, hooks, working directory, timeout, output bounds, process termination and private output handling. Do not replace denial with an executed shell. Current Bash is not a security sandbox. |
| T04 | `tools` | Fill the correct native result slot, record each pending update and tool-end observation. Distinguish requested tool count, shell calls with exit codes, killed processes and skipped calls. Raw capture and model-visible output need not be identical. |
| T05 | Host recovery | A crash after reservation, after launch or after a partial batch must not silently replay an uncertain effect. Reconcile durable receipts, interrupted placeholders and transcript edits before the next prompt. |

The batch is still a native adapter contract. If a strategy later changes call
ordering, retries or parallelism, split that decision out into Sigil first.
Do not change tool execution policy while establishing parity.

## 3. Compaction is a subgraph, not a side effect of Prepare

[CompactContext in coder.sgl](../benchmarks/sigil/coder.sgl) · [Rust compaction](../src/compaction.rs) · [Billing journal](../src/session/billing.rs) · [Manual console entry](../src/console.rs)

`Coder` and `CompactContext` are in the same file so the first profile needs
no import mechanism. Use `--entry Coder` in proposed examples. The child takes
a `Session` and an opaque `CompactionTrigger`; it returns `done(report)` with
an opaque `CompactionReport`. Only the host can create a manual trigger. The
`/compact` console command remains outside the ordinary worker graph.

| Trigger | Conditions and handling |
| --- | --- |
| Automatic | If neither latched nor checkpoint, probe on every iteration. A missing limit, size at or below it, or a non-Full projection that fits means **unchanged**. An automatic work failure can return unchanged after failure logging, cancellation check and session preparation. Recheck cost before the main call. |
| Overflow | Checkpoint routes return the original overflow. Already latched returns context-full. Otherwise force a plan, bypassing the ordinary size and projection skips. No cut or soft failure means context-full. A successful replacement latches recovery until a decoded reply, including across edit repairs. |
| Manual | Separate explicit user command, prepared session and configured transport. Skip the automatic trigger and price ceiling for planning. Permit explicit retry of a pending summary, not a budget bypass. Distinguish no older work from a failed explicit request. |

```mermaid
flowchart TD
  T[Begin outer iteration] --> A{Checkpoint or forced retry pending?}
  A -->|yes| V[Build view and check fit]
  A -->|no| C[Probe automatic compaction]
  C --> B[Recheck spending]
  B --> V
  V -->|pinned view too large| P[Stop: pinned overflow]
  V -->|fits| S[Main attempt]
  S -->|decoded reply| D[Clear forced retry latch]
  S -->|overflow| O{Recovery permitted?}
  O -->|checkpoint| P
  O -->|already latched| F[Stop: context full]
  O -->|first eligible overflow| R[Force compaction]
  R -->|no replacement| F
  R -->|replaced| L[Set latch]
  L --> T
  R -->|hard failure| H[Propagate original fault]
```

This view omits unrelated outcomes and the trusted manual entry. Both probes
use `CompactContext`; the `automatic` and `overflow` triggers are not synonyms.

### The batch protocol

| ID | Site | Required behavior and failure witness |
| --- | --- | --- |
| C01 | `measure` | Resolve provider/model overrides, reserve, keep-recent budget, threshold, rising price tier and physical/profile limits. Explicit threshold or opt-out suppresses early price policy, not necessarily physical-window fallback. Report invalid settings. |
| C02 | `measure` | Trust measured usage only with matching request signature, count and prefix fingerprint, including compatible legacy fingerprints. Otherwise estimate afresh. A near-limit projected request can avoid a summary of a large archive. |
| C03 | `plan` | Preserve recent items, previous summary and split-turn boundaries. Never cut through pending tool pairs. Ambiguous duplicate IDs, orphan results, open calls or no eligible cut mean no plan. Produce one or more bounded chunks in order. |
| C04 | `check` | Start the compaction batch and persist running metadata. Hash **all** prompts before paying for any part. An unresolved later prompt blocks the entire automatic or overflow batch, including an otherwise safe first part. |
| C05 | `chunk → admit` | Take one pending part. Check cancellation and remaining spend each time. Respect the summary ceiling and output cap; reject less than 256 available output tokens. No speculative concurrency between parts. |
| C06 | `send → settle` | Submit a tool-free request with the summary cap, restore the ordinary cap, observe timing. Distinguish unsent, rejected, uncertain and reported outcomes. Charge reported usage before decoding, even if the summary is unusable. No main-turn increment. |
| C07 | `append` | Require a complete, visible, tool-free decoded response. Preserve split-turn labeling. Append only validated parts. A later failure does not erase the charge for earlier parts. |
| C08 | `validate` | Construct summary plus retained tail. Reject empty or non-reducing replacement measured with the same estimator. Do not count provider overhead as transcript savings. |
| C09 | `commit` | Check that the on-disk transcript still matches. Archive the original before replacing; maintain rollback, invalidate native boundaries and stale usage, update estimates, save state, account and log the change. Test storage faults separately; do not assume a transactional filesystem. |
| C10 | `failed` | Restore UI state, record failure economics, check interruption and prepare session. For overflow, propagate I/O or plan-limit errors; otherwise recheck spend before returning unchanged. Manual errors propagate. Preserve the original error category through the graph exit. |

`measure.result` is a resolved snapshot. `plan.batch` is a scoped mutable
protocol handle, not a list copied between workers. `chunk.part` identifies
exactly one unprocessed part. `admit.request`, `send.attempt`, `settle.reply`
and `validate.candidate` exist only on their respective successful paths.
`failed` reads the batch's recorded cause. Do not convert cancellation,
interrupted persistence or missing billing evidence into success. In particular,
`unchanged` does not attest that a failing write rolled back; compare actual
session and disk state on the fault path. `ArchiveAndReplace` owns the ordered
storage protocol so no worker can fabricate a successful archive receipt.

### Policies are not interchangeable

| Context mode | Automatic/forced summary | Other behavior to retain |
| --- | --- | --- |
| `full` | Eligible | Native history, measured checkpoint, configured mid-response steering. |
| `marked`, `rolling`, `hybrid`, `selective` | Eligible except while a Hybrid recall is pending. First test projected fit on the automatic path. | Notes are untrusted. Validate spans, closed exchanges, provider and prefix digest. Rolling/hybrid replace old note bodies; hybrid pins users and permits eligible recall; selective has size and savings gates. |
| `core` | Eligible, first test projected fit on automatic path | Host-owned conservative projection and cache anchor protection. Not a checkpoint policy. |
| `cache-first`, `economic`, `adaptive` | Neither automatic nor forced overflow summary | Protect pinned evidence, validate projected input, update cache anchors only on valid completion. Recall needs actual omitted evidence. Adaptive samples close only on eligible successful task completion. |

Test the pending flag separately from the one-use latch. A Hybrid replay
pins the current session, not a pre-compaction archive. Skip both summary
gates, check size including tools and instructions, and do not invite a
second marker. Refusal leaves the first turn paid; a decoded replay
restores ordinary Hybrid routing without resetting the one-use latch.

Model-visible context is not security memory. For parity, record what the
legacy baseline actually preserves. For the future safety kernel, explicitly
prove that compression, projection, reset and resume cannot erase authority
restrictions. Never attribute speculative savings to the baseline.

## 4. What still does not belong in a single task graph

| ID | Host boundary | Missing comparison |
| --- | --- | --- |
| H01 | [Console](../src/console.rs) | Project trust, images, prompt reload, snapshots, idle slash commands, manual compact, terminal queue, private `!!` versus shared `!`, interactive interruption and `done` versus `replied`. |
| H02 | [Standalone task](../src/session/task.rs) | Task locking and resume, prompt versus existing task, initial budget check, hooks, input persistence, result JSON, status and exit code. |
| H03 | [ACP](../src/acp.rs) | Session ownership, MCP refresh, image input, event ordering, tool progress, cancellation isolation and sanitized stop reasons (`max_tokens`, `max_turn_requests`, `refusal`, `cancelled`, `end_turn`). |
| H04 | [Maintenance](../src/maintenance.rs) and preview | The maintenance caller uses its own small turn bound. Preview is a separate tool-free uncommitted request. Neither is a normal graph retry. Preserve isolation or explicitly mark unsupported. |
| H05 | [Transport](../src/transport.rs) and [decoders](../src/agent.rs) | Responses, Chat, Anthropic and Copilot request shapes, routing, auth refresh, stream assembly, choice selection, interrupted writes, retries/backoff, websocket fallback, stop reasons and native tool pairs. |
| H06 | [Session lifecycle](../src/session.rs) | Result journaling, hooks and adaptive task close on every surface. Preserve `stopped_max_turns`, `stopped_max_cost`, `stopped_usage_limit`, `stopped_refusal`, `context_full`, `interrupted` and `error`. Do not reduce them to one `failed`. |

### Host acceptance gaps

[Task lease contention](../benchmarks/sigil/README.md#task-ownership-and-resume)
checks H02. Additional host tests compare the reviewed graph to **current**
native Full using synthetic local Responses, Chat and Messages traffic. The graph borrows the
native session, not its control loop. These tests are not historical cases.

| Gate | Observed now | Still required |
| --- | --- | --- |
| P-A | Task contention, queue restoration, [joint tool and reminder schedules](../benchmarks/sigil/README.md#joint-steering-and-tool-reminders), deadline resets, [spending admission and resume](../verification/README.md#sigil-session-spending) | Broader startup controls and multi-request spending under steering |
| P-B | [Responses retry layers, refusal, cutoff and edited history](../verification/README.md#sigil-provider-and-edited-history), interrupted receipt recovery, [direct Chat and Messages tasks](../verification/README.md#sigil-protocol-and-recovery) | Other surfaces, Copilot, gateway routing, token refresh and provider-specific retries |
| P-T | Fixed tools, cancellation, interrupted prefixes, unsolicited tool denial, [seven single-call process cuts](../verification/README.md#sigil-tool-process-cuts), [tool-free handoff](../verification/README.md#sigil-authority-and-native-handoff), [workspace print](../verification/README.md#sigil-workspace-print), [editor agents](../verification/README.md#sigil-editor-agents) and [terminal agents](../verification/README.md#sigil-terminal-agents) | Broader mixed failure schedules and arbitrary external effects |
| P-H | [Standalone task admission, publication and restart](../verification/README.md#sigil-standalone-tasks), terminal draft restore and resume, ACP cancellation isolation and reload, [terminal and editor denials](../tests/cli/sigil_authority.rs), [editor leases and broker refresh](../tests/cli/sigil_mcp.rs) and [PTY tool transitions](../tests/cli/sigil_tty.rs) | More editor and terminal commands, images, cross-provider and hook lifecycle |

- [Native to graph handoff](../src/agent/tool_cut.rs): begin in native print
  with one permitted fixed call, stop at each of seven checkpoints, then
  resume once without tools on either controller. An earlier call and its
  recorded result or interruption placeholder are history, never a grant.
  Current Full and Sigil agree on replay, original billing identity and
  physical launches. The graph must publish its own success marker.
- [Terminal to editor](../tests/cli/sigil_authority.rs): `/tools` is refused
  locally. Supplying an MCP server on ACP reload rejects the load before any
  replay or binding. Removing only that server allows the two messages to replay.
- [Publication cut](../src/session/publication.rs): two child test binaries
  dispatch real CLI arguments per path. Only the test build arms a thread-local
  exit at entry to `Session::result`. The first process exits 86 without
  unwinding. Its status is `done`, with one answer and one original billed ID
  but no terminal event. A new process sends the prior exchange and follow-up,
  posts one new charge and publishes only the second answer. This is not an
  arbitrary power loss or a test of unmodified historical binaries.
- [Print mode](../tests/cli/sigil.rs): answer, two empty replies then answer,
  exhaustion and three consecutive blanks. Check request bodies, receipts,
  controller selection, rejection of mixed authority and unsolicited calls.
  Fourteen admission denials include settings-derived policy and provider
  errors before a session is created, and a valid editor MCP configuration
  that this profile must reject.
- [Terminal](../tests/cli/sigil_terminal.rs): hold an SSE stream on a real PTY,
  queue a draft, interrupt, verify its return to the composer, discard it,
  exit and reopen with `-c`. The next input retains exactly one partial and
  interruption note and no discarded draft. Compare cache identity and results.
  A separate [grant test](../tests/cli/terminal.rs) alternates native and
  graph launches on one chat. The model tool list and UI indicator both
  follow `on, off, on, off, off` with an explicit revocation on launch four.
- [ACP](../tests/cli/acp.rs): hold two prompts in one editor, cancel only A,
  complete B, reload A in a fresh editor and resume it. Check ordered updates,
  results, separated cache keys, usage ownership, replay and export. The lack
  of a completed receipt for an interrupted exchange does not imply zero cost.

### Tool dispatch boundary

The [runtime](../crates/sigil-runtime/src/lib.rs) restricts a typed
`ToolGrant` at each frame. A declaring child retains the caller's dispatcher;
a nondeclaring child loses it. No frame can promote `Fixture` to `Workspace`.
The [adapter](../src/agent/loopback.rs) checks agreement on send, reservation
and ordered execution. Native Full stays independently callable.

| Caller | Advertised Bash | Execution boundary |
| --- | --- | --- |
| Script, tool-free graph, manual graph | No | No dispatcher; an unsolicited call cannot authorize itself |
| Marked loopback task, `--loopback-tools`, declared optional shell | Yes | Fixed `shell::fixture` allowlist only, including with `--loopback-steering` |
| Fresh `--agent-program FILE --allow-bash -p TASK` | Yes | Reviewed graph, Full Responses and `shell::call` under explicit print consent |
| Fresh `--terminal-program FILE --allow-bash` | Initially yes | Full-screen only. Temporary `/tools` state; no authority after a chat or connection switch. |
| `acp --agent-program FILE --allow-bash` | Yes | Chat-specific binding under the editor lease. Accept nonempty editor registrations only with `--allow-editor-mcp`. |
| Native Full with applicable host permission | Yes | Native host policy and `shell::call`, independent of the graph |

The print host binds permission in memory to the launch directory and first
session directory (paths, device and inode). Recheck before advertising,
reserving, performing and each physical launch, including after a pre-hook.
A duplicate call ID rejects the entire batch before reservation. Lost
permission cannot turn a reservation into permission to launch. A pending
receipt belongs to recovery until settlement. Directory observations are
not race-free confinement; this is the native **unsandboxed** dispatcher.
The print selector does not grant any ACP, MCP or interactive access.

### Executable support matrix

| Surface or policy | Sigil coverage | Independent native comparison |
| --- | --- | --- |
| Offline scripted `Coder` | Full text scripts; no actual grants | Six case projections and [offline CPU, memory and elapsed measurements](../benchmarks/sigil/README.md#measuring-overhead) |
| Loopback Responses, Full | Marked task directory, fresh-process resume, text, repair, compaction, fixed tools, cancellation | Historical master, native default and explicit Full, 51 HTTP cases including a failed tool checkpoint and four [usage checkpoints](../benchmarks/sigil/README.md#usage-checkpoints) |
| [Caller fixtures](../benchmarks/sigil/README.md#trusted-caller-fixtures) | Fixed local WebSocket notes and explicit `CompactContext` entry | Seven steering (including mixed acknowledgements and streaming HTTP fallback) and two manual cases vs plain native controls including historical master |
| [Archive-write failure](../benchmarks/sigil/README.md#archive-write-failure) | Real obstruction before replacement; automatic and overflow-forced | Both match current Full. Master matches automatic; forced effects agree but master masks the storage error as `context_full` (exit 0). |
| [Summary persistence](../benchmarks/sigil/README.md#persistence-and-restart) | Held request, blocked journal, restored outbox and interrupted replacement; two fresh resumes each | All four match current native. Master matches recovered effects but masks the last-good replacement failure as `context_full`. |
| [Progress reminders](../benchmarks/sigil/README.md#progress-reminders) | Tool-enabled Full only, including visibility, disabled, reasoning resend and cap | Four comparisons against all native controls. Time and queued resets checked separately with a controlled clock. |
| [Joint schedules](../benchmarks/sigil/README.md#joint-steering-and-tool-reminders) | Steering at a fixed tool reply; ordinary queued delivery resets progress | Four plain-mode comparisons, including continuation and unacknowledged input |
| Full, marked, rolling, hybrid, selective | Three-process history projection; hybrid fit and one-shot recall | Current native policy settings only |
| Core, cache-first, economic, adaptive | Short resume; both pinned rejection paths for the three checkpoint policies | Current native policy settings only |
| [Console `/compact`](../tests/cli/sigil_manual.rs) | Caller-only `CompactContext` on the open session, no tools or main request | Current Full: empty history, manual retry and admission denial |
| Print, interactive terminal, ACP | Explicit reviewed session graph, tool-free Full Responses | Current native only, local synthetic servers |
| [Standalone tasks](../doc-for-human/sigil.md#standalone-tasks) | `run-session DIR --program FILE`, no tools | Current Full: startup, follow-up, lease, process kill, handoff, caps and result publication. Unsolicited call handling differs. |
| Maintenance, preview | No graph replacement; native paths remain available independently | Not an interpreter fallback |
| [Workspace print](../doc-for-human/sigil.md#workspace-print-tasks) | Explicit fresh Full Responses print with unsandboxed Bash | Current native: ordered and skipped calls, clipping, cancellation, busy lease, interruption and tool-free resume |
| [Editor agents](../doc-for-human/sigil.md#editor-agents) | Explicit Full Responses with Bash and optional editor MCP registrations | Current native: two projects, ordered updates, cancellation, reload, broker reuse and hook refusal. Additional graph-only checks for stale identities and admission. |
| [Terminal agents](../doc-for-human/sigil.md#terminal-agents) | Explicit fresh full-screen Full Responses with temporary Bash | Native comparison of `!` vs `!!`, `/tools`, model execution, queued draft cancellation, manual compaction and tool-free restart. Graph-specific denial tests. |
| Live providers, real credentials, full hook and command inventory | Not verified by the local host tests | Separate authorization for live trials |

The Full comparison covers 74 cases: 51 HTTP, seven steering, two manual,
two archive failures, four summary persistence, four progress and four joint
schedules. Seventy-two match
the pinned master on their stated contracts. The two forced persistence
failures have **intentional status differences** pinned against master and C10. Do not count the six offline projections
again or include the 18 additional current-native policy comparisons in that
historical denominator. These are bounded checks, not policy certification.

### Host review after positive grants

The selector is the boundary. [Console](../src/console.rs), [ACP](../src/acp.rs)
and [standalone tasks](../src/session/task.rs) pass a prepared session to [run_turn](../src/program.rs). With no
selector the native loop remains the default. A selected graph runs the
[interpreter adapter](../src/agent/loopback.rs) or returns an error. A graph
failure is not permission to retry with the native loop.

| Path | Remaining difference or evidence needed |
| --- | --- |
| [Standalone task](../src/session/task.rs) | Native by default. [07.31](../verification/README.md#sigil-standalone-tasks) covers explicit tool-free selection. At a one-turn cap, native records a skipped unsolicited call and stops at the cap; Sigil rejects the reply before reservation. Neither executes Bash. No reviewed standalone Bash profile. Hook failures and arbitrary filesystem interruption schedules remain open. |
| [Maintenance](../src/maintenance.rs) and [preview](../src/agent.rs) | Native maintenance has a separate six-turn bound. Preview is a tool-free uncommitted request. Neither is selected by an agent graph. Keep these separate from user turns and billing comparisons. |
| Launch and resume | The reviewed profiles require exact bytes, Full and a bounded turn limit. Only standalone tasks can explicitly assert direct Chat or Messages instead of Responses. Print and terminal agent launches cannot resume with tools. ACP can reload under explicit new consent. Native persisted grants are not a graph capability. |
| Providers and surfaces | The [direct protocol checks](../verification/README.md#sigil-protocol-and-recovery) cover text, split streams and compaction. Copilot, auth refresh, title generation, image inputs and provider-specific retries need independent comparisons. Do not infer support from the shared transport or from synthetic Responses replies. |
| Effects and recovery | PTY coverage includes capped queue restoration and two-call cancellation with tool-free recovery. Broader hook, cross-host and multi-call failure combinations remain untested. Device/inode checks and marker checks cannot guarantee isolation of arbitrary shell effects, power-loss durability or atomic path resolution. |

**07.32 decision:** Keep the [provider and interruption comparisons](../verification/README.md#sigil-protocol-and-recovery)
separate from the historical 74. The spending limit intentionally disables
live steering. An uncapped continuation can add a posting without a new
socket request, while a capped HTTP call must check cost before delivering
a queued note. Cancellation of an active first tool does not authorize a
second launch. These are bounded results, not a general equivalence proof.

**Decision:** keep native Full and the historical negative controls. The
positive-grant review closes the scoped host comparison, not P-A, P-B, P-T,
P-H, the nine-policy cross-product, or production parity. Neither Coder Scope
nor an optimized execution strategy is required to run these comparisons.

## 5. Scripted comparison cases to capture first

This is the target inventory, not a claim of full coverage. The [loopback
compaction driver](../benchmarks/sigil/compact.rs) exercises D01 (`split`),
D02 (`pending`, `restart`), D03 (`cap`, `split-cap`), D06 (`repeat`) and D07
(`limit`) against independent native controls. [Tool and repair comparisons](../benchmarks/sigil/tools.rs) cover D08–D11 and D14;
D08 compares progress visits, not a timed interactive reminder. [Projection
comparisons](../benchmarks/sigil/projection.rs) exercise D04, D05 and D12
against current native Coder. [D13](../benchmarks/sigil/steering.rs) uses a
completed refusal, not an interrupted socket. [D15](../benchmarks/sigil/manual.rs)
compares an admitted retry and a denial with unknown cost. Assume a valid session,
enough turns, no queued messages or unrelated retries unless specified.
Record the reference result first. Count attempts separately from billing;
the fixture supplies usage and rejection facts. Do not compare wall clocks.

| Case | Inject | Expected distinguishing observation |
| --- | --- | --- |
| D01 | `full`, two valid summary chunks, successful main answer | Summary 1, summary 2, main in that order. Two summary receipts, one main turn, one archive. |
| D02 | Same setup, unresolved prompt hash on chunk 2 | No chunk 1 dispatch. Compare the subsequent automatic failure and spending checks, not just the final answer. |
| D03 | Known spend reaches the cap after the last successful chunk | Replacement may finish, but no following main request. A cap reached before a required later chunk cannot commit a partial summary. |
| D04 | Projected history fits while full history exceeds the threshold | No automatic summary call; preserve the original journal and compare the smaller actual request. |
| D05 | Oversized pinned view under each checkpoint policy | Zero main requests, summary requests and archive writes for that iteration. Stop `context_full`. |
| D06 | Ordinary main overflow, successful forced replacement, overflow again | Two main attempts, one forced batch, no second batch. The next iteration skipped the automatic probe. |
| D07 | First overflow and forced replacement in the last available iteration | Keep the archive and summary charges; no extra main request beyond the loop bound. Distinguish turn exhaustion from repeated overflow. |
| D08 | Rejected reasoning with removable material, then success | Two sends, one outer iteration, rebuilt view, no duplicate progress reminder. An unrepairable second rejection is terminal. |
| D09 | Edited transcript rejected with an image error and an eligible rollback | Restore the accepted revision before trying image deletion. A later turn sees current tool results exactly once. |
| D10 | A completed tool followed by an incomplete call in a cutoff reply | Preserve both slots, one actual launch, cutoff record and continuation. A duplicate ID instead releases zero tools for the entire batch. |
| D11 | Kill the worker after the first real tool effect, before saving its result | Pending placeholders survive; observe the external sink on restart. Do not assume a missing result means no effect. |
| D12 | Hybrid recall marker, unprojected request, second marker | At most one current-history replay per invocation. Both replies must have the reference accounting and visible-output treatment. |
| D13 | Acknowledged steering followed by a failing final response | Earlier response and acknowledged inputs remain ordered and charged once. No duplicate delivery on recovery. |
| D14 | Receipt with usage but unusable main payload vs explicit refusal | Preserve both charges, distinguish ordinary error and refusal, and compare transcript tails and surface stop codes. |
| D15 | Explicit manual compact after uncertain automatic summary | Require explicit user command; compare pending identity, budget admission, private archive and manual status. No automatic retry privilege for a graph. |

## 6. Acceptance and remaining proof work

**Proved subset:** [Sigil compaction model](../verification/Coder/Sigil/Compaction.lean)
checks the checkpoint exclusion, projected-fit skip, unresolved-batch block,
forced-recovery latch and reset, and agreement of two overflow decision models.
It reuses [Billing](../verification/Coder/Billing.lean) and
[Compaction](../verification/Coder/Compaction.lean) for pending identities,
summary accounting and conditional history preservation. The preservation
claim assumes the abstract batch result, unchanged flag and size verdict. It
is **not** a proof of transactional I/O, accurate token estimates or summary
faithfulness. The gate checks selected graph lines, not full graph semantics.

[Recovery.lean](../verification/Coder/Sigil/Recovery.lean) checks bounded Full
observations for C01–C10, including the D06 overflow latch, pending-prompt
suppression, admission, settlement before decode and archive counts. The
[driver](../benchmarks/sigil/compact.rs) compares original archive contents
and selected durable accounting independently of the graph report. The separate
[projection](../verification/Coder/Sigil/Projection.lean), [repair](../verification/Coder/Sigil/Repair.lean),
[tool](../verification/Coder/Sigil/Tools.lean), [steering](../verification/Coder/Sigil/Steered.lean)
and [manual](../verification/Coder/Sigil/Manual.lean) models extend the bounded
comparisons to all fifteen rows. The [checkpoint model](../verification/Coder/Sigil/Checkpoint.lean)
requires a matching request, matching prefix and positive measurement.
Changing the prefix at equal length, changing the request signature or
zeroing the count must invalidate the baseline. These are identity checks,
not integrity guarantees for adversarial storage.

For each family below, first capture a legacy trace using the existing Rust
fixtures. Then run the graph host on the same scripted observations, including
unused trailing replies. Compare ordered effects, actual request contents in a
private harness, normalized public receipts, model and summary counters, tool
side effects, cache partitions, cost-known flags, history hashes, terminal state
and disk recovery. Normalize unstable IDs by bijection, not by deleting their
relationships. Use fake providers and disposable directories only.

- [ ] **P-A** Startup/queue: [steering](../tests/cli/steering.rs), [progress](../tests/cli/progress.rs), [spending](../tests/cli/spending.rs). Mutate queue order or omit the post-summary cap check.
- [ ] **P-B** Errors: [limits](../tests/cli/limits.rs), [history](../tests/cli/history.rs), [Copilot](../tests/cli/copilot.rs). Count a reasoning resend as an outer turn or drop a refused charge.
- [x] **P-C** Compaction: [compaction](../tests/cli/compaction.rs), [context policy](../tests/cli/context_policy.rs). Force the second overflow, permit an unresolved chunk, replace pinned evidence or trust a stale checkpoint. All must be detected.
- [ ] **P-T** Tools: [limits](../tests/cli/limits.rs), [task recovery](../tests/cli/task_start.rs). Interrupt between every placeholder, launch, result and journal boundary. Assert no extra shell launch.
- [ ] **P-H** Surfaces: [product](../tests/cli/product.rs), [ACP](../tests/cli/acp.rs), [terminal](../tests/cli/terminal_product.rs). Test identical scripted failures through each supported launch path. Report unsupported paths, never silently invoke the reference loop.

The full parity run must use the same adapters and limits. Keep the host
transport, journal and provider cache semantics fixed. Measure interpreter CPU,
memory and elapsed overhead separately. Live experiments require separate
approval and come after this gate. No economic strategy may be promoted by
passing these deterministic comparisons alone.
