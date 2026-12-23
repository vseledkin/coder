# Sigil and Coder Scope: programmable agents and live graphs

[All guides](README.md) · [Sigil 0 specification](sigil-language-specification.md) · [Numbered implementation checklist](implementation-plan.md) · [Agent architecture and roadmap](agent-plan.md) · [Safety kernel](agent-plan.md#5-safety-kernel-before-autonomous-dispatch)

**The graph is the program.** Sigil (`.sgl`) describes behavior as named
nodes, typed ports and explicit transitions. Coder is the Rust interpreter;
Coder Scope is the optional native egui viewer. Implement mechanisms in Rust
and compose behavior in Sigil. A Sigil agent is itself a reusable node.

**Status:** the [Rust interpreter](../benchmarks/sigil/README.md) runs
synchronous subgraphs with synthetic replies and an [automatic summary probe](../benchmarks/sigil/README.md#automatic-compaction-probe). A [loopback-only host](../benchmarks/sigil/README.md#loopback-text-host) runs persistent Full text turns and [automatic and overflow compaction](../benchmarks/sigil/README.md#loopback-compaction), plus [opt-in fixed tool fixtures](../benchmarks/sigil/README.md#loopback-tools). The [reviewed session profile](#persistent-sessions) runs tool-free Full Responses chats in print mode, the terminal and ACP, and supports [standalone tasks](#standalone-tasks). Separate [workspace print tasks](#workspace-print-tasks), [terminal agents](#terminal-agents) and [editor agents](#editor-agents) can run Bash with explicit permission. The [Lean models and consistency proofs](#lean-contract-for-sigil-and-coder)
cover a subset. [Coder Scope](coder-scope.md) now displays checked bundled
definitions, synthetic replays and a read-only list of local sessions. A separate developer harness shows a live
pair of reviewed graph runs with scripted hosts. Full Coding equivalence,
executable Teams and general session discovery remain design targets. A
[shared viewer](coder-scope.md#watch-a-terminal-chat) can switch among
explicitly selected Sigil chats and terminal agents and reconnect after restart.

**One program, many tasks.** The program defines roles, decisions, allowed
routes, retries and success conditions. A task supplies data. A deployment
binds models, tools, budgets and permissions. Changing the task should not
change the graph; changing the provider should not require rewriting the
program. A model response is data, never a new instruction to the interpreter.

![Proposed Coder Scope window with linked program and activity graphs](../benchmarks/figures/sigil-scope.svg)

## 1. Authoring and invocation

Available offline, including the [historical Full comparison](../benchmarks/sigil/README.md#full-comparison):

```sh
coder program check benchmarks/sigil/coder.sgl
coder program graph benchmarks/sigil/coder.sgl --format json
coder --program benchmarks/sigil/echo.sgl -p 'Hello'
printf '%s\n' '{"profile":"full","grants":["model"],"turn_limit":1,"replies":["answer"]}' | coder --program benchmarks/sigil/coder.sgl --entry Coder -p test --script -
printf '%s\n' '{"grants":["model"],"turn_limit":3,"replies":["empty","empty","answer"]}' | coder --program benchmarks/sigil/retry.sgl -p test --script -
```

Future examples, **not supported for execution**:

```sh
coder --program benchmarks/sigil/coder.sgl --entry Coder -p 'Repair the failing test'
coder --program benchmarks/sigil/brief.sgl --entry Brief --input packet.json
coder --scope off --program benchmarks/sigil/coder.sgl --entry Coder -p 'Explain this module'
```

`check` and `graph` are offline: no credentials, model calls, user hooks,
network or execution of imported code. Resolve and validate the graph in memory.
With one exported agent, infer its entry. Otherwise require `--entry`. Bind `-p` only to a single `Text` parameter;
validate structured inputs against the entry schema. Reject ambiguous bindings
before allocating a run. Never auto-execute a file discovered in a repository.
A missing, incompatible or invalid requested program is an error, not a reason
to silently fall back to the built-in agent. Omitting all graph selectors keeps native Coder.

### Persistent sessions

**These commands can make paid requests.** Unlike top-level `--program`,
they use ordinary Coder settings, credentials, hooks and session storage.
Use `coder program check FILE` for offline validation. Run the following
from the repository root with a build of this branch:

```sh
graph="$PWD/benchmarks/sigil/coder.sgl"
coder --session-program "$graph" -p 'Explain how git bisect works'
coder --session-program "$graph"
coder --session-program "$graph" -c
coder acp --program "$graph"
```

Use `--context-policy full` **without a graph selector** for the independent
native control. The selector is per invocation, not saved in the chat. Supply
it again when resuming or launching another editor. `--program FILE acp` is
not equivalent to `acp --program FILE`: the former is rejected, so an offline
command cannot silently become an authenticated session.

The first session profile accepts only the reviewed bytes of
[`coder.sgl`](../benchmarks/sigil/coder.sgl). Coder reads, verifies and parses
the file once before running the host. A different file, even a valid edit,
requires a new review. Use the [offline comparison](../benchmarks/sigil/README.md#full-comparison)
for experimental graphs. The graph entry is `Coder`, the provider must be
`openai-responses` and the context policy must be Full. The graph has at
most 64 outer turns per prompt. A lower session limit still applies; an
explicit `--max-turns` above 64 is rejected. For ACP place `--max-turns`
before `acp`.

This is **tool-free chat**, not an agent sandbox. Bash grants, `/tools`
enablement and editor-supplied MCP servers are not supported. A saved
terminal shell grant is not inherited or revoked by graph selection alone;
an explicit `--no-bash` still revokes it. [Recovering a native tool turn](../verification/README.md#sigil-authority-and-native-handoff)
restores recorded results or interruption notices, not permission to run
more tools. If a result is missing, check side effects before retrying.
The host still owns its ordinary
settings, user commands, lifecycle and hooks. The journal's `sigil_graph`
event records the controller revision and graph exit, not the answer or
billing information. A local `/compact` command runs only the reviewed
`CompactContext` child. Its separate journal entry has `entry: CompactContext`
and `status` of `unchanged`, `compacted` or `error`. It does not submit a
chat prompt. An explicit retry can make another paid request; it does not
cancel uncertainty about an earlier summary or override spending controls.
For ordinary chat turns read `result` for the actual host status, e.g. an
interruption. See [verified cases and remaining gaps](sigil-parity.md#host-acceptance-gaps).

### Standalone tasks

Use a [trusted task directory](task-directories.md#select-the-reviewed-sigil-controller).
Both paths below can make paid requests. Choose one per invocation:

```sh
# Native Full
coder --context-policy full run-session /path/to/task --json
# Reviewed Sigil Full, no model tools
coder run-session /path/to/task --program "$PWD/benchmarks/sigil/coder.sgl" --json
```

The same reviewed bytes and Full restrictions apply. Responses is the
only default protocol. For a direct Chat Completions or Anthropic Messages
task, [assert the protocol](task-directories.md#select-the-reviewed-sigil-controller)
with `--program-provider openai-chat` or `--program-provider anthropic`.
This is a tool-free standalone option only. It neither switches providers
nor extends the terminal, editor or print grants. See [protocol and recovery
evidence](../verification/README.md#sigil-protocol-and-recovery). Only the
subcommand accepts this selector. Top-level `--program FILE run-session ...`
is rejected. Do not combine it with `--session-program` or `--allow-bash`.
Pass `--max-turns N` before `run-session` to override the task limit with
1–64 turns. Otherwise the graph caps the configured limit at 64, including
an absent or unlimited setting. A configured zero is a setup error for
Sigil; native tasks still support zero. An invalid selection never switches
to native execution.

The task host holds the directory lease and checks cumulative spending before
adding `task.md` or `--message`. A restart without a message reuses saved
input. The host publishes the result and owns the trace, hooks and settings;
the graph borrows the already-open session for this invocation only. A
fixture marker is neither required nor a grant. An unsolicited tool call
returns an error before reservation, not a synthetic tool result. See the
[standalone comparisons](../verification/README.md#sigil-standalone-tasks).

### Workspace print tasks

**Bash is unsandboxed.** Use this only in a trusted workspace with a
trusted provider. Commands run with your user permissions and are not
confined to the launch directory. Command output can reach the provider.
Both commands below use ordinary credentials, settings and hooks and may
incur charges. Choose **one**, not both, for a real task.

```sh
# Independent native Full
coder --context-policy full --allow-bash -p 'Explain the build'

# Reviewed Sigil graph, fresh print task only
coder --agent-program benchmarks/sigil/coder.sgl --allow-bash -p 'Explain the build'
```

The top-level `--agent-program` requires `--allow-bash`, `-p`, the reviewed graph and
Full Responses. It has the same 64-turn ceiling as `--session-program`.
Use an absolute graph path if running from another project. It rejects
resume, continue, fork, worktree creation, provider switching, subcommands
and other program selectors. The host checks workspace and session directory
identity again before dispatch. These checks do not sandbox the shell or
make path lookup atomic.

To discuss the result later **without tools**, use
`coder --session-program benchmarks/sigil/coder.sgl -c -p 'Summarize the result'`.
The new invocation retains history and billing but not permission to launch
another command. A recorded result or interruption notice is not permission
to retry.

### Terminal agents

Start a **fresh full-screen chat** in a trusted project. Choose one of the
following launches. Both use ordinary settings, hooks and credentials and
can incur provider charges. Bash is **unsandboxed**: commands can access
files outside the working directory and their output can reach the provider.

```sh
# Native Full, with the usual remembered terminal permission
coder --context-policy full --allow-bash

# Reviewed Sigil Full, with permission for this initial open chat only
coder --terminal-program /absolute/path/to/benchmarks/sigil/coder.sgl --allow-bash
```

The terminal selector requires the exact reviewed graph, Full Responses,
up to 64 outer turns per prompt and an interactive terminal on all three
standard streams. It rejects plain mode, `-p`, piped input, launch-time
resume, fork, worktree creation, provider switching and other selectors.
Use the separate print or editor profile for those hosts.

- `/tools` can turn Bash off or on **in the initial chat**. Both the model
  and your foreground shell follow that setting. Sigil neither reads nor
  writes the native Bash consent file on this launch. Project instruction
  trust is a separate choice.
- `!command` shares completed output as context; `!!command` runs without
  adding that output to the model conversation. Neither is a model tool
  call. A private command can still have external effects.
- `/compact` runs `CompactContext` without invoking the main agent. Its
  summary requests have no tools. The next main turn retains its own setting.
- `/new`, `/fork`, `/resume` or a successful connection switch leave the
  graph selected but drop shell authority. Reopening a saved chat does not
  restore it. Use `coder --session-program /path/to/coder.sgl -c` to resume
  without tools. Use native Coder for remembered Bash access.
- Escape can stop a running tool and restore an unsent queued draft. Check
  for side effects before retrying. If the project, session or connection
  has been replaced, verify its identity before a new launch. Identity checks
  are not atomic confinement.

See the [terminal evidence](../verification/README.md#sigil-terminal-agents)
for the exact local comparisons and limitations.

### Editor agents

For a trusted [ACP client](acp.md), choose **one** launch profile. Use an
absolute path to the reviewed graph. As in print mode, use Full Responses,
with at most 64 outer turns per prompt. These are real sessions using your
settings, credentials and hooks. Provider charges can apply.

```sh
graph="$PWD/benchmarks/sigil/coder.sgl"

# Independent native Full with Bash
coder --context-policy full acp --allow-bash

# Reviewed, tool-free Sigil chat
coder acp --program "$graph"

# Reviewed agent with Bash; the editor must supply an empty mcpServers array
coder acp --agent-program "$graph" --allow-bash

# Also allow this trusted editor to supply MCP server definitions
coder acp --agent-program "$graph" --allow-bash --allow-editor-mcp
```

Put the agent flags **after `acp`**. Bash runs as you, without a sandbox
or per-command approval. Trust the editor, projects, provider and any servers
before granting access. The client chooses the project directory for each
chat. The MCP opt-in governs only editor-supplied registrations. It does not
restrict network or file access, your configured servers, or what commands
can do. Tool output can reach the provider.

Each newly opened or loaded chat gets its own lease and in-memory binding.
The graph cannot choose a project, grant itself tools or transfer consent
between chats. A new connection must opt in again. To continue without tools,
restart with `acp --program` and load with `mcpServers: []`. A saved Bash
mode or server name is not permission. Cancelled commands may already have
changed files; check before retrying. Cancellation also drops the live MCP
worker. The next prompt uses a new broker for the same registrations. If a
live directory or broker marker unexpectedly
changes, stop and verify the project and session before reconnecting. These
checks are not atomic confinement. See the [editor evidence](../verification/README.md#sigil-editor-agents).

### First move: express today's Coder

The primary parity target is [coder.sgl](../benchmarks/sigil/coder.sgl),
entry `Coder`, compared to the existing [`agent::run`](../src/agent.rs).
[Read the behavioral audit](sigil-parity.md) for graph boundaries, native
adapter obligations, known gaps and the differential test plan. This is not
a drop-in replacement for all native hosts. The [small retry fixture](../benchmarks/sigil/retry.sgl)
is deliberately narrower, not the baseline for live strategy comparisons.

`Coder` invokes `CompactContext` as a **Sigil subgraph** in the same file.
Automatic compaction and forced overflow recovery enter it separately. Manual
`/compact` belongs to the console, with a trusted trigger. `Prepare` constructs
a view; it cannot silently start paid summarization. The overflow path is:

```text
    decode.overflow   -> overflow
    overflow.pinned   -> fail PinnedOverflow
    overflow.repeat   -> fail ContextFull
    overflow.recover  -> forced
    forced.done       -> recover
    recover.unchanged -> fail ContextFull
    recover.replaced  -> turn
```

Before considering any optimization, compare the loop iteration, wire requests,
main and summary charges, tool effects, recovery, projected context and final
status independently. A returned answer is not a verification certificate.
Do not claim parity for interactive, ACP, resume or any context policy until
its own comparisons pass. Never silently switch to the legacy loop. See the [support matrix](sigil-parity.md#executable-support-matrix) for the bounded repair and projection comparisons.

### Second move: agents outside software development

[The research graph](../benchmarks/sigil/brief.sgl) defines `Analyst` in
Sigil and uses it inside `Brief`. The parent has only five nodes:

```text
agent Brief {
    input packet : Packet
    output report : Report
    needs model, sources.read, sources.validate

    node read     : ReadPacket { packet = input.packet, limit = 8 }
    node analyze  : Parallel { agent = Analyst, doc = each(read.docs), width = 2 }
    node join     : JoinAll { group = analyze.group, order = input_order }
    node write    : Ask { role = host.writer, context = join.notes, schema = Report }
    node validate : ValidateReferences { report = write.reply, docs = read.docs }

    start             -> read
    read.empty        -> fail NoSources
    read.ready        -> analyze
    analyze.started   -> join
    join.failed       -> fail IncompletePacket
    join.completed    -> write
    write.replied     -> validate
    validate.invalid  -> fail InvalidReferences
    validate.passed   -> success(report = write.reply)
}
```

`each(read.docs)` binds each document to the child input `doc`. `Parallel`
creates a group with up to eight jobs and at most two running concurrently.
`JoinAll` waits for the group and collects the child output `notes` in input
order, even if worker 2 finishes first. If a required child fails, stop new
dispatch, request cancellation of siblings and reconcile costs before the
failure exit. A partial-result join would require a distinct contract.

`ValidateReferences` checks references against the packet, not the truth of
every claim. No shell or checkout is implicit. Sending a document to a model
requires an authorized destination. Neither a role name nor `needs` grants it.

## 2. Language contract

### Control edges and data ports

**Hybrid activation:** a node needs control and the exact producer-scoped
inputs. Either may arrive first. Readiness alone does not grant a second
claim, consume a model turn or authorize effects. See the [normative step
rules](sigil-language-specification.md#step-rules) and [Lean activation
model](../verification/Coder/Sigil/Activation.lean).

| Form | Meaning |
| --- | --- |
| `sigil 0` | Proposed syntax revision. Reject unknown versions rather than guessing. |
| `agent A { … }` | A reusable graph with named `input` and `output` ports, one `start` and explicit exits. |
| `needs model, workspace.shell?` | Request model access and optionally a shell. Without the grant, the tool is absent. Check the effects of children too. |
| `node name : Type { … }` | Instantiate a registered Rust primitive or a Sigil agent, binding typed inputs and configuration. Declaration order does not run nodes. |
| `context = join.notes` | Data dependency. Read the output produced by the relevant completed visit, not the last value anywhere in the run. |
| `join.completed -> write` | Control edge. Activate `write` only when the matching join emits `completed`. A data binding by itself never fires a node. |
| `node.outcome -> target when predicate` | Pure deterministic guard over available typed data. No I/O, sampling, clock reads or hidden inference. |
| `node.outcome -> target otherwise` | Fallback when no guard on that outcome matches. No priority based on file order. |
| `success(port = value)`, `fail Reason` | Bind every required output on success or exit with a typed failure. |

The checker must resolve every target, outcome, required input and type.
Prove a single eligible edge per ordinary outcome using a restricted guard
language, or require a rewrite. Reject overlapping guards, missing paths,
ambiguous data at merges and reads from an unvisited branch. Keep bindings
scoped to an invocation and iteration; loop-carried state needs an explicit
handle or feedback port. Never satisfy a read from an earlier failed attempt.
Parallelism requires an explicit primitive, not two matching edges.

Ordinary node outcomes require explicit routes. Host faults such as a missing
receipt, exhausted hard limit, invalid output, cancellation or denied effect
stop the affected execution by default. An ordinary `otherwise` cannot catch a
host fault or grant permission. A task-specific negative result, such as an
invalid reference, is a routable outcome, not a host fault.

### Native node registry and composition

One versioned definition per primitive describes its stable type ID, input
and output schemas, possible outcomes, valid configuration, effect requests,
resource bounds or unknowns, determinism, source of evidence and display
metadata. The checker, interpreter, Scope and generated reference should read
the same definitions. Lean specifies behavior independently; deriving both
expected and observed transitions from the same Rust code would be circular.
A `.sgl` file cannot load a dynamic library or supply a host function.

| Family | Candidate primitives | Contract |
| --- | --- | --- |
| Session and observation | `OpenSession`, `BeginTurn`, `Prepare`, `Classify`, `FinishTurn`, `DeliverNext` | Typed session state and explicit outcomes, not an embedded agent loop. |
| Reasoning and memory | `Ask`, `Recall`, `Restore`, `UpdateBelief` | External inference is visible, charged and validated; a belief is not evidence of permission. |
| Action and verification | `PerformOrdered`, `Measure`, `Verify`, `ValidateReferences` | Request authorized effects and bind trusted receipts to exact inputs. |
| Economics | `Estimate`, `Optimize`, `Route` | Compare eligible alternatives for one checkpoint. Deterministic ranking does not call an adviser. |
| Teams | `Parallel`, `JoinAll`, later `Send`, `Receive`, `Cancel` | Bounded children, typed results, shared reservations and attenuated authority. |

Prefer a reusable Sigil graph for a reviewer, planner or research team over a
new opaque native primitive. A nested agent has its own frame; the parent sees
only declared outputs and outcomes. For v0, reject recursive instantiation and
unbounded child creation. Cycles **inside** a graph are valid under its profile.

### Execution profiles

- **Bounded first:** every cycle consumes a checked finite resource, including
  cycles of local nodes with no provider calls. Cap depth, outstanding requests
  and team width. A step bound does not ensure an external service will return.
- **Reactive later:** explicit waits, deadlines, bounded mailboxes, cancellation
  and resume for interactive or long-lived agents. No blanket termination claim.
- **General is open:** cycles plus sufficiently expressive unbounded memory may
  support Turing completeness. Do not require it for the first release or claim
  it from graph syntax alone. Unrestricted computation would not imply arbitrary
  authority, and general termination could not be decided for every program.

## 3. One graph for interpretation and visualization

```mermaid
flowchart LR
  S[Sigil source] --> T[Parse and validate]
  N[Registered Rust node contracts] --> T
  T --> I[Typed graph and source map]
  I --> R[Coder interpreter]
  I --> D[Scope: definition]
  R --> Q[Typed effect request]
  Q --> B[Policy broker and budget reservation]
  B --> X[Approved host adapters]
  X --> J[Recorded observation]
  B -->|denied| J
  J --> R
  R --> P[Redacted event projection]
  P --> A[Scope: activity]
```

Parsing, resolving names and validating the graph is the entire initial
compilation step. Interpret that graph directly. There is no generated Rust,
bytecode VM or external compiler required to run a new program. Until the
safety kernel exists, exercise new execution paths against synthetic fixtures only.

| Rust package (including proposed extensions) | Responsibility |
| --- | --- |
| `crates/sigil-lang` | Parser, diagnostics, node descriptors, typed graph, validation, source map and graph export. No model access. |
| `crates/sigil-runtime` | Graph interpreter, activation frames, pure transition rules, scheduler and typed effect boundary. |
| `coder` | CLI, native Rust node registry, session and provider adapters, policy broker, receipts and planning. |
| `crates/coder-observe` | Versioned, allowlisted graph/event types, local framing and cursors. No GUI or model SDKs. |
| `crates/coder-scope` | Separate optional desktop executable. Pure egui widgets and painting; eframe supplies the window and graphics backend. |

The workspace has `coder` as its default member. Only the two Sigil crates and root CLI exist so far. Building, installing or
running the CLI must not require graphics libraries, the viewer, Lean, a daemon
or an online compiler. Test this on headless Linux and macOS.

### Interpreter contract

A graph is a hierarchical extended state machine, not a list of function
calls. A native node takes typed inputs, local state and an event. It returns
one of `Completed(outcome, outputs)`, `Suspended(filter)`, `Request(effect)`
or `Failed(error)`. Only a completed outcome takes an ordinary edge. A request
suspends until the broker supplies a matching observation; no direct side
effect from a guard or a node's transition function.

```text
step(graph, configuration, input) -> next configuration + effect intents + events
configuration = active visits + typed bindings + pending requests + joins + ledger
```

Guard evaluation is deterministic. Clocks, provider results, cancellations,
receipt arrival order and scheduler choices are explicit recorded inputs. The
same validated program, bindings and recorded inputs should reconstruct the
same normalized transitions, not regenerate the same LLM text. Replay does
not reissue effects. The private journal is for restoration; the UI stream is
lossy and is never an execution log or source of authority.

- **Identity:** hash the canonical graph, language version and imported interfaces.
  Track the exact source digest and source map separately. Pin host bindings,
  policy and tool versions in the run manifest. An edit creates a new revision;
  never silently swap the machine under a live instance.
- **Static identity:** `(program_id, node_id)` names one declared site. Retain
  source span, parent graph, typed ports and edge identities. Preserve the
  distinction between two sites that instantiate the same node type.
- **Dynamic identity:** `(run_id, instance_id, activation_id)` names one visit.
  Each visit references its static site and causal predecessors. A retry is a
  new activation; a retransmitted receipt is not. Child creation has an
  explicit parent. A join points to each required completion.
- **Compatibility:** reject unknown node contracts, mismatched versions,
  invalid references and stale checkpoints before execution. Validate cached
  graphs as untrusted data. Use the same graph export for CLI and viewer, not a
  second parser that guesses structure from logs.

## 4. Coder Scope: two linked infinite canvases

**Available today:** [open Sessions with `coder coderscope`](coder-scope.md#open-sessions), or [run `make scope`](coder-scope.md) for the native offline
viewer. [Run `make scope-live`](coder-scope.md#watch-the-interpreter) to
watch actual interpreter visits in a local fixture, not a provider session.
In a real Sigil terminal type `/coderscope` for [the live shared viewer](coder-scope.md#watch-a-terminal-chat).
The rest of this section describes the design target, not a claim that all
features are implemented. The mockup is not a screenshot.

Use the native egui approach of Semanteka's `src/desktop/premise_chart_window.rs`
(pointer-centered zoom, drag and smooth pan) and `hyperbolic_tree/widget.rs`
(clipped interaction, keyboard navigation and overlays). No WebView, browser,
JavaScript, rendered screenshot or dependency on the Semanteka checkout.

| Program: what can happen | Activity: what actually happened |
| --- | --- |
| Show typed agent definitions, branches, failure exits, guards, loops, child templates and joins. | Show one lane per live instance, distinct attempts, overlapping work, waits, receipts, denials and joins. |
| Stable layered layout. Group loops and fold nested agents. Overlay active sites and visit counts without moving the graph. | Append left to right with causal edges, not a single timestamp-sorted chain. Fold completed ranges and show concurrent siblings separately. |
| Select a source construct to highlight every matching activation. | Select an activation to reveal the exact definition site, parent, outcome, elapsed time and known cost or “unknown”. |

A definition may contain cycles; observed causal history must not. For the
Brief fixture a single `Analyst` definition lights up twice while two separate
worker lanes run. Replay scrubbing changes overlays, not the program. A red
failure edge and a blocked state are not interchangeable. Distinguish running,
waiting, denied, failed, canceled, verified and unobserved by glyph and text,
not color alone. Never imply that a successful model answer is a verified task.

**Navigation.** Side-by-side by default, stack or maximize either pane. Give
each an independent camera with effectively unbounded world coordinates,
drag-to-pan, pinch/wheel zoom anchored under the pointer, fit selection, home,
search, minimap, keyboard equivalents and optional locally pinned nodes. Zoom
out to groups and counts; zoom in to labels and per-step metadata. Clicking a
node links selection across panes, not camera positions. Live updates never move the camera. A spinner identifies the active
node; an off-screen visit has a zoom-preserving jump button. Pause freezes the display only, never the agent.

**Hierarchy and layers.** Open a composite node to inspect its internal graph.
Show control edges by default and toggle data bindings, child relationships
and approved resource overlays independently. The first viewer is read-only.
A future visual editor should round-trip to `.sgl` text without altering
behavior or resetting the attached run.

**Live authoring.** While viewing a running program, show its immutable graph
immediately and stream overlays. Later, explicitly opening a local source file
in Scope can enable debounced offline validation on edit. On error, keep the
last valid preview with diagnostics and a stale badge. Never conflate a draft
with the attached revision. Source text is not sent over the observation socket.

**Rendering budget.** Decode on a background reader. Apply bounded updates per
frame, request repaint when data arrives, cull invisible geometry and index hit
tests spatially. Lay out new lanes incrementally, preserve the user's viewport,
aggregate older visits into expandable pages, and cap memory. Never recompute a
force layout over the entire history on every event. If old detail is unavailable,
show an explicit gap. Initial targets, not measurements: smooth 60 Hz navigation
on a named reference Mac and p95 event-to-paint below 250 ms under normal load.

## 5. Automatic discovery and local socket

**First attachment is explicit. Existing opted-in relays can reconnect.** The explicit terminal observer uses a
[separate push channel](scope-protocol.md#terminal-push-channel), not v1. The explicit Sessions command uses a window lock, not a session endpoint. The [v1 contract](scope-protocol.md) and
[reader and producer models](../verification/README.md#scope-synchronization)
cover bounded structural observations, not external attachment. The developer
fixture uses a private in-process channel, not an IPC transport. The richer metadata
below is a future design, not accepted by v1. Agterm's documented separation of a tree snapshot and `events.read` with a
run ID and sequence cursor is the inspiration. Use a distinct **read-only**
protocol, not Agterm's socket, control commands or wire format. Coder owns the
run and its local endpoint. Scope can exit and reconnect without owning the run.

1. **Detect.** Default `--scope auto` for interactive desktop sessions. Prefer
   an authenticated existing viewer; otherwise recognize a compatible installed
   app via trusted user installation metadata or a verified platform app bundle.
   Start it once in the background without stealing focus. Never execute a
   workspace file, arbitrary `PATH` match or repository-supplied command. A
   private rendezvous record lets one viewer discover multiple local runs.
   Pass only a rendezvous identifier, never prompts or credentials, to startup.
2. **Respect the host.** No viewer installed means continue normally without
   a listener. `--scope off` disables discovery, launch and export. Headless,
   CI, scripted, remote and container runs default off. Explicit `--scope on`
   requests attachment for a trusted local session. Failures warn once outside
   machine-readable stdout; never block or change model/tool execution.
3. **Connect.** Use per-run Unix-domain sockets in a private user runtime
   directory on macOS/Linux, owner-only modes, peer credential checks and a
   one-session capability exchanged through protected local IPC. Same-user
   identity alone does not distinguish an untrusted worker. Isolate workers
   from the socket directory and grant channel. If this cannot be guaranteed,
   disable export for the protected run. Validate owner and liveness before
   removing a stale endpoint. No TCP fallback or remote control methods.
4. **Synchronize.** Negotiate protocol version and limits. Use bounded,
   length-prefixed UTF-8 JSON frames initially. `snapshot` returns the static
   graph, current activation summary and a consistent high-water cursor `N`.
   `events.read(run, after: N, limit)` waits briefly or returns an ordered batch
   with the next cursor. A bounded non-destructive ring serves independent
   readers. Deduplicate by `(run_id, seq)`. On restart, gaps, overflow or an
   expired cursor, mark incomplete history and fetch a fresh snapshot. Never
   combine runs or infer success from a disconnect.
5. **Protect performance and privacy.** Project only approved structural fields
   before enqueueing. Use opaque IDs, safe labels and enumerated reason codes.
   Exclude free text, paths, model reasoning, prompts, commands, credentials,
   raw tool results and private transcripts. Even user-defined names can leak
   data; replace with aliases unless approved. Limit frame size, queue, clients
   and request rates. Drop viewer updates and signal a gap under pressure;
   never drop a required execution receipt. No implicit trace persistence.

Illustrative public-safe event shape, not a real session:

```json
{"v":1,"run_id":"demo","seq":17,"program_id":"brief-v0","node_id":"ask","instance_id":"worker-2","activation_id":"a9","parents":["a6"],"kind":"finished","elapsed_ms":180,"cost_units":null}
```

`seq` orders observations, not causation. `parents` explains the dependency.
Show `null` as unknown. A price display also needs a unit and tariff identity
from the run manifest. Graph projection must not change provider prefixes,
cache behavior, permissions or tool inputs. Measure overhead independently.

## 6. Delivery and independent evidence

### Lean contract for Sigil and Coder

**Both require Lean modeling and consistency proofs.** Keep three questions
separate: what does the language permit, what does the host do, and do they
agree at the same observation boundary? A passing proof on each side is not
by itself a proof that the two agree.

| Layer | Checked now | Next obligation |
| --- | --- | --- |
| [Sigil rules](../verification/Coder/Sigil.lean) | `route_iff` relates the evaluator to a declarative edge rule. `deterministic`, `conflict` and `missing` cover uniqueness and rejection. | Check the loader, type and port rules, activation scope and graph-wide progress for the bounded profile. |
| [Coder agent](../verification/Coder/Agent.lean) and [host composition](../verification/Coder/Design.lean) | Limits, terminal behavior, tool counts, transport and journal composition. | Specify each native node's I/O, effects, interruption, receipts and resource bounds independently of its Rust implementation. |
| [Sigil–Coder consistency](../verification/Coder/SigilCoder.lean) | `step_agrees` and `history_agrees` compare the modeled reply transitions. `valid_history` transfers Coder's bounds. `transport_agrees` relates the same projection to transport fallback. | Extend the correspondence to typed inputs, tool order, suspensions, joins and shared resource reservations. |
| Rust implementation evidence | Existing Coder CLI comparisons and source checks for `finish.empty` and six overflow edges in [coder.sgl](../benchmarks/sigil/coder.sgl). | Observe the real parser and interpreter independently with scripted tools, then compare normalized traces against Lean and mutate each critical decision. |

The first consistency theorem quantifies over any finite sequence of modeled
replies, turn limit and fixed Bash permission. It compares status, calls, tool
slots, executions and consecutive empty replies after every prefix. The model
allows at most one tool per reply. No queued prompts, steering, recall or
compaction. Transport comparison allows upgrade rejections followed by replies,
not arbitrary transport failures. Neither the general parser nor the complete
`.sgl` file is proved correct. The source check is a regression guard, not an
interpreter. Changing the retry bound from three to four must fail that check.

For each new construct: state assumptions and observable behavior, model and
prove local invariants, establish a correspondence theorem, then implement in
Rust. Register theorems in `verification/Audit.lean`. Require positive cases,
failure cases and a mutation that would expose disagreement. Keep economic
proofs on `Coder.ProviderCache` and its shared `Pricing.estimate` kernel. Run
`make lean-verify-model` and `make lean-verify-implementation-conform-to-model`.
Scope only receives a sanitized projection; it must not change execution.
Neither the interpreter nor the desktop needs Lean installed in production.

### Remaining gates

The first useful demo is small: open the two fixtures, display their validated
structure, feed deterministic fake effects through the Rust interpreter, and
click a join to inspect both parents. No inference or real external writes.

| Gate | Deliverable | Independent acceptance test |
| --- | --- | --- |
| G0 | Lean graph, node and trace semantics | Prove deterministic routing given an outcome and snapshot, typed port availability and bounded progress for the sequential subset. |
| G1 | Rust checker, interpreter, graph export and fake host | Compare CLI observations to Lean. Reject dangling ports, stale values, overlapping guards and unbounded loops. Mutate an edge and require a mismatch. |
| G2 | Existing Coder expressed in Sigil | Feed the legacy loop and new interpreter identical scripted provider/tool observations. Compare ordered requests, cache-relevant inputs, accounting, tool order, exits, queue, refusal, recall, empty-turn and cancellation behavior. No fallback hiding mismatches. |
| U1 | Separate Scope crate and two panes on G1 fixtures | One static site maps to repeated visits. Selection works both ways. Pan and cursor-anchored zoom are stable. Test no-graphics CLI build and viewer absence. |
| U2 | Discovery and local observation | Test concurrent runs, stale endpoints, disconnect during snapshot, cursor loss, slow viewer, malformed frames, forbidden fields and viewer crashes. Compare normalized agent traces with Scope on and off. |
| G3 | Multi-agent and non-coding semantics | Prove child authority bounds, join completeness, ordered aggregation and shared reservations. Replay reversed completions, duplicate receipts and failures. Verify Brief has no implicit coding capabilities. |
| G4 | Opt-in live execution | Require the [safety suite](agent-plan.md#security-benchmarks), parity evidence, reviewed adapters, isolation and separate spending approval. No default switch by benchmark alone. |

Run U1 alongside G2 after G1. Before G3 use **recorded synthetic** parallel
traces for the UI, not real workers. Keep `verification/Coder/` models separate
from Rust. Prove conditional properties of the formal interpreter, then compare
actual Rust CLI/socket observations. Neither graphical snapshots nor agreement
on examples prove arbitrary source programs safe or generated answers correct.

Proposed `benchmarks/sigil/` measurements: graph loading and diagnostics,
graph size, execution overhead against the current loop, bytes per event, replay
accuracy, event-to-paint p50/p95/p99, frame times, CPU and peak memory. Sweep
1/2/8/64 simulated workers, 100/1,000/10,000 static sites and up to a million
visits; test both idle and burst traffic. Record hardware, DPI, viewport and
visible node counts. Compare absent, attached, lagging and disconnected viewer
states. A changed effect, leaked field, silent gap or mixed revision blocks
promotion regardless of FPS or price.
