# Sigil 0: symbolic agent graph language

[Agent guides](README.md) · [Implementation checklist](implementation-plan.md) · [Scope and runtime design](sigil.md) · [Review fixtures](../benchmarks/sigil/README.md)

**G0 review draft.** Source files end in `.sgl`. This document specifies what
a conforming implementation must do. The [Rust subset](../benchmarks/sigil/README.md)
checks Core and the Coding fixture and runs synchronous subgraphs with
scripted replies, including the [bounded Full text path](../benchmarks/sigil/README.md#full-comparison) and a synthetic automatic compaction probe.
It accepts up to 256 KiB per file, 64 agents, 64 inputs and outputs each,
256 sites and 1,024 outcome edges per agent, 128-byte identifiers and u64
naturals. It reports the first error at a primary token, not all related spans.
Generic schemas, parallel children, suspension and durable replay remain open. The [proof boundary](#9-proof-boundary) is narrower than
the language. Validation does not authorize live effects. Only the reviewed
`coder.sgl` revision is admitted by the explicit [persistent session profile](../doc-for-human/sigil.md#persistent-sessions).

## 1. The graph is the program

A declaration creates a **site**, not a running worker. Each execution of a
site is a **visit**. An edge activates a site; a binding supplies a value.
Neither event alone is sufficient. Coder interprets the resolved graph directly.
There is no generated Rust or separate instruction stream for Scope to reverse
engineer. Source order, screen coordinates and scheduling priority are distinct.

```text
sigil 0
agent Echo {
    input text : Text
    output text : Text
    node copy : Identity { value = input.text }
    start -> copy
    copy.done -> success(text = copy.value)
}
```

If the text arrives first, `copy` remains inactive. If control arrives first,
the visit waits for that text. On the first eligible scheduling decision it
claims one activation ticket, publishes the value under its own visit ID and
emits `done`. The exit binds `output.text`. Replaying either delivery cannot
run the same visit again. An empty `Text` value is present; missing data is not
an empty string. This graph has no model or shell capability.

### Profiles and compatibility

- **Core:** finite definitions, bounded runs, typed ports, pure numeric guards,
  explicit failures, one ordinary successor and a closed primitive registry.
  First acceptance targets: [Echo](../benchmarks/sigil/echo.sgl) and
  [Retry](../benchmarks/sigil/retry.sgl) with scripted effects only.
- **Coding:** [coder.sgl](../benchmarks/sigil/coder.sgl) contains entry `Coder`
  and its `CompactContext` subgraph. The [parity audit](sigil-parity.md)
  specifies their additional host contracts. Core rejects Coding primitives before entry.
  The explicit scripted Full profile recognizes the Coding registry but
  supplies only text replies and automatic probes. Visiting an unavailable
  recovery or tool operation fails rather than emulating success. No implicit
  call to the old agent loop. The separately selected [loopback fixture](../benchmarks/sigil/README.md#loopback-text-host) supplies a local Responses transport and persistent task for
  Full text turns and [ordered automatic and overflow summary batches](../benchmarks/sigil/README.md#loopback-compaction), plus [opt-in fixed tool fixtures](../benchmarks/sigil/README.md#loopback-tools). Its grant comes only from the CLI,
  never from program data or a script. Its [policy file](../benchmarks/sigil/README.md#repair-and-projection)
  selects the context policy. Repairing rejected reasoning rebuilds the view
  within the turn; each view and attempt gets a fresh identity. Image or
  input repair consumes the turn. Recall grants one original-evidence view
  per invocation, not another inference budget.
  The [persistent session profile](../doc-for-human/sigil.md#persistent-sessions) binds an
  existing tool-free Full Responses session to `OpenSession`. The host
  submits the user input exactly once before entering the graph. The graph
  receives no second copy of the prompt. The binding borrows the session
  for one invocation, including continuation settlement; the host retains
  its lease, cancellation flag, presentation and publication responsibilities.
  A [standalone task](../doc-for-human/sigil.md#standalone-tasks) uses the same borrowed
  binding with `Denied`. The task host checks the lease, configuration and
  cumulative spending before submitting input. A resume without `--message`
  reuses saved history, not a second copy of `task.md`. Neither directory
  contents nor a loopback marker can select the controller or grant tools.
  For tool-free standalone work only, the caller may explicitly require a
  matching direct Chat or Messages route instead of Responses. This check
  does not alter routing. The same graph receives normalized outcomes from
  the native protocol decoder and never handles raw provider replies.
  A distinct [agent print profile](../doc-for-human/sigil.md#workspace-print-tasks) binds a
  fresh session only. For an [editor agent](../doc-for-human/sigil.md#editor-agents), the
  connection template cannot execute. The host binds a distinct chat under
  its ACP lease to a session ID, directory identities and the published MCP
  marker (including removed names). Editor registrations need separate consent.
  A changed binding cannot dispatch a call, even after a previous offer.
  A [terminal agent](../doc-for-human/sigil.md#terminal-agents) binds only the initial
  full-screen chat, its connection and the launch directory. A menu can
  disable and restore that live grant but cannot change native grant storage.
  Selecting another session or connection attenuates to tool-free chat.
  The host supplies one `ToolGrant`: `Denied`, `Fixture`
  or `Workspace`. `workspace.shell?` preserves the inherited value, never
  changes it. Without this declaration the frame receives `Denied` and no
  descendant may restore the lost capability. `SendAttempt`, `ReserveBatch`
  and `PerformOrdered` must agree on the grant. The host, not the schema,
  selects the dispatcher and retains the command data. A grant is not a
  graph literal, script input, prompt, receipt or persisted session flag.
  A separate manual binding accepts only the local `/compact` entry, not
  `OpenSession`. The console supplies the prepared session to `CompactContext`
  without appending a user item or authorizing a main model turn. Include
  the parent's active tool schema when measuring the projected context,
  not in the summary request or the child grant.
- **Teams:** [Brief](../benchmarks/sigil/brief.sgl) adds structured groups and
  joins. Its syntax is reserved here so the design can be reviewed together.
  A Core-only implementation reports `UnsupportedFeature`, not serial emulation.
- **Later:** reactive waits and general recursion need a separate versioned
  contract. No Turing completeness or termination of arbitrary programs is
  claimed. Computation does not confer authority.

## 2. Lexical and concrete grammar

Files are UTF-8 without a BOM. Normalize CRLF to LF for tokenization and retain
byte offsets in the original file. Reject lone CR, NUL and invalid UTF-8.
Identifiers are case-sensitive ASCII. Space, horizontal tab and LF separate
tokens; `//` through end of line is whitespace outside strings. Whitespace
is insignificant except to separate adjacent words or numerals. Use longest
matching tokens. Braces, commas and the fixed shapes of declarations delimit
items; there is no optional semicolon or implicit edge from a line break.

EBNF below uses quoted terminals, `[ ]` for optional parts, `{ }` for repetition,
`|` for alternatives and `,` for concatenation. `json-string` is the JSON string
production with valid Unicode scalar values only; reject unpaired surrogates.

```ebnf
file          = "sigil", "0", agent, { agent } ;
agent         = "agent", name, "{", { input }, output, { output },
                [ needs ], node, { node }, start, edge, { edge }, "}" ;
input         = "input", name, ":", schema ;
output        = "output", name, ":", schema ;
schema        = name, [ "<", schema, ">" ] ;
needs         = "needs", capability, { ",", capability } ;
capability    = name, { ".", name }, [ "?" ] ;
node          = "node", name, ":", name, "{", [ bindings ], "}" ;
bindings      = binding, { ",", binding } ;
binding       = ( name | "agent" ), "=", value ;
value         = reference | nat | json-string | "true" | "false" | name
              | "each", "(", reference, ")" ;
reference     = ( "input" | "host" | name ), ".", name ;
start         = "start", "->", name ;
edge          = name, ".", name, "->", target, [ guard ] ;
target        = name | "fail", name | "success", "(", bindings, ")" ;
guard         = "when", reference, comparison, nat | "otherwise" ;
comparison    = "<" | ">=" | "==" ;
name          = ( letter | "_" ), { letter | digit | "_" } ;
nat           = "0" | nonzero, { digit } ;
letter        = "A" … "Z" | "a" … "z" ;
digit         = "0" | nonzero ;
nonzero       = "1" … "9" ;
```

Literal words above are reserved, including `host`, `each` and `otherwise`.
The reserved `agent` binding key is allowed only on `Parallel`.
A type name in a binding is not a value lookup. Parse a word followed by `.`
as a reference and a lone name as a symbolic constant resolved against the
expected field type. There are no implicit calls, string interpolation,
path-based imports, expression evaluation or dynamic code loading. Apart from
ordering declaration groups as shown, reordering valid sibling declarations or
edges cannot change the selected route. No trailing commas in revision 0.

**Entry:** with one agent infer it, otherwise require an explicit entry name.
A file containing child agents needs an explicit `--entry Coder` for the coding
example. Only the host can bind opaque handles, including a manual compaction
trigger. Neither text nor JSON can create one. The [manual fixture](../benchmarks/sigil/README.md#trusted-caller-fixtures)
requires `--entry CompactContext --loopback-compact`, the exact session,
trigger and report signature and only summary-batch primitives. A normal
`Coder` invocation cannot select manual mode. `DrainContinuations` persists
completed steering batches by acknowledgement position before final decoding.
An acknowledgement without a continuation does not consume a position.
A tool response ends the socket exchange. Unconsumed positions return in
original order, including duplicates. After a tool turn, ordinary delivery
on the next admitted turn resets the progress interval **before** polling
`BeforeRequest`. An earlier continued reply has its own usage but does not
cause an extra progress visit. See [joint schedules](../benchmarks/sigil/README.md#joint-steering-and-tool-reminders).
A dropped continuation releases no batch. Its HTTP fallback is still part
of the same `SendAttempt`. `DrainSteering` skips delivery on the first outer
turn and submits pending input before later automatic probes. `DeliverNext`
requires the finalized answer's session and another available turn to submit
ordinary input. Delivery invalidates the prior answer; returning that stale
port is `SG103`. The last allowed turn can still return its current answer.
Bind `-p` only to a sole `Text` input. Structured input uses an object with
exactly the declared fields. Reject duplicates, surplus or missing fields and
conflicting input methods. Check graph and inputs before opening a run. Never
execute a discovered repository file automatically or fall back to a different
program after validation fails.

## 3. Types, names and primitive contracts

Declared agent names and registry node type names share one namespace, so a
file cannot shadow a native primitive. Each agent has separate input, output
and site namespaces. Names must be unique within each namespace. Outcomes and
ports are local to the producing node. Resolve all references, including forward
references, before effect admission. Reject duplicate bindings and capability
names, even if their values agree. Reject recursion in the agent dependency
graph. A child type exposes its input names, `done` on success and declared
outputs. A child failure fails its caller unless an explicit group contract
handles it.

**Types.** `Nat` is a nonnegative integer, `Bool` a truth value, `Text` a
Unicode string, `List<T>` an ordered homogeneous collection. Use exact nominal
equality, not string coercion. A host may reject oversized input explicitly;
never wrap, truncate or round. Arithmetic for guard endpoints must accommodate
`k + 1` even at the largest supported source literal. `Role`, `Policy`,
`ToolSet`, `Session`, `Turn`, `Context`, `Reply`, `Classified`, `Answer`,
`Calls`, `RecallRequest` and the research schemas are registry types. A handle
is host-issued, scoped and opaque. Text or a model response cannot manufacture
one. A schema name such as `Report` binds a `Schema<T>` parameter, not a value
of `T`. No implicit conversion between counts, prices and durations.

**Registry.** Pin a versioned manifest before validation. Each definition
specifies type ID, input/output types, optional parameters and defaults,
outcomes and which ports exist on each, requested effects, determinism,
resource bounds or unknowns, receipt format, failure behavior and display
metadata. No eager execution during discovery. An agent instance uses the
same port and outcome interface as a native node. Prefer reusable Sigil graphs
over adding a native primitive for a whole strategy.

### Initial registry contracts

These signatures cover the Core fixtures. The Coding profile adds explicit
[iteration, provider and recovery sites](sigil-parity.md#2-ownership-and-observable-contracts)
and a [summary batch subgraph](sigil-parity.md#3-compaction-is-a-subgraph-not-a-side-effect-of-prepare).
`SendAttempt` exposes provider outcomes before decoding, unlike scripted
`Ask`. The native adapter must not hide a new main request inside `Prepare`.

The following compact signatures define the fixture vocabulary. Names before
`:` are ports; `outcome(fields)` lists values guaranteed only on that exit.
Unlisted fields are absent. `T` is fixed by binding, not inferred from free text.

| Type | Required bindings and optional parameters | Successful or task-level outcomes |
| --- | --- | --- |
| `Identity` | `value:T` | `done(value:T)`; pure |
| `OpenSession` | `task:Text` | `ready(session:Session)` |
| `BeginTurn` | `session:Session`, `limit:Nat` | `ready(current:Turn)` if outer iteration budget remains, else `exhausted` |
| `Prepare` | `turn:Turn`, `policy:Policy` | `ready(view:Context)`; view only, no summary requests |
| `Ask` | `role:Role`, `context:Context`, optional `tools:ToolSet` default empty | `replied(reply:Reply)`; inference is an explicit effect |
| `ClassifyText` | `turn:Turn`, `reply:Reply` | `empty`, `cutoff`, `final`; each carries `result:Classified`. A tool request is unsupported. |
| `Classify` | same as `ClassifyText` | additionally `tools(calls:Calls)` or `recall(request:RecallRequest)`; all outcomes also carry `result:Classified` |
| `Restore` | `turn:Turn`, `request:RecallRequest` | `restored`; attach the observation to this turn |
| `PerformOrdered` | `turn:Turn`, `calls:Calls` | `completed`; process in order, never launch an incomplete or unauthorized call |
| `FinishTurn` | `turn:Turn`, `result:Classified` | `more`, `empty(consecutive_empty:Nat)`, `final(answer:Answer)`; settle a turn once |
| `DeliverNext` | `session:Session` | `delivered` or `done`; no queue in the scripted profile |

`host.worker` and `host.writer` are role bindings, not model names.
`host.turn_limit`, `host.context_policy` and `host.permitted_tools` are a
`Nat`, `Policy` and `ToolSet`. A `needs` list is a request and an upper bound,
not permission. Required capabilities must be granted before entry. An absent
optional capability (for example `workspace.shell?`) removes that option from
the host's advertised tools. Check actual effects again at release. An agent
with no `needs` may request no protected effect. Internal session bookkeeping
is not a capability to read arbitrary user files.

## 4. Validation and guarded transitions

Check all definitions, including unselected ones. Reject unknown types,
missing required ports, unresolved target sites, unhandled ordinary outcomes,
undeclared effects, dead sites and graphs without any control path to success.
A path in the control graph does not prove a model will ever take that path.
A closed component with no exit is invalid even though fuel would eventually
stop it. All valid loops consume tickets. Reject a read unless its producer
has completed with that port on **every** incoming control path. A conservative
analysis may reject unproved path correlations; it must not assume a missing
port will appear later. Guard values must already be present at completion.

Group edges by `(site, outcome)`. One bare edge covers the whole domain and
cannot have siblings. A group containing only `otherwise` is invalid. Otherwise every comparison in a group reads the same
available `Nat` port. At most one `otherwise` is allowed. A fallback applies
only if no guard matches. Reject both overlaps and gaps, including overlaps
whose edges share a destination. An unreachable fallback is redundant, not a
priority mechanism. An unguarded edge must not be used as a fallback.

| Comparison | Normalized half-open interval |
| --- | --- |
| `x < k` | `[0, k)` |
| `x >= k` | `[k, ∞)` |
| `x == k` | `[k, k + 1)` |
| bare edge | `[0, ∞)` |

**Decision procedure:** evaluate every group at zero and each finite interval
endpoint. Between adjacent endpoints, membership cannot change. For any input
`x`, choose the greatest endpoint not above `x` or zero. Every arm matches at
that point exactly when it matches at `x`. Thus the finite check is exact for
these normalized intervals even over unbounded naturals. Report the smallest
counterexample. The [Lean proof](../verification/Coder/Sigil/Guards.lean) does
not cover arbitrary Boolean expressions, floating point or multiple selectors.

For `finish.empty`, counts 1 and 2 retry. At 3 the fallback fails. The program
cannot issue a fourth request merely by appending a scripted answer. `BeginTurn`
may stop earlier if the host limit is smaller. `finish.final` can succeed on
the last allowed turn. Failure due to a third blank takes precedence over the
next turn's exhaustion. A cutoff is not an empty final response.

## 5. Hybrid execution

### Visit and binding identity

`Site = (program revision, agent, node)`. `Visit = (run, frame, site, serial)`.
A fresh serial is issued on **every** activation, including retries. Frame IDs
are not reused across child instances. A resolved port key consists of a
specific producer visit and its output name. Inputs and approved immutable
host bindings are entry values. The data store is single assignment per key;
duplicate identical deliveries are idempotent, conflicting writes are faults.

Resolve bindings in the causal environment of the selected edge. A producer
revisited on a loop shadows its old ports, including ports absent on the new
outcome. Invalidate values from the previous iteration on re-entry, except
for explicit state handles and still-dominating outer bindings. For example,
`open.session` remains valid across turns; `classify.calls` from turn 1 is not
available in turn 2. A branch merge can read a port only if all incoming paths
provide a compatible binding. A `JoinAll` creates new aggregate ports rather
than exposing the last child to finish. Never search globally for a value
with the right name. A pending delivery of a known producer key is different
from an undefined binding: wait for the former, reject the latter.

### Synchronous calls in the offline subset

The root frame has ID zero. A child frame uses the enclosing composite visit's
run-global serial. Allocate a fresh binding store per invocation and transfer
only declared arguments and immutable host bindings. On success publish only
its declared outputs to the composite `done` outcome; on failure propagate the
error without executing the caller's successor. Return does not spend another
ticket. All frames share the activation bound, turn bound and reply cursor.
The effective grant is the intersection of the parent's grant and the child's
declaration. Check unsupported primitives transitively before entry. Acyclic
agent dependencies limit nesting to 64; the bound is not multiplied by calls.

### Step rules

1. Allocate the entry frame, bind validated arguments and issue one `start`
   signal. A normal completed outcome selects exactly one successor. Explicit
   structured concurrency is the only source of multiple child activations.
2. A visit is **ready** iff control for this exact visit exists and every
   required producer key has the expected schema. A missing delivery waits;
   known malformed data fails validation. Readiness alone grants no effects.
3. Atomically claim a ready, unused visit with positive remaining activation
   fuel. Decrement fuel once and register the visit. An already claimed visit
   cannot start again. A suspended step keeps its claim. A new retry needs a
   new visit. Exhaustion refuses new work with `ActivationLimit`; an unready poll is not a charge.
4. Run one primitive transition using only explicit inputs and observations.
   `Completed` publishes typed outputs and a named outcome. `Suspended` waits
   for a bounded event. `Request` emits an intent, not an external effect.
   `Failed` terminates the affected computation. No guard reads the wall clock,
   samples randomness, executes commands or requests model inference.
5. The host validates identity, current rights, target, input revision and
   resource reservation before a protected effect. Journal the intent and
   reconcile the matching receipt. Bind it to the run, visit and request ID.
   Ignore a duplicate, reject a foreign or conflicting receipt and block on
   unknown settlement. Never reissue an uncertain remote effect on recovery.
6. A successful exit binds all declared outputs exactly once. `fail Name`
   returns a typed task failure. Validation, policy and accounting faults are
   not ordinary outcomes; `otherwise` cannot grant access. Terminal frames
   cannot restart on late input. Reconcile already-incurred obligations even
   after cancellation. An `Answer` is not an independent correctness verdict.

An activation limit and a model turn limit are different. Count every local
visit even for pure loops. A deployment also bounds pending events, child depth,
team width, outstanding requests, any retries internal to adapters and elapsed
time. Reject absent required bounds in bounded mode. A finite activation budget
does not guarantee a response or a finite number of duplicate polls. Timeouts,
scheduler choices, cancellation and delivery order are explicit trace inputs.

### Observable behavior

Record a private ordered trace with run and program revision, frame, visit,
parent visits, outcome, edge, request and receipt IDs, effect kind, accepted
or denied result, resource changes and terminal status. Include failures and
billed retries. Normalize only unstable identifiers and internal bookkeeping
when comparing implementations. Preserve equality and ordering relationships.
A Scope event is a separate allowlisted projection; a lost display update must
not discard a required receipt. Never send private model or tool text through
the viewer. Replay consumes recorded observations and does not execute effects.

## 6. Team extension

`Parallel { agent = Analyst, doc = each(read.docs), width = 2 }` creates one
bounded group and emits `started(group:Group<Analyst>)`. `each` is legal only
at a child input binding of `Parallel`; v0 permits one list and one distinct
input per element. Require positive width and finite input bounds. A zero-item
group is not a successful result for `Brief`: `ReadPacket` emits `empty` first.
Children have distinct frames and at most the intersection of parent, task,
role and current host permissions. They share the run budget. Delegation does
not multiply money, slots or authority.

`JoinAll { group = analyze.group, order = input_order }` waits for one current
completion per input. Duplicate completions do not fill missing slots. It emits
`completed` with an ordered list per child output (`notes:List<Findings>`) or
`failed` after sibling cancellation and settlement. A single writer consumes
the aggregate. Neither arrival order nor a majority vote certifies correctness.

Research adapters are opt-in: `ReadPacket(packet:Packet, limit:Nat)` emits
`empty` or `ready(docs:List<Document>)`. A schema-bound `Ask` takes a typed
context and a `schema:Schema<T>` and emits `replied(reply:T)` only after
validation. `ValidateReferences(report:Report, docs:List<Document>)` emits
`passed` or `invalid`. It checks references, not the truth of every claim.
These extensions have no production authority or Lean team proof today.

## 7. Diagnostics and reproducibility

Return a stable code, primary half-open UTF-8 byte span, one-based line and
Unicode-scalar column, related spans and a concise explanation. For collisions
include both declarations. For guard faults include the selector and a witness
value. Accumulate independent diagnostics in source order, breaking ties by
code. Avoid cascading name errors after a parse failure. Never print private
payloads. Suggested first codes and required distinguishing witnesses:

| Code | Condition | Example |
| --- | --- | --- |
| `SG001` | Invalid token, version or syntax | Unknown `sigil` version |
| `SG101` | Unresolved or duplicate name or port | `input.absent` |
| `SG102` | Incompatible schema or missing required binding | A `Text` in a `Nat` port |
| `SG103` | Producer unavailable on a path | `cache.value` after bypassing `cache` |
| `SG201` | Overlapping guards | `< 3` and `>= 2` both match 2 |
| `SG202` | Uncovered input or outcome | `< 2` and `>= 3` both miss 2 |
| `SG203` | No reachable success or closed control component | Self-loop with no exit |
| `SG204` | Recursive agent definition | A child instantiates its own type |
| `SG301` | Undeclared or unavailable effect | Model capability denied before entry |
| `SG302` | Unsupported profile or node | `Parallel` on a Core-only host |

Pin exact source digests for diagnostics and canonical graph identity for
execution. Parse and check are offline. Validate caches as untrusted input;
unknown mandatory features or changed interface versions require a fresh
validation. A running program never adopts edits behind the operator's back.

## 8. Design references and differences

- [Statecharts](https://doi.org/10.1016/0167-6423%2887%2990035-9) and [SCXML](https://www.w3.org/TR/scxml/): hierarchy and named events. Unlike SCXML's document-order selection in competing transitions, Sigil rejects overlapping ordinary guards.
- [Ptolemy II](https://ptolemy.berkeley.edu/ptolemyII/) and [colored Petri nets](https://cpntools.org/): distinguish an actor's interface from the rules that enable work. Sigil fixes one control-plus-data discipline rather than choosing a different scheduler per subgraph.
- [Erlang/OTP](https://www.erlang.org/doc/system/design_principles.html): supervise workers. Do not restart an effectful worker blindly when a receipt is missing.
- [Node-RED subflows](https://nodered.org/docs/user-guide/concepts) and [BehaviorTree.CPP](https://www.behaviortree.dev/docs/intro/): reuse a vocabulary of nodes and composites. An edge, not a periodic tree tick, activates a Sigil site.
- [LangGraph](https://docs.langchain.com/oss/python/langgraph/graph-api): explicit graph state and parallel work. A shared mutable message list is not a substitute for producer-scoped values.
- [TLA+](https://lamport.azurewebsites.net/tla/tla.html): specify the state and allowed steps before picking an implementation. Use Lean for this project's proofs.

## 9. Proof boundary

| Property | Evidence | Not established |
| --- | --- | --- |
| Unique ordinary successor; no fallback on conflict | [Sigil.lean](../verification/Coder/Sigil.lean) | Parsing and name resolution |
| Exact finite coverage test for normalized one-selector ranges | [Guards.lean](../verification/Coder/Sigil/Guards.lean), `covered_iff` | Arbitrary predicates or a Rust checker |
| Control plus exact typed inputs; a different producer cannot fill a missing key | [Activation.lean](../verification/Coder/Sigil/Activation.lean), `enter_iff`, `stale_write` | Payload validation, authentic origin or correct construction of binding keys |
| Unique claims and activation conservation for any finite poll history | `bounded_history` in the same model | Concurrency linearization, crash recovery or termination while waiting |
| Full HTTP batch and retry projections, cache-aware fixture prices | [Recovery.lean](../verification/Coder/Sigil/Recovery.lean) | Arbitrary tariffs, crash consistency, real summary quality |
| Compaction eligibility, overflow routing and latch, batch blocking and conditional preservation | [Compaction.lean](../verification/Coder/Sigil/Compaction.lean) | Real summary quality, filesystem atomicity or full graph execution |
| Retry projection agrees with Coder's reply model, including terminal third blank | [Consistency.lean](../verification/Coder/Sigil/Consistency.lean) and [SigilCoder.lean](../verification/Coder/SigilCoder.lean) | Whole-file semantics, live provider behavior, queued work or multi-agent execution |

The proof assumes a fixed snapshot for an atomic claim. A stale write is
irrelevant only when the requested **correct** key was resolved. A wrong schema
makes the visit unready in the model; emitting the diagnostic is a host duty.
[Replay](../verification/Coder/Sigil/Replay.lean) compares the Rust CLI's
Retry transition table and the fifteen original fixture observations.
[Frames](../verification/Coder/Sigil/Frames.lean) adds six nested traces and
nine automatic summary traces using synthetic host observations. It does not
prove the parser, all graph executions or live effects correct.
