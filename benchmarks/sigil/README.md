# Sigil interpreter and local review fixtures

[Language specification](../../doc-for-agent/sigil-language-specification.md) · [Implementation checklist](../../doc-for-agent/implementation-plan.md) · [Pre-interpreter baseline](baseline.toml)

**Runnable now:** [Coder with scripted and loopback Full text turns](#full-comparison), Echo, BoundedLoop, Retry, [NestedRetry](nested-retry.sgl)
an [automatic compaction probe](#automatic-compaction-probe) and [HTTP compaction](#loopback-compaction). The [independent CLI driver](../sigil_replay.rs)
uses [cases.json](cases.json) to run each execution twice with an empty `PATH`, no
credentials and a disposable missing home directory. It checks byte-for-byte
repeatability, process exit, typed output, visit serials and observed calls. `execute` describes nine synthetic cases, including a rejected
grant. `reject` describes six invalid programs and their expected primary
diagnostics. The test host supplies a fixed role, scripted response stream,
empty tool set and activation limit 100 unless overridden. The model grant
applies only to the scripted host. Do not send these inputs to a provider.

1. [Echo](echo.sgl) is the smallest graph. Its input is a present, empty
   string, not an absent binding. It returns that exact string with zero calls.
2. [BoundedLoop](bounded-loop.sgl) distinguishes a local activation limit from
   a turn limit. An outer value remains bound while the inner node repeats.
   For `x=2`, charge `copy`, `use`, `use`, then refuse another visit. For
   `x=3`, two activations suffice. The exit does not require a third node.
3. [Retry](retry.sgl) is the first provider-shaped graph. Each scripted reply
   represents one paid-call boundary, not an actual charge. `answer` contains
   a visible synthetic answer, `empty` a completed blank, `cutoff` an incomplete
   text response. Surplus replies expose work after termination. Denial before
   entry must consume neither a call nor a reply.
4. [Coder](coder.sgl), entry `Coder`, is the parity target. It contains the
   `CompactContext` child. The [audit](../../doc-for-agent/sigil-parity.md)
   covers recovery, billing, tools and caller obligations. The gate compares
   the two `finish.empty` edges against Retry and checks six overflow edges.
   The Rust checker also validates all 42 nodes and both entries. The offline
   runtime requires an explicit Full script for `Coder`. `CompactContext`
   requires host handles, supplied by a parent graph or the [explicit manual entry](#trusted-caller-fixtures). The frozen manifest digest is
   for the **older** sketch at its recorded revision, not this working graph.
5. [Brief](brief.sgl) reserves the team extension. A Core-only loader rejects
   it as unsupported. In the team profile, reverse completion order without
   changing the child-to-input correspondence or the join result.

## Full comparison

**Preserve two separate paths.** With no graph selector, the existing CLI
continues to use the native Rust loop. Full is the default in a clean session;
`--context-policy full` explicitly selects it over a configured alternative.
It does not load Sigil. A supplied `--program` uses only the interpreter and
never falls back to the native loop, even if the file is invalid.

```sh
export MISE_AUTO_INSTALL=0 MISE_EXEC_AUTO_INSTALL=0
mise exec -- make benchmark-sigil-full PROGRAM=benchmarks/sigil/coder.sgl
```

[The historical builder](build-master.sh) reads the local Git object for
`24456e37bd46c7a54856c8239e55cd7fb267697e` (original `master`, before the
context-policy selector). It builds the original sources and locked dependencies
with the current repository's pinned toolchain in a separate target. It never
checks out a branch, fetches or updates Git. Missing history or uncached
dependencies fail the historical command. [baseline.toml](baseline.toml)
remains the later `0157bac` **pre-interpreter** snapshot, not master.

[The benchmark](../sigil_full.rs) snapshots the supplied file, prints its SHA-256,
and runs the actual CLI as separate processes. The legacy runs use isolated
homes, no credentials or shell grant and a loopback Responses fixture. Compare
master's default, today's default and today's explicit Full for request JSON
(normalizing the per-session cache ID after checking consistency), transcript,
terminal status, answer and selected usage fields. The direct-answer case also
checks a fresh process resuming the same task with its intact prior exchange.

The fourth path runs `--program FILE --entry Coder` against the same HTTP
fixture and compares those same fields, including resume and the stable cache
key. The fifth path uses `--script` and compares **only** the common terminal
outcome, fixed answer and main call count. Both interpreter paths must also
match graph probes, post-probe cost-check visits and finalization.
`make benchmark` and the Lean implementation gate use current default, explicit
Full and Sigil, without assuming historical Git objects in CI.

| Bounded text script | Turn limit | Exit | Calls |
| --- | ---: | --- | ---: |
| Answer | 1 | success | 1 |
| Three blanks, surplus answer | 4 | EmptyReply | 3 |
| Two blanks, answer | 3 | success | 3 |
| Two blanks, surplus answer | 2 | TurnLimit | 2 |
| Three blanks on the exact limit | 3 | EmptyReply | 3 |
| Two blanks, cutoff, two blanks, answer | 6 | success | 6 |

### Task ownership and resume

[The lease probe](lease.rs) holds the first HTTP request of the direct-answer
case. A second CLI tries the same task and prompt before the server responds.
Historical master, native default, explicit Full and graph loopback must all
report a busy task and exit 2 within five seconds. The contender has no
usage and no graph result. Compare task paths and file contents before and
after contention, and check the server for extra requests. Let the owner
complete, then run the normal follow-up in a fresh process. Its input must
contain the first user message, one answer and the follow-up. Compare the
original cache identity and cumulative accounting as in the uncontended case.
The timed CLI samples do **not** launch contenders.

This is a check within the existing direct-answer scenario, not an extra
success in the parity count. It does not detect a transient write undone
before the snapshot, or test hostile filesystems. The loopback task is not
an editor session. With top-level `--program`, the driver separately checks rejection
of `acp`, `run-session`, `--plain`, `--resume` and `--continue` in empty
homes. None may create files or dispatch native Full behind the caller's back.
The separate [persistent session profile](../../doc-for-human/sigil.md#persistent-sessions)
uses `--session-program FILE` or `acp --program FILE`. Its PTY, print and
editor acceptance tests are part of `make check`, not extra historical cases.
[Workspace print](../../doc-for-human/sigil.md#workspace-print-tasks),
[terminal agents](../../doc-for-human/sigil.md#terminal-agents) and
[editor agents](../../doc-for-human/sigil.md#editor-agents) are separate
reviewed launches requiring explicit `--allow-bash`. The [editor comparisons](../../verification/README.md#sigil-editor-agents)
use disposable projects and local synthetic providers in `make check`.
The [PTY tests](../../verification/README.md#sigil-terminal-agents) likewise
compare current native Full without adding to the historical case count.
[Standalone task checks](../../verification/README.md#sigil-standalone-tasks)
select `run-session DIR --program FILE`, not the offline command. They use
real task leases and synthetic local traffic, not extra historical cases.
The [07.32 protocol tests](../../verification/README.md#sigil-protocol-and-recovery)
also compare Chat and Messages on the current tool-free task host. They do
not change the loopback transport or expand the historical denominator.
Loopback grants never enable the workspace dispatcher.

### Measuring overhead

```sh
MISE_AUTO_INSTALL=0 MISE_EXEC_AUTO_INSTALL=0 CARGO_NET_OFFLINE=true \
  mise exec -- make benchmark-sigil-overhead PROGRAM=benchmarks/sigil/coder.sgl
```

This writes a unique JSON file under `CARGO_TARGET_DIR` and prints the path
on success. The example also accepts `--overhead-report FILE`. Do not use an
old file after a failed run. It runs the **current** offline comparisons first;
use `benchmark-sigil-full` separately for the historical control. No live
provider, real user files, developer credentials or arbitrary tools are needed.

1. [Scripted](overhead.rs): in a fresh process with no server threads, warm
   up once and collect seven batches. Each batch loads the same in-memory
   source 100 times and separately executes the **preloaded** program 600
   times (100 cycles of the six scripts above). Each phase sums windows of
   up to 16 cycles. CPU is user plus system microseconds, elapsed time is
   monotonic nanoseconds. Divide batch totals by `loads_per_batch` or
   `executions_per_batch` before comparing. The load timer covers parsing and
   validation, not reading the file. Execution includes visit capture, not
   script decoding, input preparation or JSON output. Compare every program
   and result byte-for-byte to the warmup outside the timer. `self_peak_rss_bytes`
   is the entire helper process high-water mark, including the benchmark and
   retained batches, **not** incremental graph heap or bytes per execution.
2. [Loopback](sampling.rs): run six fresh pairs per script. Alternate which
   path runs first. Use the same debug binary for explicit native Full and
   graph loopback. Compare every timed run to the earlier native observation,
   including the wire request sequence, transcript and usage. Measure wall
   time from immediately before spawn through exit, waiting directly after
   the last expected response. Measure child CPU by differencing cumulative
   usage for reaped children. Exclude harness setup, post-exit checking and
   resume. `fixture_service_ns` covers reading and validating the requests
   and returning scripted responses; it is part of wall time, **not**
   provider latency. The whole-process difference includes different startup,
   persistence and serialization paths; do not call it interpreter-only cost.
3. [Conformance](../../verification/Coder/Sigil/Overhead.lean): compare
   deterministic status, calls, visits, progress polls and summary sends only.
   Neither clocks nor memory readings are acceptance thresholds.

#### Local reference measurement

macOS arm64, Rust 1.100.1, development profile, graph SHA-256
`784672e17ee79902d5e4301810698b7fdc01a54714b2275c6db0aa1f7ef11e2c`.
Median of seven batch means: **946.33 µs elapsed / 945.57 µs CPU per load**,
**96.37 µs elapsed / 96.31 µs CPU per execution**. The six scripts average
three requests per execution. Helper peak RSS: 8,798,208 bytes.

All values below are milliseconds. Columns give medians across six pairs per
script. Deltas are the median of graph minus Full **within each pair**, not the
difference between the two column medians. The last column shows fixture
service time, native then graph. This small sample is not a speedup claim.

| Script | Full wall | Graph wall | Δ wall | Δ CPU | Fixture |
| --- | ---: | ---: | ---: | ---: | ---: |
| Answer | 61.77 | 64.77 | +1.82 | +1.47 | 0.10 / 0.10 |
| Three blanks, surplus answer | 103.94 | 107.65 | +3.14 | +1.57 | 0.27 / 0.27 |
| Two blanks, answer | 108.32 | 109.66 | +0.07 | +0.26 | 0.27 / 0.28 |
| Turn limit | 83.78 | 82.75 | −1.18 | +0.96 | 0.18 / 0.18 |
| Three blanks at the limit | 104.70 | 107.86 | +3.78 | +1.95 | 0.27 / 0.27 |
| Cutoff then answer | 182.57 | 184.39 | +2.77 | +3.81 | 0.72 / 0.76 |

Each synthetic receipt has 40 input tokens including eight measured reads,
no reported writes and two output tokens. Successful scripts take 1, 3 and 6
calls, respectively. Prices are unknown (`cost_known:false`, `cost_usd:null`),
not a zero tariff. These results do not estimate real provider spend.

### Loopback text host

Use the benchmark above to start disposable fake servers automatically. For a
manual test, start your own trusted, non-streaming Responses fixture on
`127.0.0.1` and set `PORT` to its listening port. Use synthetic data only.
After `make build`, from the repository root:

```sh
bin=target/mbx/dev/debug/coder
root=$(mktemp -d)
for message in test follow-up; do
  "$bin" --program benchmarks/sigil/coder.sgl --entry Coder -p "$message" \
    --loopback-task "$root/task" --loopback-port "$PORT" --loopback-turns 3
done
```

The task path must be new on first use. Later invocations resume that marked
fixture directory, including the transcript, meter and provider session ID.
Use a private trusted directory, not a normal Coder session or a sandbox for
untrusted files. Each invocation may send session history and summary prompts to the explicitly
selected local port. Stdout is one JSON result with native-style `status`,
`summary`, `usage` and a `graph` report. `--loopback-turns` is 1–64 (default
1); a turn-limit stop is not a process error. Neither a script nor a graph
can select a URL or grant tools. The host uses an isolated store, no auth,
no proxy, no redirects, no hooks and no HTTP retries. Only the [fixed steering fixture](#trusted-caller-fixtures) opts into WebSockets. Non-Responses providers and general shell execution are unsupported.

The driver checks receipt counts in the journal, a measured cache read of 8
out of 40 input tokens, a measured zero on resume and 2 output tokens per
completed reply. No write charges or prices are inferred: the fixture supplies
no tariff. A refusal, malformed message, unsolicited function call or deliberate
graph exit after a completed send retains one receipt without adding an answer.
An interrupted envelope is one HTTP request but no delivered reply or reported
usage; this is not proof of zero cost. These checks do not cover process death
during settlement or paid services.

### Loopback tools

Only `--loopback-tools` together with the agent's `workspace.shell?`
declaration enables fixture dispatch. The host advertises the native Bash
schema for wire comparison but selects **only** these exact built-ins:
`printf alpha`, `printf beta`, `exit 7`, `printf alpha; exec /bin/sleep 1`.
It supplies constant shell source, a cleared environment with session paths,
no hooks and the fixture directory. Other commands return a denial; without
opt-in the tool reply is unusable. This is not an arbitrary-shell sandbox.

[The driver](tools.rs) compares eleven cases: ordered calls, two incomplete
cutoffs, malformed arguments with an unknown tool and a nonzero exit,
duplicate and reused IDs, turn exhaustion, SIGINT, two process kills and a [failed prefix write](#persistence-and-restart). It observes
output files before killing the CLI, checks both pending slots and resumes
in a fresh process. A placeholder can coexist with real output; recovery
merges the saved prefix without relaunching or duplicating its receipt.
SIGINT instead exits 130: the first slot says `bash: Interrupted` without
an exit code, its output file already contains `alpha`, and the second slot
remains a placeholder. Only the graph runs the additional command-denial case. No price is inferred.

### Progress reminders

The loopback policy accepts `{"progress_updates":true}` only with
`--loopback-tools`. The default is off. Invalid types and activation without
the fixed tool fixture fail locally. The graph's `BeforeRequest` site samples
the native scheduler after admission, before constructing the request view.
Notes are persisted with `Session::progress_reminder`; they do not launch a
request. Neither graph input nor a provider reply can set a clock.

[Four local comparisons](progress.rs) use fixed tools, isolated homes and
native controls including the historical binary. The comparison checks the
ordered requests, note text and position, usage, journal, transcript, output
files, exits and (for Sigil) graph visits. They finish before the 60-second
threshold; numbers below are one-based.

| Schedule | Expected observation |
| --- | --- |
| Eleven tool replies then answer | Reminders on requests 6 and 12, numbered 1 then 1. Visible text on reply 6 resets the budget; ANSI whitespace and zero-width characters do not. |
| Disabled, five silent tools then answer | Six requests with no reminder. |
| Silent tools, reasoning rejection on request 6 | Seven sends but six outer turns and six receipts. Request 7 reuses the existing reminder after the reasoning repair. |
| Five silent replies, five-turn limit | A note would be due on another turn. No poll, note or request beyond the limit. |

The separate root test `agent::loopback::progress_clock` drives the host
scheduler at synthetic monotonic instants. It tests the 59/60-second boundary,
no note before a silent response, and the budget reset for queued delivery.
It neither sleeps for a minute nor combines WebSockets with shell authority.

### Joint steering and tool reminders

[Four additional schedules](joint.rs) run the same graph with both
`--loopback-steering` and `--loopback-tools`. This combination enables
progress updates. It still requires the optional `workspace.shell?` effect,
a marked task and a loopback port. It rejects `--loopback-policy` and
`--allow-bash`. The graph gets the fixed fixture dispatcher, **not** a shell
grant. The independent native controls use `--plain --allow-bash` in private
homes, a private PTY and a local server returning only `printf alpha`.

The first socket receives A/B/A. Mixed acknowledgements accept A twice and
reject B. **Only a continuation consumes an accepted position.** A tool reply
closes the exchange, so any unconsumed notes are delivered in order after
its result and before the second request. Delivery restarts the silent-response
interval. The final request answers without a tool. Request numbers start at 1.

| First socket | Silent tool replies | Ordinary notes | Creates / postings | New reminders |
| --- | ---: | --- | --- | --- |
| Mixed acknowledgements only | 5 | A/B/A | 6 / 6 | None |
| Mixed acknowledgements only | 6 | A/B/A | 7 / 7 | 7 |
| Mixed, then continued reply | 6 | B | 7 / 8 | 7 |
| No acknowledgements | 11 | A/B/A | 12 / 12 | 7 and 12 |

[The capture](joint_capture.rs) replays the ordered journal against every
wire prefix and the final transcript, including tool results and developer
notes. Compare full requests after checking and normalizing the interactive
environment and instruction line, transcript path, session cache key and
measured tool durations. Check physical logs, billing identities and graph
visits separately. Each synthetic posting reports 40 input tokens, eight
measured cache reads, zero cache writes and two output tokens. The local
model has unknown price. No cost or savings are inferred.

### Repair and projection

[Ten additional Full comparisons](tools.rs) begin with one fixed tool call.
Reject prior reasoning on the last available turn: a repair rebuilds the
view and resends without another outer iteration or progress visit. Reject
again or supply no removable material and the task fails. Inject an edited
transcript while request one is in flight: HTTP 400 image and input errors
restore the accepted revision with the tool result once; HTTP 422 image
rejection removes the image instead. Restoring consumes another iteration.
Completed malformed messages and explicit refusals both retain their usage,
but only refusal produces `stopped_refusal`. These are unpriced fixtures.

Use `--loopback-policy FILE` with e.g. `{"context_policy":"hybrid"}` for
a projected session. [18 separate comparisons](projection.rs) run only
against **current native Coder**. Historical master has no policy selector.
Five three-process replays inspect raw input and note presence; four short
resume cases exercise host-managed policies. The hybrid fixture projects
12,000 characters of assistant evidence below a 1,800-token threshold and
keeps the journal. A first recall marker restores the original for one
request. The second marker leaves no visible answer: stop on a two-turn
limit, or issue a third, projected request with a three-turn limit.
Each of `cache-first`, `economic` and `adaptive` has two pinned failures:
local oversize sends nothing; remote overflow sends once, without a reported
receipt. Neither authorizes a summary or archive. No savings are inferred.

### Trusted caller fixtures

The Full suite includes two special caller comparisons for each of D13 and
D15. Both use `--plain` native controls in fresh private homes with the
interactive reasoning-summary default explicitly disabled to match the task
host. No ordinary CLI path auto-loads a graph.

- **[Steering](steering.rs)**: add `--loopback-steering` to a text invocation.
  It opts into a local Responses WebSocket and queues three fixed notes A/B/A,
  not terminal or provider-supplied commands. Policy files are excluded.
  With the explicit tools flag see [joint schedules](#joint-steering-and-tool-reminders). The plain native controls receive these inputs on a disposable PTY.
  The fixture delivers one or two earlier replies followed by a **completed
  refusal**. Compare ordered inputs, roles, journaled receipts and transcript
  after a new process resumes. The graph uses ordinary HTTP on resume, native
  uses another socket. This compares durable message order and selected
  accounting, not identical transport frames on resume.

  Five additional comparisons exercise mixed acknowledgements (accept A,
  reject B, accept A) without changing `coder.sgl`:

  | First exchange | Outer turn limit | What the next request must contain |
  | --- | ---: | --- |
  | Continuation completes | 2 | First reply, steered A/A, middle reply, then ordinary B via `queue.delivered` |
  | Continuation ends in cutoff | 2 | First reply, steered A/A, partial reply, cutoff note and B via the next `drain` |
  | Continuation completes | 1 | No second request in this task; keep the middle reply |
  | Socket closes after a dependent fragment | 2 | HTTP retry of the original view, then the replacement answer and ordinary A/B/A |
  | Same disconnect, retry ends in cutoff | 2 | Original view, then partial reply, cutoff note and ordinary A/B/A |

  The last two use streaming HTTP on the same port. No provisional assistant
  reply, dependent fragment or steered receipt may survive. The resulting two
  usage records do not price the abandoned exchange. The driver compares
  normalized request bodies (including cache key continuity), transcripts and
  ordered journal events, rejects duplicate receipt IDs and counts graph visits.
  The driver checks the capped task through its first durable result. It then
  requires plain mode to reoffer B on a separate socket for the **next** task.
  Sigil has no editor: its steering-only `pending_notes` result must contain
  exactly B, not a new submission or a persisted extra message. See the [queue and disconnect models](../../verification/README.md#sigil-queue-and-disconnect).
- **[Manual compaction](manual.rs)**: only the caller can open a manual batch,
  on an existing marked task. No `-p`, tool, turn or steering flag. With the
  same `bin`, `root`, `PORT` and optional policy file as above:

  ```sh
  "$bin" --program benchmarks/sigil/coder.sgl --entry CompactContext \
    --loopback-task "$root/task" --loopback-port "$PORT" --loopback-compact
  ```

  The result is `compacted`, `unchanged` or `error` with usage and a graph
  report. No main request or prompt append. A lost automatic summary followed
  by a refusal leaves the original prompt hash and billing ID unresolved.
  Compare against explicit native `/compact`: retry the identical prompt once
  and archive before replacing, or deny admission under a spending cap with
  unknown cost. The unresolved submission survives even the successful retry.
  These fixtures do not estimate a price or confer general retry authority.

### Usage checkpoints

The [compaction driver](compact.rs) captures a current native request
checkpoint for a three-item prefix, then seeds four independent tasks with
that synthetic history and checkpoint, **not** the previous spending ledger.
The 40-token measurement plus short tail fits the 1,000-token threshold.
The 8,200-character assistant item alone exceeds it without the measurement.
Changing the prefix at equal length, invalidating the request signature or
setting the stored measurement to zero each requires one summary and one
archive. The matching case requires neither. All four compare normalized
wire messages, selected accounting, archived originals and terminal state
with the native controls. A missing context estimate is distinct from a
measured zero **cache read**; the latter is retained in the usage ledger.

### Loopback compaction

`make benchmark-sigil-full PROGRAM=benchmarks/sigil/coder.sgl` also runs
[20 HTTP compaction comparisons](compact.rs). The graph invokes the actual
`CompactContext` definition at `auto` and `forced`. The Rust host owns the
session, summary prompts, tariff, caps and archive; the graph cannot provide
any of those as credentials or handles. The native control uses its own loop.

For manual testing, pass `--loopback-policy FILE` on **each** fixture launch.
Apart from [tool progress](#progress-reminders), it accepts only `context_policy`, `compaction`, `context_window`, `max_output_tokens`,
`pricing_per_token` and `max_cost_usd` using native task settings. Example:

```json
{"context_window":20000,"compaction":{"enabled":true,"threshold_tokens":1000,"keep_recent_tokens":1}}
```

Use a trusted fixture server capable of answering both summary and main
requests. A summary request is tool-free with its own output cap. The host
archives the prior transcript in `log/outputs` only after validating a smaller
candidate and checking the on-disk transcript. A forced replacement consumes
a new outer turn. The next turn skips the automatic probe until a decoded
response clears that latch. A second overflow before decode stops the task.

| Fixture family | Cases | What is compared |
| --- | ---: | --- |
| Automatic and rejected replacements | 4 | Success, empty summary, larger candidate, concurrent transcript edit |
| Transport and recovery | 5 | Ambiguous timeout, rejection, reported failure, blocked later prompt, restart with durable intent |
| Limits and ordered batches | 5 | Cap after summary, cap before second part, two and three parts, insufficient output headroom |
| Overflow | 6 | No cut, replacement and retry, repeated overflow, exact turn limit, invalid summary, decoded cutoff re-arms probes |

The fixture compares normalized request bodies, cache identity, selected
journal charges and totals, terminal state, transcripts and archive contents.
The pending-prompt hash comes from the second native HTTP request. Restart
uses a seeded interrupted submission, not a process kill during a disk write.
The 4,800-token rising tariff triggers chunking; role labels count toward the
11,008-byte part boundary. The 21,000-byte and 22,000-byte assistant payloads
therefore give two and three parts respectively.

All **reported** requests in this suite have 40 total input, 3 short and 2
extended writes, and 2 output tokens. Summaries have 8 cache reads (27 ordinary
input), main replies have measured zero (35 ordinary). At the synthetic low
tier of 2/1/3/5/4 microdollars per ordinary/read/short/extended/output token,
a summary costs 89 microdollars and a main reply 97. A successful one-part
rewrite plus answer therefore measures 186 microdollars; a two-part run 275.
Missing or ambiguous charges remain unknown. These are fixture costs, not
invoices, savings estimates or evidence of summary quality. No remote service,
manual `/compact`, projected context or shell tool is tested on this path.

### Archive-write failure

The Full comparison also blocks an archive write after a summary was requested
but before its successful reply. In each disposable task the fixture moves the
`log/outputs` directory aside and creates a regular file at the same path. This
forces a real filesystem error without changing permissions or production code.
The summary receipt must precede `compaction_failed`. No `compaction` event or
archive may appear. The original prefix must survive. The seeded history has no
prior token totals: the aggregate stays incomplete even with full new receipts.

| Trigger | Physical requests | Current native and Sigil | Historical master |
| --- | --- | --- | --- |
| Automatic | Summary, then main on original messages | `replied`, exit 0 | Same |
| Forced | Main overflow, then summary; no retry | `error`, exit 1 | `context_full`, exit 0 |

The historical status is a **negative control**, not a successful parity row.
The historical code misses the `tempfile::PersistError` wrapper when checking
for I/O errors. Current native and Sigil both enforce [C10](../../doc-for-agent/sigil-parity.md).
The graph records `commit.failed` and propagates `CompactionError` for forced
recovery. Its public summary stays generic; native exposes the underlying error.
The driver compares the actual journal error category, request bodies,
transcripts, archive counts, usage and charges separately from terminal wording.
See [Storage.lean](../../verification/Coder/Sigil/Storage.lean). This covers a
failure **before** replacement, not arbitrary partial writes or power loss.

### Persistence and restart

The Full comparison runs five more failure schedules in disposable tasks.
Use the same `make benchmark-sigil-full PROGRAM=benchmarks/sigil/coder.sgl`
command. `--billing-observations` and `--replacement-observations` on the
`sigil_full` example write the two numeric projections. The failed prefix
write is in `--tool-observations`. No fault switch is exposed to the program.

| Trigger | What actually happens | Required evidence |
| --- | --- | --- |
| [Held summary](billing.rs) | Kill the CLI while the server holds its first summary request. | One original hash/ID pair remains uncertain. Missing usage is not a measured zero or a free request. |
| [Blocked journal](billing.rs) | Replace the journal path by a directory before returning the summary, then restore the original journal after the process fails. | The committed metadata receipt is posted exactly once with its original ID and timestamp. |
| [Already posted](billing.rs) | Same obstruction, then seed the journal with that exact outbox event and its journal envelope. | Reopen clears the outbox without posting a second copy. This is a constructed crash boundary, not a second kill. |
| [Interrupted replacement](checkpoint.rs) | Force overflow, then obstruct `transcript.last_good.json` before replying to the summary. | Archive and updated transcript exist, checkpoint retains the original rollback. Reopen consumes the checkpoint once, retains the compacted prefix and does not archive again. |
| [Failed prefix write](tools.rs) | After the second tool produces `alpha`, move the durable prefix aside, put a directory at `pending.json` and let the write fail. Restore the prefix before reopening. | Two physical outputs, one recorded exit, a placeholder for the second slot, and no usage event before recovery. Reopen posts the original reservation ID once, without relaunching either tool. |

Each summary case runs **two fresh resumes**, with automatic compaction above
the fixture size. Each resume appends one prompt and one answer. Verify the
original cache identity, HTTP history, journal, billing IDs, measured reads,
writes, output and meter; do not infer a retry policy from a high threshold.
Only the held summary has unknown usage. The old seeded transcript lacks
historical totals, even when all new receipts are complete.

Both forced filesystem failures (archive and last-good replacement) return
`error` in current Full and Sigil. Frozen master returns `context_full` in
both. Compare actual effects and recovery separately from that status.

Two additional [session tests](../../src/session/billing.rs) are not CLI
comparisons. An intent write blocked before transport must leave no new
submission to resurrect on a later successful save, including when an older
unresolved ID exists. Reopening a session closed after `finish_turn` but
before `result` must retain the answer and charge without inventing a
terminal event. These tests do not simulate a power loss or prove arbitrary
filesystem atomicity.

### Scripted text host

To run the graph without a server after `make build`:

```sh
printf '%s\n' '{"profile":"full","grants":["model"],"turn_limit":3,"replies":["empty","empty","answer"]}' |
  target/mbx/dev/debug/coder --program benchmarks/sigil/coder.sgl --entry Coder -p test --script -
```

The Full script models one fresh task with no edits, steering, tools, queue,
spending ceiling or projection. Without `summary`, each automatic check fits.
An explicit batch supplies one probe only. The graph can simulate two summary
sends, a commit, recheck and a subsequent main call. It does not persist a
session, estimate prices or emit a provider request; the task text is not sent
anywhere. The input file must preserve the observed `Coder`/`CompactContext` sites
for this regression test. This is not evidence of live, wire, speed or cost parity.

## Run with synthetic input

From the repository root, in Bash with the pinned tools already available:

```sh
export MISE_AUTO_INSTALL=0 MISE_EXEC_AUTO_INSTALL=0
export CARGO_TARGET_DIR="$PWD/target/mbx/dev"
mise exec -- make build
bin="$CARGO_TARGET_DIR/debug/coder"
"$bin" program check benchmarks/sigil/coder.sgl
"$bin" program graph benchmarks/sigil/retry.sgl --format json
"$bin" --program benchmarks/sigil/echo.sgl -p ''
printf '%s\n' '{"x":3}' | "$bin" --program benchmarks/sigil/bounded-loop.sgl --input -
printf '%s\n' '{"grants":["model"],"turn_limit":3,"replies":["empty","empty","answer"]}' | "$bin" --program benchmarks/sigil/retry.sgl -p test --script -
mise exec -- ./scripts/mbx-cargo run --locked --example sigil_replay -- "$bin"
```

`--input FILE` binds a flat JSON object of `Text`, `Nat` (u64) or `Bool`
values. Alternatively `-p` binds one `Text` field. `--script FILE` accepts
only `profile` (`core` by default, or `full` for scripted coding turns),
`grants` (empty or `["model"]`), `replies` (synthetic labels only),
`turn_limit` (default 0), `activation_limit` (default 100; maximum 8,388,608)
and an optional `summary` probe described below.
Use `-` for at most one JSON document. Without a script there are no grants or
replies. `calls` counts consumed replies, not real requests, tokens or prices.
`ScriptExhausted` never retries against a live provider. `answer` produces the
literal synthetic text `answer`.

A completed run prints one JSON object with `exit`, `calls`, `visits` and,
only on success, `output`. The process returns 0 for success and 1 for a
failed run. An invalid graph returns 2 with the first diagnostic on stderr;
unreadable files or malformed input documents fail before a report exists.
Graph export contains authored literals and outputs may contain input text:
keep both private. This is not the proposed redacted Scope stream.

`make benchmark` runs the driver. The full implementation gate also compares
its numeric observations with [Lean](../../verification/Coder/Sigil/Replay.lean):
terminal status, call count, site order, rejection codes, guard witnesses and
the Retry graph (start plus twelve outcome transitions). Four structural
diagnostic expectations are explicit examples, not a verified parser. The
runner also edits Retry to stop at two blanks and renames `finish` to show
that routing comes from the supplied graph. No legacy-loop A/B claim follows.

## Nested execution

```sh
printf '%s\n' '{"grants":["model"],"turn_limit":2,"replies":["empty","answer"]}' |
  "$bin" --program benchmarks/sigil/nested-retry.sgl --entry NestedRetry -p test --script -
```

[The graph](nested-retry.sgl) passes a `Turn` into `Fetch`, a `Context` into
`RequestText`, and returns a `Reply` through two calls. None of these types
can be supplied in entry JSON. A composite visit and every inner visit each
cost one activation. Success on the last ticket can unwind without new tickets.
The trace is in admission order, not completion order. Frame 0 is the root;
other `frame` values point to the `id` of the composite visit. The two turns
use child frames 3/5 and 10/12 respectively. Each has fresh bindings; fuel,
turns and the synthetic reply cursor remain shared. No child can add a grant.
The driver compares all six original Retry cases at the open, turn, ask,
classify, finish and terminal boundaries. It separately checks that 64 nested
agents unwind on exactly 64 tickets and the loader rejects 65 definitions.

## Automatic compaction probe

Run the actual `CompactContext` definition with a tiny synthetic parent. The
harness appends the parent to the unchanged file in a temporary directory;
it neither invokes `Coder` nor grants CLI access to session handles.

```sh
cat benchmarks/sigil/coder.sgl benchmarks/sigil/summary-probe.sgl.in > target/summary-probe.sgl
printf '%s\n' '{"grants":["model"],"turn_limit":1,"summary":{"over_limit":true,"projection_fits":false,"parts":["ok","ok"],"smaller":true,"transcript_matches":true}}' |
  "$bin" --program target/summary-probe.sgl --entry SummaryProbe -p test --script -
```

This runs one automatic probe in a projected, unpinned context. `parts` is
an ordered script of observations. `pending` anywhere blocks all submissions;
`denied` stops before that send; `lost` counts a send but no report; `invalid`
counts a report before decode fails; `ok` appends a part. No cut (`[]`), a
fitting projection, a non-reducing candidate, or a changed transcript cannot
produce a replacement. The result `output.changed` comes from inspecting the
returned report. `summary.sent`, `summary.reported` and `summary.archives` are
synthetic counts. In the example they are 2, 2 and 1. `calls` is 0: the probe
stops before main inference. A successful *probe* can report `changed:false`.

[The external driver](frames.rs) compares six nested cases and nine automatic
summary cases with [Lean](../../verification/Coder/Sigil/Frames.lean). It also
checks sibling isolation, failure propagation, transitive grant and feature
checks, and fuel exhaustion after a send. The probe does not compute tokens,
price usage, hash prompts, store archives or modify history. Inputs stand in
for host observations; unknown costs remain unknown. This is not a benchmark
against legacy Coder or a live compaction adapter.

## Reproduce the Lean reply projections

After `mise exec -- make lean-verify-model`, from the repository root:

```sh
export MISE_AUTO_INSTALL=0 MISE_EXEC_AUTO_INSTALL=0
(cd verification && mise exec -- lake env lean -DwarningAsError=true --run CheckSigil.lean ../benchmarks/sigil/cases.json)
```

[CheckSigil.lean](../../verification/CheckSigil.lean) reads the exact scripted
reply inventory and checks terminal status and call count against the Lean
model. Changing a count or dropping a script must fail. This standalone check
requires the benchmark directory, unlike the isolated model build. It is separate
from the CLI receipts checked by `make lean-verify-implementation-conform-to-model`.

## Walkthrough: three blanks, then a surplus answer

With four turns allowed and sufficient activation fuel, the first `open.ready`
activates `turn`. Each completed text turn visits `turn`, `context`, `ask`,
`classify`, `finish` in that order. Every visit has a fresh identity.

| Reply | Consecutive blanks after settlement | Edge | Calls so far |
| --- | ---: | --- | ---: |
| `empty` | 1 | `finish.empty -> turn` | 1 |
| `empty` | 2 | `finish.empty -> turn` | 2 |
| `empty` | 3 | `finish.empty -> fail EmptyReply otherwise` | 3 |
| `answer` | — | No visit, no effect, no output | 3 |

The initial host model is checked for arbitrary suffixes by
[`third_empty_stops`](../../verification/Coder/Sigil/Consistency.lean).
The implementation gate rejects a mutant that reports one more call, even
if the terminal status remains correct.

## Invalid controls

| Source | Required reason |
| --- | --- |
| [Missing port](invalid/missing-port.sgl) | `input.absent` is undeclared. |
| [Stale binding](invalid/stale.sgl) | `choose` can bypass `cache`; `use` has no value on that path. |
| [Overlap](invalid/overlap.sgl) | Two destinations at 2. Order must not break the tie. |
| [Gap](invalid/gap.sgl) | No destination at 2. |
| [Closed cycle](invalid/cycle.sgl) | No path to success, even if a host supplies fuel. |
| [Recursive declaration](invalid/recursive.sgl) | Recursive expansion could diverge before consuming an activation. |

Check `baseline.toml` digests against the recorded Git revision, not the
current worktree. Reproduce with the pinned tools, automatic installation off,
and the two listed commands run sequentially. The baseline includes a failed
fixture attempt and its unchanged rerun; it predates the new G0 proofs.

## Scope pressure

Run `make benchmark-scope` with the trusted development toolchain. The
[synthetic sweep](../../crates/coder-observe/examples/scope_pressure.rs)
uses deterministic groups of 1/2/8/64 concurrent activation aliases, **not**
that many OS threads. It covers 100/1,000/10,000 sites with 16,384 visits
per cell, then 1,000,000 visits at 64 lanes and 10,000 sites. Each visit
publishes two transitions to a 1,024-event ring. Absent means no reader
(publication still enabled), attached reads every 256 events, disconnected
reads once then leaves, and stalled reads after eviction and resynchronizes.
The CSV reports elapsed microseconds in publication loops and in the whole
run including encoding, reader validation and recovery, excluding setup.
This is serialized test work, not time the interpreter waits on a viewer.

The [headless measurement](../../crates/coder-scope/src/pressure.rs) uses
one 1400×820 viewport, 20 warm-up and 200 measured frames with one start
and return per frame. It reports nearest-rank p50/p95/p99 for draw through
CPU tessellation and enqueue through the same boundary. It excludes native
scheduling, IPC, compositor, display and vsync. It cannot establish 60 Hz,
RSS, process CPU utilization or the live event-to-pixel latency target.
There are no provider requests or pricing observations in either experiment.

### Local measurement, not a release threshold

One Apple M5 Pro, Darwin 27.3.0 arm64, Rust 1.100.1 unoptimized development
build. All 52 sweep cases passed their cursor and active-set checks where a
reader was current. For 1,000,000 visits (2,000,000 events, 64 simulated
lanes, 10,000 aliases), one run gave:

| Reader policy | Event batches decoded | Publish loops, ms | Entire loop, ms |
|---|---:|---:|---:|
| Absent | 0 | 616.253 | 616.475 |
| Attached | 7,813 | 648.761 | 8,776.915 |
| Stalled, then gap and snapshot | 0 | 653.852 | 669.194 |
| Disconnected after first batch | 1 | 649.443 | 650.665 |

The attached case spends most of its time outside publication. The other
three rows **skip most or all event decoding**, not an equal amount of work.
On the separate headless test, draw through tessellation was 3.096 / 3.428 /
3.891 ms and enqueue through tessellation was 3.096 / 3.429 / 3.891 ms
(p50 / p95 / p99). That test starts drawing immediately after enqueue; a
real window can wait for another repaint. Neither measurement is CLI latency.
