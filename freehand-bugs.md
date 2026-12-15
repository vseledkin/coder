# Freehand bug backlog

Keep reproducible reference defects separate from compatibility requirements.
The entries below were reproduced on 2026-12-14 using temporary copies of
`external/FreeHand-main/src`. No live clipboard or model was involved.
This file tracks local findings against that checkout.

## FH-001 · Recall removes literal image markers

**Impact** · The editor can change the meaning of a prompt or corrupt a path.

`freehand/ui.py`, `Interactive.for_history`, removes all text matching the
image placeholder pattern after expanding file paths. An empty image table
is enough to reproduce the first case.

| Input | Freehand recall | Required behavior in Coder |
|---|---|---|
| `Explain [Image #1] notation` | `Explain notation` | Keep the literal text |
| Dropped file `/tmp/demo [Image #42].png` | `'/tmp/demo .png'` | Keep the complete path |

Coder removes only markers bound to a clipboard capture in the submitted
message. [Editor tests](src/terminal/tests/attachments.rs) check literal
markers, quoted paths, journal replay and cross-session recall.

## FH-002 · Later text can reuse a previous capture

**Impact** · A subsequent request can include image bytes the user did
not select for that request.

After `Interactive.add_image` returns `[Image #1]`, compose a message using
that token. Then compose `Explain [Image #1] notation` without another paste.
`Interactive.compose` selects the earlier capture again. The image table
survives until `forget_inputs` runs on a conversation change.

Coder moves the bytes out of the editor on submission. Literal text in
a later prompt or in a recalled row has no access to those bytes.
[Editor tests](src/terminal/tests/attachments.rs) exercise the same chat,
a new chat, identical history matches and returning to an unfinished draft.

## Reproduction for FH-001 and FH-002

Run the following Python in a temporary copy of Freehand with its
`src` on `PYTHONPATH` and its terminal dependencies installed. It calls the
actual reference methods with an isolated editor state. A future fix should
preserve the first two strings and print an empty final list.

```python
from pathlib import Path
from types import SimpleNamespace
from freehand.ui import Interactive

ui = Interactive.__new__(Interactive)
ui.pastes, ui.images, ui.image_paths = {}, {}, {}
ui.agent = SimpleNamespace(cfg={})
ui.cwd = Path.cwd()
literal = "Explain [Image #1] notation"
print(ui.for_history(literal))
ui.image_paths[1] = "/tmp/demo [Image #42].png"
print(ui.for_history("[Image #1]"))
ui.image_paths.clear()
token = ui.add_image(b"\x89PNG\r\n\x1a\nfixture", "clipboard")
ui.compose(token)
print(ui.compose(literal)[1])
```

## FH-003 · Interrupted duplicate commands lose their original spelling

**Impact** · A failed turn can put the body of a custom command into
the editor where the user expected to see the command they typed.

1. While a turn is busy, submit `/inspect this` with an `inspect.md`
   template containing `old $ARGUMENTS`.
2. Replace the template with `new $ARGUMENTS` and submit `/inspect this`
   again before either message is delivered.
3. Fail the turn and inspect the returned draft.

In a temporary copy, `Interactive.handle` queued `old this` and `new this`.
`Interactive.return_pending` restored `old this` followed by `/inspect this`.
The `sent_as` dictionary uses the command spelling as its key, so the
second expansion overwrote the first mapping.

Coder keeps the original and expanded text together for each submission.
The [terminal regression](tests/cli/terminal.rs) changes the template
between identical submissions, injects an HTTP 400 and checks that both
original commands return to the editor.

## FH-004 · Accepting a later message removes the wrong draft

**Impact** · The terminal can show an already delivered message as pending
and lose the spelling of a different command. This needs no duplicate
commands or template changes.

In a temporary copy, with an `inspect.md` template of `Inspect $ARGUMENTS`,
I ran these calls on an isolated `Interactive` session.

```python
ui.busy = True
ui.handle("/inspect first")
ui.handle("last")
ui.agent.steered(["last"])
print(ui.queued, ui.agent._inbox)
ui.return_pending()
print(ui.prefill)
```

The UI queue contained `['last']` while the agent inbox held
`[('Inspect first', [])]`. The draft became `Inspect first`.
`Agent.steered` removes the accepted text from the inbox, but
`Interactive.observe` always removes the first displayed message.

Coder tracks each send by position. The [WebSocket regression](tests/cli/steering.rs)
accepts the first and last sends and rejects the middle command. After
the continuation refuses, the editor shows only `/inspect second`. Pressing
Enter expands it again using the current template.

## FH-005 · Returned shell output can attach local images

**Impact** · Retrying an interrupted request can send an image file
named by a command, even when the user never selected that image.

In an isolated session with `work` as the working directory, run these
calls against a temporary copy of Freehand.

```python
(work / "fixture.png").write_bytes(b"\x89PNG\r\n\x1a\nfixture")
ui.busy = True
ui.shell('!printf "shell output fixture.png"')
ui.return_pending()
print([(label, len(data)) for label, data in ui.compose(ui.prefill)[1]])
```

The reference returned `[('fixture.png', 15)]`. The restored editor text
contains the shell command and its output. On submission, `Interactive.compose`
runs image discovery over that entire text. The same experiment with
`@fixture.png` selected no image in this Freehand checkout. Coder also
accepted that spelling before the fix.

Coder binds a removable marker to the command output and expands it once
after image selection. The [terminal regression](tests/cli/terminal.rs)
rejects an active HTTP request and inspects the next one after keeping or
deleting the marker. The [attachment matrix](src/terminal/tests/attachments.rs)
combines bare and explicit paths in the output with real user selections
and checks the saved image bytes and history.

## FH-006 · Unknown cost allows another capped request

**Impact** · A session with a spending limit can continue making requests
after it loses the information needed to enforce that limit.

In a temporary checkout copy, use the upstream `FakeResponses` with two
answers, a model named `unpriced-local` and no custom pricing. Configure
the local server as `api_base`, set `auth` to `none`, disable live steering
and set `max_cost_usd` to 0.01. Call `Agent.submit("first")`, then
`Agent.submit("pending")`.

After the first answer I observed `cost_known = False` and `cost_usd = 0.0`.
The second submit also returned `replied`. The server received two requests.
`Agent.run_turn` compares the numeric subtotal against the cap without
checking whether the total is known.

Coder checks the priced total before sending more work. The
[budget tests](tests/cli/limits.rs) check a missing total after the first
answer. The [resume tests](tests/cli/options.rs) also cover an unpriced
call in a previous process. [Spending tests](tests/cli/spending.rs) also
exercise ACP, standalone tasks and recovery with missing or invalid totals.

## FH-007 · A blocked prompt enters the transcript

**Impact** · A later request can include a user message that the spending
limit prevented from reaching the provider when it was submitted.

Repeat FH-006 in a fresh session with `pricing_per_token` set to
`{"output": 0.0002}`. The fixture reports 50 output tokens and the first
answer costs exactly 0.01. The second submit returned `stopped_max_cost`
and the server received just one request, but `transcript.json` contained
`pending`. In the reference, `Agent.submit` records and saves the prompt
before `Agent.run_turn` checks the limit.

Coder checks the total before saving input across all four clients. The
[terminal cases](tests/cli/limits.rs) verify recovery and resubmission.
The [resume cases](tests/cli/options.rs) check unchanged messages and
transcript bytes, and only a session-open event appended to the journal.
The [spending cases](tests/cli/spending.rs) check the journal, transcript,
message history, ACP image files and provider requests in separate processes.

## FH-008 · A split summary can exceed the spending limit

**Impact** · The second summary request can start after the first has
already exhausted the session budget.

Use the local `FakeResponses` and prices from FH-007 in a fresh interactive
session. Set `compaction` to
`{"enabled":true,"threshold_tokens":1000,"keep_recent_tokens":1}`.
Save four messages in order, a user request, an assistant answer of 8,200
`x` characters, another user request and an assistant message `tail message`.
Run `Agent.run_turn(interactive=True)` with two short scripted summaries.

The server received two requests. The first summarized the older exchange,
and the second summarized the beginning of the current task. Each cost
$0.01. Freehand archived the transcript and returned `stopped_max_cost`
with a $0.02 total against a $0.01 cap. Its `compact_context` loop checks
cancellation between summary calls but leaves the cost check to `run_turn`.

Coder checks the cap before each part. The [split cases](tests/cli/compaction.rs)
keep the first charge and the original transcript when the next part is blocked.

## FH-009 · A tool-free summary can request a legacy function

**Impact** · A Chat Completions summary can ask the provider for a function
call despite its empty tool list. This observation concerns the outgoing
request. The fixture did not execute a function.

Use a local `FakeChat` server with the first three messages and compaction
settings from FH-008, a $1 cap and the following session setting.

```json
{
  "request_extra": {
    "temperature": 0.3,
    "functions": [{"name": "example", "parameters": {"type": "object"}}],
    "function_call": {"name": "example"},
    "response_format": {"type": "json_object"},
    "max_tokens": 1234
  }
}
```

Freehand removed the response format and replaced the output limit for
the summary, but sent both legacy function fields alongside `"tools":[]`.
Coder [reserves both names](src/agent/options.rs) for all Chat Completions
requests. [Provider tests](tests/cli/compaction.rs) check both request
bodies, including temperature and the separate summary output budget.

## FH-010 · Reused call IDs hide interrupted work

**Impact** · A resumed request can contain one tool call without a result
even after the runner reports that recovery found no missing results.

In a temporary reference copy, build two user exchanges with one Bash call
each. Use the same call ID `repeat` in both. Give only the first call a
`function_call_output` containing `kept`. Convert the items with
`providers.convert` to Responses, Chat Completions and Anthropic Messages.
Call each provider's `open_calls` and `pair_calls(items, "interrupted")`.
Repeat with the sole result on the second call.

All six runs reported no open calls and added zero results. Each provider
uses a set of answered IDs over the entire transcript. A single result
therefore satisfied both occurrences.

Coder [matches only later results](src/session/pairs.rs) and consumes each
one once within its exchange. The [process tests](tests/cli/pairs.rs) use
two parallel calls per exchange, reversed result order and two successive
resumes. Missing results become interruption records without running a tool.

## FH-011 · Duplicate IDs in a live reply dispatch twice

**Impact** · A provider can repeat a tool request under the same ID in
a single reply and the runner can execute the action twice.

Create a standalone session with the reference `make_session` and
`FakeResponses`. Script the first reply with two copies of
`call("bash", 1, command="true")` and the next reply with `say("done")`.
Replace `agent.tool_bash` with a stub that records the call number and
returns `"simulated"`. Run `agent.run()`.

The stub received calls 1 and 2. Both results went back to the provider
as `call_bash_1`, and the run finished successfully. No shell command
was needed to demonstrate the duplicate dispatch.

Coder rejects the entire ambiguous batch before executing any member.
The completed reply still counts toward usage and spending limits.
The [duplicate-call tests](tests/cli/pairs.rs) also check a capped restart.

## FH-012 · Compaction accepts an extra tool result

**Impact** · A summary can treat duplicate output as separate evidence
and replace the malformed part of the active transcript.

Create two exchanges like FH-010, each with calls `a` and `b` followed
by their results in reverse order. Include 8,200 characters of history in
the first prompt. Convert to each provider's native messages, then duplicate
the final result item immediately before the second prompt. Run
`compaction.prepare(items, 1)` on each transcript.

Freehand proposed cuts at positions 7, 6 and 6 for Responses, Chat
Completions and Messages respectively. Both copies of the duplicated
output were in the portion selected for summarization. The planner
silently discards a result ID from its pending set even when no call
is pending for it. This reproduction inspected the plan only.

Coder [declines to compact](src/compaction.rs) if a result has no matching
pending call, two unresolved calls share an ID, or an ID is missing. The
original items remain available for inspection and correction.

## FH-013 · A hard exit loses completed work from a tool batch

**Impact** · After a restart the model can ask to repeat a command that
already changed files. The session can also understate usage.

Use Freehand's `FakeResponses` and `make_session` with two Bash calls in
one reply. In a child process, let the real `Agent.tool_bash` run
`printf first` for the first call. On entry to the second call, use
`os._exit(27)` to simulate process loss before any exception handler
can save the session. Reopen the same directory with a new agent and
return a text answer to its next request.

In the isolated reproduction, `log/outputs/t001_c1.txt` contained
`first`. The transcript and the next request contained only the original
user message. No metadata had been saved before the exit. The final
metadata reported zero tools and one model call. The reference agent saves
the transcript and metadata after the loop over all calls. Its separate
KeyboardInterrupt test explicitly saves both files after the exception.

Coder [checkpoints each result](src/agent.rs) with its counters. The
[process test](tests/cli/pairs.rs) kills the CLI after the second command
appends a byte. A fork and the original session both retain the first result
and report the second as interrupted. Neither command runs again. A process
can still die between an external effect and its checkpoint, so users must
check the effects of interrupted commands before retrying.

## FH-014 · Journal replay can give a command the wrong output

**Impact** · In an imported journal an editor can report that a command
succeeded using an unrelated result. Provider IDs can be reused across
turns, and older journal records omit them.

In a temporary copy, call `control.history` on a journal with a Bash
`tool_call` for `echo first` with ID `a`, followed by a Bash `tool_result`
with ID `b`, exit code zero and an output file containing
`$ echo second` followed by `late result`. Freehand reported `echo first`
as finished with `late result`. Repeating the probe with matching IDs
separated by a `session` or `turn_end` event also paired the rows.
An explicit `interrupt` correctly left the call unfinished.

[Coder's journal reader](src/history/timeline.rs) tracks one running
command during serial execution. Results must have the same ID, including
when both omit it, and a compatible tool name. Session and turn boundaries
close the slot. A mismatched row cannot consume the real result. The raw
journal remains intact. [Replay tests](tests/cli/playback.rs) cover the
terminal, ACP, HTML and Markdown.

## FH-015 · Clipped history can acquire another reply or command's ending

**Impact** · A replay can show an invented command or a reply that was
never given in that turn.

Create two assistant messages with 4,000 identical characters and distinct
suffixes `FIRST` and `SECOND`. Create two function calls with commands
beginning with 3,020 identical ASCII characters and the same two suffixes.
In an old-format journal, save the first 4,000 characters of each reply and
the first 3,000 characters of each JSON argument string. In the full
transcript keep the original messages and calls. Freehand's
`export.timeline` restored `SECOND` for both messages and both commands.
The last entry in a dictionary keyed by the clipped text wins.

Coder restores a suffix only when the remaining transcript supplies enough
matching entries and all candidates agree. Otherwise it retains the recorded
prefix. An incomplete JSON string can end inside a Unicode escape. The
[legacy tests](tests/cli/playback.rs) check safe display and both insertion
orders without changing the provider transcript.

## FH-016 · An unfinished color reply can swallow the first prompt

**Impact** · The terminal can appear unresponsive, or parts of a terminal
reply can become keyboard input.

Create a fresh `freehand.terminal_theme.ColorParser` for each row. Call
`feed("\x1b]11;rgb:0/0/0")`, then `flush()`. Feed the second string and
flush again. The color reply lacks a terminator.

| Second string | Concatenated key data | Pending data |
|---|---|---|
| `hey\r` | Empty | `\x1b]11;rgb:0/0/0hey\r` |
| `\x1b[200~note \x1b[201~hey\r` | `\x1b]11;rgb:0/0/0note hey\r` | Empty |

Coder remembers the end of a complete value across a pause. A valid
terminator still completes the reply. If the user starts typing or pastes
instead, Coder resumes input at the saved boundary. [Terminal tests](tests/cli/terminal.rs)
check the visible draft before Enter, the editor invocation count and
the message delivered to a loopback provider.

## FH-017 · A longer name can send a different image

**Impact** · A prompt about a backup file or query can send an unrelated
local image to the provider.

Put a valid `shot.png` in a temporary directory. Call
`freehand.inputs.find_images(text, cwd, 4_000_000)` with that directory
as `cwd`. The reference returns a provider image part for `shot.png` in
each of `shot.png.bak`, `shot.png.example` and `shot.png?width=200`.
The single-file drop function `image_path` returns no match for all three.
The message matcher accepts a punctuation character after the extension
without checking the rest of the word.

Coder checks the rest of the word for both ordinary and explicit `@`
mentions. The [interactive tests](tests/cli/runtime.rs) inspect the request
sent to a loopback provider. They also check that a period, comma or
question mark at the end of a sentence still allows the intended image.

## FH-018 · Harbor publishes an incomplete cost as the trial total

**Impact** · Harbor can understate the cost of a benchmark or show a free
run when the cost is unknown.

Create a `FreehandAgent` from `freehand.integrations.harbor`, set its
`_context` to a fresh Harbor 0.28.0 `AgentContext` and call `_refresh`
with an environment that returns a successful metadata read. With
`{"cost_known": false, "cost_usd": 0.00191}`, the agent reported
`context.cost_usd == 0.00191`. With the same flag and a zero subtotal,
it reported `0.0`. The adapter copies the subtotal without checking
whether the total is known. This affects reporting independently of the
spending decision in FH-006.

Coder reports an unknown total as `None` and keeps the subtotal in the
trial metadata. [Harbor checks](tests/harbor_results.py) exercise the
case where only the first of two calls supplies usage.

## FH-019 · Missing usage looks like a free call

**Impact** · A session export can understate tokens and cost. A model with
a published rate can appear to have processed a request for free.

In a copy of Freehand, use `runtime.agent.Agent.account` with model
`gpt-6-astra` and fresh zeroed counters. Pass a reply with 1,000 input
tokens and 100 output tokens, then a reply with an empty `usage` object.
Save the metadata and run `session.export_markdown` after each reply.

The first journal entry charged $0.015. The second recorded zero input,
zero output and a $0 charge. The agent kept `cost_known=True`. The export
changed from one to two model calls and still presented 1,000 input and
100 output tokens as totals. Even after setting `cost_known=False`,
`stats.freehand` estimated $0.015 from those counters and reported no
unpriced input.

In a call trace, record a successful response with only
`{"input_tokens": 0}` in `usage`. Freehand's `cli.cmd_trace` printed
`0 in, 0 out`. Coder shows `0 in, unknown out` for that
[trace fixture](tests/cli/trace_listing.rs).

Coder keeps each call's completeness in the journal, labels partial
counts in statistics and reports unknown totals in session summaries.
A provider can still quote a price without giving counts. The
[reporting tests](tests/cli/options.rs) exercise both directions and
distinguish missing usage from a measured zero.

## FH-020 · A negative cache price can bypass a spending limit

**Impact** · An invalid rate can offset other charges and allow another
model request under a cap.

Use `tests.fakes.make_session` with a loopback Responses server, no auth,
a $0.04 cap and these per-token prices in dollars.

| Input | Cached input | Cache write | Output |
|---:|---:|---:|---:|
| 0.01 | -0.009 | 0.001 | 0.01 |

Call `Agent.load_config()`, check the agent's `api_base` against the local
server and submit two prompts. Return ten input tokens, five cached tokens
and one output token for each response. The first cost was $0.015 with
`cost_known=True` and both requests reached the server. Changing the cached
price to $0.001 gave $0.065 and stopped the second request. With three
writes, no reads and a write price of -$0.02, the first charge was $0.02
and both requests were sent again.

Coder rejects negative rates even if the final sum would be positive.
A valid provider quote can still price the call. Without one, Coder blocks
the next capped prompt. [Price tests](tests/cli/spending.rs) measure the
second request and the saved transcript after resume.

## FH-021 · Cache reads and writes can exceed total input

**Impact** · Invalid cache counters can produce an apparently complete
usage report and an unreliable price.

Repeat the FH-020 loopback test with positive prices of $0.01 for ordinary
input and output and $0.001 for reads and writes. In the Responses usage
object return ten input tokens, nine reads, two writes and one output token.
Freehand clamps plain input to zero, bills eleven cached or written tokens
and reports a known $0.021 charge. Both requests reached the server.

The saved-session report also printed 150% cached for a single call
with 10 input tokens, 15 cached tokens, one output token and $0.42 recorded.
Coder [retains the charge and hides the percentage](tests/cli/stats_parity.rs).

Coder checks that the categories partition the reported input. It marks
inconsistent usage incomplete and skips the estimate. An independent quote
remains usable. Anthropic's separate cache counts are added to uncached
input before the check. [Pricing.lean](verification/Coder/Pricing.lean)
proves conservation for accepted partitions.

## FH-022 · Full summaries lose the end of a long first line

**Impact** · The end of a provider's summary can disappear from the
conversation even when the user explicitly asks to see the full text.

Use a Freehand `ui.Renderer` with `thinking="full"` and an in-memory Rich
console. Stream a summary part with no bold heading. Give it 100 copies
of `界` followed by `CONTINUATION`, a newline and `Known body`. Finish
the part and the output item. The console showed 100 copies and the
body but omitted `CONTINUATION`. The renderer limits the title to 100
characters and skips the entire first line when locating the body.

Coder applies that limit only to plain title previews. The
[streaming and replay test](tests/cli/summaries.rs) checks the suffix
in the saved journal, a resumed terminal and live full output.

## FH-023 · Large private shell pastes reach the model

**Impact** · A command marked private with `!!` can appear verbatim in
provider input, including any credentials in the command line.

In a temporary trusted workspace, set `api_base` to a loopback
`FakeResponses` server and start Freehand with `--allow-bash`. Using
the upstream PTY driver, send a bracketed paste containing
`!!printf private > privateflag #` followed by 1,501 copies of `x`.
Press Enter. The draft showed a paste label, the marker file was absent
and the server received the entire private command with a trailing space.
`Interactive.on_paste` in `freehand/ui.py` substitutes the label before
the input is classified as shell or message text.

Coder keeps an initial `!!` visible as a shell command, subject to the
normal Bash permission. The [terminal test](tests/cli/terminal.rs)
checks the local marker and inspects subsequent provider requests,
including after a restart. Ordinary folded `!` and slash-prefixed
messages follow the [shared behavior](tests/terminal_editing.py).

## FH-024 · A fast MCP reply can be lost on macOS

**Impact** · A persistent server can finish a call successfully while the
client reports that it could not reach the proxy. Repeating a tool call
after this error can repeat its effects.

Reproduced with `freehand/mcp.py` and a local Unix socket on macOS. Call
`_sock_call` with a ping. Have the peer read through the newline, send
`{"ok":true}\n`, close and signal a threading event. To force the ordering,
use a socket subclass whose `shutdown` waits for that event before calling
the real implementation. The write shutdown raised errno 57. A peek on
that same socket still returned the entire valid reply. Freehand raised
`McpError` before trying to read it.

Both workers already read newline-delimited requests. Coder now sends
one line and reads the reply directly. The [socket regression
test](src/mcp/persistent.rs) forces peer closure before the final write
returns and checks success, a server error, empty input and truncated JSON.

## FH-025 · A malformed MCP page silently truncates tool discovery

**Impact** · An incomplete server reply looks like a complete tool list.
An agent can conclude that a tool on a later page does not exist.

Use a local stdio server with `mcp tools test --json`. On the first
`tools/list` request, return `{"tools":[{"name":"one"}],"nextCursor":"again"}`.
For the second result try `{}`, `{"tools":null}`, `{"tools":"partial"}`
or `null`. Both Freehand and Coder at `599db21` printed just `one` and
exited successfully in all four cases. Freehand also accepts `false`
and `0` as final cursors. Its client treats any falsy cursor as termination.

Coder now requires a tools array on every page and rejects non-string
cursors other than null. A valid empty array can still finish the list.
Malformed pages, cycles and unfinished pagination at the limit leave stdout
empty and return a failure. The [process test](tests/cli/mcp.rs) checks the
exit status, request parameters and output against the [pagination
model](verification/Coder/Pagination.lean).

## FH-026 · Invalid MCP call results can look successful

**Impact** · A command or agent can mistake a broken tool response for
a successful call with no output.

Run `mcp call test echo` against a local stdio worker that replies to
initialization normally, then returns the matching JSON-RPC ID with a
result of `null`, `[]`, `"wrong"`, `{}` or `{"content":"oops"}`. Freehand
exited successfully with blank output for all five, as did Coder at
`3494032`. Freehand coerces a non-object result to an empty dictionary.

Coder also had a separate error with `"isError":"true"`. It returned
success even when the tool's message said `declined`. Freehand returned
failure in that case. Coder now checks the result shape and the boolean
flag before printing content or saving media. Its [process
test](tests/cli/runtime.rs) checks invalid flags, malformed content,
private media, extension blocks and valid empty and structured replies.

## FH-027 · Cleanup deletes snapshots for live folders ending in whitespace

**Impact** · A retained project can lose its undo history when old snapshots
are cleaned up.

In a temporary home, create a project whose name ends in a space. Create
`snapshots/example/workdir` containing the absolute project path followed
by a newline. Set the snapshot directory's modification time to 45 days
ago. Both `gc --dry-run` and `gc` classified the workdir as missing in
Freehand and Coder at `32bded4`. The same happened with a trailing tab
or newline. Both readers stripped whitespace belonging to the filename.

Coder now removes one record terminator and protects either possible
interpretation of an old marker. An uncertain path lookup cannot justify
deletion. The [snapshot test](tests/cli/snapshots.rs) uses a real project
ending in a space, tab and newline. It runs cleanup with zero days of
retention, then checks that diff and undo still work.

## FH-028 · Cleanup ignores active repository and session locks

**Impact** · Cleanup can remove a checkpoint or saved tool output while
another process is using it.

In a temporary home hold exclusive locks on `snapshots/busy/freehand.lock`,
`trash/busy/.state/session.lock` and `sessions/busy/.state/session.lock`.
Give the snapshot an absolute missing workdir. Add a file under
`sessions/busy/log/outputs` and age the three top-level entries past the
retention threshold. Freehand listed and removed all three candidates.
Coder at `32bded4` listed all three and removed the snapshot and trash.
Its apply step already skipped active session outputs.

Coder now checks the same locks during preview and cleanup. Busy entries
stay eligible for a later run after release. The [lock
matrix](tests/cli/snapshots.rs) also covers linked lock files, missing
locks, recent entries and the trace associated with a trash entry.

## FH-029 · Session management follows linked directories and locks

**Impact** · Removing a saved conversation can delete another folder's
session or trace. Moving a session to trash can write outside the home.

In isolated homes with a synthetic session, link the sessions root to
a sibling fixture containing the same ID. Freehand's `sessions --yes rm ID`
removed the sibling session. Repeating with the trace root removed the
sibling trace. The CLI uses `cmd_sessions`, `session.find` and
`runtime.calltrace.trace_dir`. In separate tests of `session.trash`, a
linked `.state` or `.state/session.lock` created a lock in the sibling.
A linked trash root redirected the move by `_move_to_trash`.

Coder validates these paths before moving a session. Its CLI and ACP
use the same lock opener. See the [session tests](tests/cli/history/links.rs)
and [editor lease regression](tests/cli/acp.rs).

## FH-030 · HTML export includes data from linked files

**Impact** · An exported conversation can include unrelated private text.

Point the journal of an isolated synthetic session to a sibling file
with a unique message. Freehand's `sessions --html export ID` included
that message. In a second fixture, link only `transcript.json` and give
the journal a clipped 4,000-character reply. Freehand restored the
sibling's longer response into the page. Both paths run through
`export.py` journal and timeline reconstruction.

Coder rejects linked session records and journals before exporting.
The [export tests](tests/cli/history/links.rs) verify that the CLI fails
without publishing a file or printing the linked data.

## FH-031 · Resuming a trace can lose the next request

**Impact** · A crash during one write can destroy evidence of a later
successful write.

Use `runtime.calltrace.Trace.request` to record request 1. In separate
copies, make one change below, reopen the trace and record request 2 with
a new input item. Inspect it with `runtime.calltrace.Reader`.

| Change before reopening | Freehand result |
|---|---|
| Append `b'{"n":'` to `requests.jsonl` | Only request 1 appears. |
| Append `b'{"h":"garbled'` to `blobs.jsonl` | `Reader.check(2)` raises `KeyError`. |
| Remove the final newline after the complete request in `requests.jsonl` | Both requests disappear. |

Freehand appends to the unfinished line and skips the combined record.
Coder's [trace writer](src/trace/shared.rs) adds a missing newline after
complete JSON or truncates an incomplete final record under the session
lock. Read-only inspection leaves the files unchanged.

## FH-032 · Trace listing omits the last context edit

**Impact** · A trace can count an edit without showing what changed.

Record one request in turn 1, then call `Trace.edit(1, "compaction", old, [])`
and stop. Freehand's `cli.cmd_trace` counted one edit but printed no
detail row. It waits for a request in turn 2 before showing the edit.

Coder [lists](tests/cli/trace_listing.rs) edits before the next affected
request and shows any remaining edits at the end.

## FH-033 · Trace export succeeds after the request hash fails

**Impact** · An altered body can be mistaken for the request sent to a provider.

Record a request containing `original` and change only that string to
`modified` in `blobs.jsonl`. Freehand's `trace ID --verify` reported zero
of one requests verified and exited 1. Yet `trace ID --request 1` printed
the modified body and exited 0. With `-o`, it warned about the mismatch
after writing the file and still exited 0.

Coder [checks the hash](tests/cli/trace_listing.rs) before printing a
request or creating its destination. Verification reports all affected IDs.

## FH-034 · Manual skills can appear in model context

**Impact** · A model receives the name, description and path of a skill
the user marked for explicit invocation only.

In a personal `SKILL.md` header, use `disable-model-invocation: true # manual`.
Freehand's `session.front_matter` keeps the comment in the flag value.
In a separate skill, put `disable-model-invocation: true` after a header
field containing 8,200 letters. `session.skills` reads only the first
8,000 characters for metadata. Both skills appeared in `session.context_block`.

Two more reproductions use a UTF-8 byte order mark before the opening
fence or an indented `---` inside a literal YAML description before the
flag. Freehand included the manual skill in both cases.

Coder's [skill tests](tests/cli/skill_parity.rs) check that these skills remain
available to the user and absent from the automatic model context.

## FH-035 · Session titles lose literal closing tags

**Impact** · A saved conversation can be hard to recognize in the session list.

Leave the title unset and use `Explain </context> closing tags` as the first
user message in `transcript.json`. Freehand's `session.first_user_text`
returned `closing tags` because it discarded everything through the last
closing tag, even without a project preamble.

Coder's [listing test](tests/cli/listing.rs) preserves the literal text
both on its own and after an actual project preamble.

## FH-036 · A folder name can split a session listing across rows

**Impact** · A single session can look like multiple entries.

Give one active session the JSON field `"cwd": "/project\nsecond-line"`
in `session.json`. Freehand's `sessions list --all` printed two lines
because `cli.cmd_sessions` printed the path verbatim.

Coder [renders each session on one line](tests/cli/listing.rs), including
paths containing newlines and imported fields with terminal controls.

## FH-037 · An unused Codex model receives the entire rollout's usage

**Impact** · Model comparisons can assign usage and cost to the wrong model.

In one recent `~/.codex/sessions/rollout-test.jsonl`, alternate
`turn_context` records with cumulative `token_count` events.
Set model `first` and report 1,000,000 input and 500,000 output tokens.
Switch to `second` and report totals of 3,000,000 input and 1,000,000
output. End with a context for `unsent` and no further usage.
Freehand's `stats --by-model` assigned both calls to `unsent`.

Coder [attributes each increase](tests/cli/stats_parity.rs) to the model
active at that snapshot. If counters decrease, it keeps the latest totals
once and marks them partial and unpriced.

## FH-038 · Unidentified Claude Code calls collapse into one

**Impact** · Imported usage can omit distinct calls and their charges.

Write two assistant records to `~/.claude/projects/example/trial.jsonl`.
Omit both `message.id` and `requestId`. Give the first record 1,000,000
input and output tokens each, and the second 2,000,000 each. Freehand's
`stats.claude_code` treated both records as the same `(None, None)` key
and counted only the first call.

Coder [retains anonymous records](tests/cli/stats_parity.rs) and still
deduplicates repeated entries with matching identifiers.

## FH-039 · Invalid imported token counters produce misleading statistics

**Impact** · An incomplete log can yield a false cost estimate or stop
the entire report.

Use `gpt-6-astra` in separate recent files from the two preceding cases.
Freehand's `stats --by-model` produced these results.

| Imported usage | Freehand result |
|---|---|
| Codex with 1,000,000 input, 1,500,000 cached input and no output count | 150% cached and $1.50 estimated |
| Claude Code with 1,000,000 input and no output count | $10 estimated |
| Claude Code with `"input_tokens": "bad"` and 100 output | `ValueError` |

Coder [reports partial counts](tests/cli/stats_parity.rs), omits the cache
percentage and preserves only charges supported by complete evidence.

## FH-040 · Invalid shell policy types restore full inheritance

**Impact** · A configuration typo can expose environment variables to a
child process the user intended to restrict.

Call `runtime.shellenv.filter_env` with a synthetic environment containing
only `EXAMPLE_TOKEN=x`. Try `{"ignore_default_excludes": "false"}` and
`{"inherit": false}` separately. Both returned the token. The first
policy bypassed the boolean comparison and the second fell back to
inheriting all variables.

Coder [rejects invalid policy types](tests/cli/hook_parity.rs) before
starting the shell command.

## FH-041 · Trailing whitespace can merge two repositories' trust decisions

**Impact** · A folder can inherit permission to load instructions and skills
from a different repository.

Initialize adjacent Git repositories named `workspace` and `workspace `
(the second ends in a space). In a temporary Freehand home, trust only
the first absolute path. Calling `session.project_key` on either repository
returned the first path and `session.trust` returned true for both.
`session.git_root` strips whitespace from the Git output.

Coder [tests both names](tests/cli/setup.rs) through nested directories,
including a refusal in the second repository while the first remains trusted.

## FH-042 · Model display names can inject terminal rows

**Impact** · A model service can insert misleading output into the list.

Return a model with slug `real` and display name `Good\nforged\u001b[31m`
from a local model endpoint. Freehand's `models` command printed a second
line beginning with `forged` followed by a literal color escape.

Coder [cleans display names](tests/cli/catalog.rs) before listing or caching
them and skips model IDs containing control characters.

## FH-043 · HTTP fallback can route local inference to a proxy

**Impact** · A request intended for a local service can reach the configured
HTTP proxy instead.

Run two loopback listeners, configure one as `HTTP_PROXY` without
`NO_PROXY`, and use the other as a model endpoint on `127.0.0.1`.
Freehand's `runtime.wsclient._proxy_for` returned no proxy for WebSocket
steering, but `runtime.providers._post` sent the HTTP request to the proxy.

Coder [tests an actual refused upgrade](tests/cli/runtime.rs) and verifies
that the original endpoint receives the POST and the proxy receives nothing.

## FH-044 · A throttled proxy tunnel loses its retry delay

**Impact** · The client can retry before the proxy permits another connection.

With a local proxy configured, call Freehand's `runtime.wsclient._connect`
for `2001:db8::1` on port 443 using `wss`. Reply to CONNECT with status
429 and `Retry-After: 10`. The resulting handshake error retained status
429 but its header dictionary was empty.

Coder [retries CONNECT](tests/cli/runtime.rs) with a bracketed IPv6 address,
records the requested wait and completes the WebSocket handshake.

## FH-045 · Completing a filename with spaces can attach another image

**Impact** · A person can unintentionally send a different file to the model.

Put distinct images named `draft a.png` and `a.png` in the same folder.
Freehand's terminal completion inserted `@draft a.png ` and
`inputs.find_images` selected only `a.png`. Completing a folder name
containing a space also closed the picker prematurely.

Coder [checks the selected image bytes](tests/cli/terminal.rs) in a real
terminal with competing names, both kinds of quotes and a literal `@`.

## FH-046 · Changing the API address forwards a saved credential

**Impact** · A temporary endpoint override can send the previous service's
key to a different service.

In an isolated home configure the OpenAI address, API key authentication
and a custom `api_key_env` naming a synthetic saved key. Override only
`--api-base` with a second, local endpoint. The Freehand request arrived
with an Authorization header. Both programs returned the local answer.

The reference also kept a private gateway account suffix, model-specific
request fields, effort and output limit when only the address changed.
Coder [detaches those settings](tests/cli/catalog.rs) on a new endpoint.

Coder [checks the destination](tests/cli.rs) before inheriting a saved
key name or sign-in mode. An explicit key override still works.

## FH-047 · Signing out can leave active tokens behind

**Impact** · Someone signing out can be told that no login exists while
local credentials remain.

Leave a synthetic account with access and ID tokens and no refresh token.
Freehand's `logout` reported that the user was signed out and left the
tokens in place. Coder [clears the active tokens](tests/cli.rs) even when
it cannot perform remote revocation, preserving unrelated accounts.

## FH-048 · A malformed settings file blocks credential removal

**Impact** · An unrelated configuration error can delay removing a saved key.

Save a synthetic API key, truncate `config.json` to an opening brace and
request logout for that key. Freehand stopped with exit code 2 during
settings validation. Coder [allows targeted logout](tests/cli.rs) and
leaves the damaged settings untouched.

## FH-049 · An account name can insert terminal rows

**Impact** · Saved identity text can misrepresent the status display.

Put a newline and a terminal color escape in a synthetic account's email
address. Freehand's `status` emitted both literally. Coder [prints each
account on one line](tests/cli.rs).

## FH-050 · Valid event streams can lose an MCP response

**Impact** · A completed tool request can appear to have no answer.

Have a loopback MCP server reply with one matching event containing a UTF-8
byte order mark before the first `data:` field, or separate lines using
carriage returns alone. Freehand failed to find the matching response.
Coder [handles both forms](tests/cli/mcp.rs) as well as LF and CRLF.

## FH-051 · A server error can echo private MCP headers

**Impact** · Tool errors can print a configured credential.

Send `X-Private: synthetic-only` to a local MCP fixture. Have it reply with
a JSON-RPC error containing `Rejected synthetic-only`. Freehand displayed
the entire message. Coder [redacts the configured value](tests/cli/mcp.rs).

## FH-052 · An ordinary tool error discards the editor's MCP session

**Impact** · Retrying a different tool call can lose server-side state.

On one HTTP server, return a JSON-RPC error with HTTP status 200 for the
first tool and succeed on the second. Freehand's ACP worker initialized
the server twice. Coder [keeps the valid session](tests/cli/mcp.rs). An
expired HTTP session is reopened on the next explicit request.

## FH-053 · Termination leaves a terminal in raw mode

**Impact** · The shell can lose normal input editing and echo after exit.

Open Freehand in a pseudo-terminal, acknowledge appearance notifications,
type a draft and send SIGTERM. The process exited with echo and canonical
input disabled. Alternate screen and appearance notifications remained
active. Coder [checks restoration](tests/cli/terminal.rs) at idle, during a
request and while Bash or an editor is running.

## FH-054 · A printed response can control the terminal

**Impact** · A provider reply can clear the screen or write to the clipboard.

Direct the output of `-p` to an isolated pseudo-terminal. A mock response
containing an OSC 52 sequence and an erase-screen sequence reached that
terminal unchanged in Freehand. Coder [filters terminal destinations](tests/cli/terminal.rs)
and preserves the original data in pipes and parsed JSON events.

## FH-055 · Decimal retry waits can exceed an equal cap through rounding

**Impact** · A permitted final attempt can be skipped.

Set `retry_budget_s` to 0.3 and have a local provider send two HTTP 503
responses with `Retry-After` values of 0.1 and 0.2 seconds. The next reply
is successful. Freehand made two requests and stopped. Coder [compares
durations](tests/cli/gateway.rs), completes the third request at the exact
cap and stops after two requests with a 0.299 second cap.

## FH-056 · Merging a linked branch can overwrite ignored files

**Impact** · A local file can disappear even when both checkouts look clean.

Ignore `local-only`, force-add it with contents `committed` on a linked
branch and write `personal` at the same path in the main checkout.
Freehand's `gitflow.merge_back` replaced the local bytes. Coder [checks the
prospective tree](tests/cli/git_parity.rs) before moving the main branch,
including collisions between files and directories.

On macOS with `core.precomposeunicode=false`, an incoming tracked name
using `e` plus a combining acute accent replaced an ignored `é` in
`gitflow.merge_back`. Git's `--no-overwrite-ignore` alone did not protect
the bytes. Coder accounts for Unicode normalization on macOS and also
checks the actual checkout when `core.ignorecase` is stale.

## FH-057 · Removing a worktree can delete ignored files

**Impact** · Local settings and generated files can be lost with the checkout.

Create an ignored `local-only` file in a clean linked checkout. The
`git worktree remove -- PATH` call used by Freehand's workbench deleted
the file without a force flag. This was reproduced through the Git helper.
Coder [refuses removal](tests/cli/git_parity.rs) until ignored files are moved.

## FH-058 · ACP accepts audio bytes as prompt text

**Impact** · Unsupported binary data can reach a model as text.

Send an embedded ACP resource with URI `file:///audio`, MIME type
`audio/wav` and blob `AAAA`. Freehand sent three NUL bytes to the local
provider. Coder [rejects unsupported content](tests/cli/acp.rs) before
writing or forwarding the prompt.

## FH-059 · Live ACP tool output exposes local paths and differs from replay

**Impact** · An editor sees a local session path and loses command output.

Set `tool_output_max_chars` to 4 and run `printf helloFromTest`. Freehand
sent the clipped model preview with an absolute log path in the live tool
update. Reload returned the full string. Coder [uses the same editor
limit](tests/cli/acp.rs) for live updates and replay.

## FH-060 · Switching to Chat Completions loses tool images

**Impact** · The next model can receive a chart label without its image.

Convert two Responses calls to Chat Completions. Return text and an
`input_image` data URI for the first and text for the second. Freehand's
`runtime/providers.py` retained only the two text results. Its Chat
request builder also dropped embedded tool images on a non-Mistral route.
Coder [preserves the images](tests/cli/options.rs) after the tool results.

## FH-061 · Conversion splits a parallel tool exchange

**Impact** · A provider can see an intervening message before all calls
have results.

Convert a Messages assistant turn containing tool use A, text and tool
use B, followed by both results, to Chat Completions. Freehand emitted
two assistant messages before the results. An image in result A also put
a user message before result B. Coder [groups calls and keeps the results
together](tests/cli/options.rs) across conversion and resume.

## FH-062 · Throttling can trigger context compaction

**Impact** · A rate limit can cause an extra summary request and replace
conversation history.

Set the compaction threshold to 500,000 tokens. Return HTTP 400 with
`rate_limit_exceeded: maximum context window exceeded` on a short turn.
Freehand requested a summary and retried the turn after it succeeded.
With `rate limit: maximum context window exceeded` the overflow helper
returned false but the agent reported a full context. Coder [preserves
the provider error and history](tests/cli/compaction.rs) in both cases.

## FH-063 · Changing an Azure deployment can preserve the old model

**Impact** · A newly opened session can send prompts to the prior deployment.

Run `login azure --resource demo --deployment old --default`, then repeat
with `--deployment new`. Freehand confirmed activation but kept `old` in
the profile. Coder [updates an explicit deployment](tests/cli/setup.rs)
while retaining other preferences and existing sessions.

## FH-064 · A direct service login can leave a regional endpoint active

**Impact** · A successful login can leave the user without a usable connection.

Configure the Anthropic provider with the Bedrock endpoint for
`eu-west-1` and `AWS_BEARER_TOKEN_BEDROCK` in a home with no credentials.
After `login anthropic`, Freehand kept the Bedrock address. Coder [distinguishes
the endpoint and credential](tests/cli/setup.rs) when selecting the first
usable connection.

## FH-065 · Regional services can pass the credential check without a key

**Impact** · Setup can proceed even though a preset needs credentials.

Run `session.credentials_problem` in an empty home with the standard
addresses and key names for Azure, Azure Claude, Bedrock or Bedrock OpenAI.
Freehand reported no problem for all four configurations. Coder
[opens setup](tests/cli/setup.rs) for these missing keys. The tests also
check that an anonymous custom server with a similar path still works.

## FH-066 · Invalid Azure inputs can be saved with a key

**Impact** · Login can persist an unusable address or a multiline deployment.

In separate homes use a resource of 64 ASCII letters and a deployment
containing a newline between `green` and `blue`. Freehand wrote both
authentication and configuration files in both cases. Coder [rejects these
inputs before storing the key](tests/cli/setup.rs).

## FH-067 · Skill argument substitution can change a filename

**Impact** · A manual request can direct the agent to the wrong file.

Register a skill named `user` under `arg-$ARGUMENTS/SKILL.md` and enter
`/user 123`. Freehand sent the path `arg-123/SKILL.md`. Coder [keeps
the literal path](tests/cli/skill_parity.rs) and supplies arguments separately.

## FH-068 · Trace edits lose repeated occurrences

**Impact** · The trace can say an edit removed or added nothing.

Call `Trace.edit` on two identical messages reduced to one, then on one
copy expanded to two. Freehand reported no additions or removals for either
edit. Coder [matches each occurrence once](tests/cli/trace_listing.rs),
including edits between calls in the same turn.

## FH-069 · A damaged Claude cache block crashes trace verification

**Impact** · A damaged request can prevent a useful verification report.

For a request with `cache_points=[0]`, replace the marked item's blob
value with a string. Freehand's `Reader.check` raised a `TypeError`
while restoring the cache marker. Coder [reports failed request IDs](tests/cli/trace_listing.rs)
and refuses to export a damaged request.

## FH-070 · Repeated cumulative snapshots inflate call counts

**Impact** · An unchanged snapshot counts as another call.

Record Codex cumulative input and output of (20, 2), repeat the snapshot
under a different model and finish at (30, 3). Freehand counted three calls.
Coder [counts two increments](tests/cli/stats_parity.rs), keeping the model
that produced each. A counter reset still marks the result partial.

## FH-071 · Later usage for the same Claude message is discarded

**Impact** · An early streaming record can understate the final output.

Write three Claude Code assistant records with the same request and
message IDs, 20 input tokens and successively 1, 7 and 7 output tokens.
Freehand counted one output token. Coder [retains the last complete
record](tests/cli/stats_parity.rs) and reports one call with seven output tokens.

## FH-072 · A missing attachment shifts later images to earlier messages

**Impact** · An editor can show a screenshot beside the wrong question.

Create three legacy journal messages with one image each. Keep only
`0001.png` and `0003.png`. Freehand's ACP session load displayed image 3
after message 2. Coder [reserves the original positions](tests/cli/image_parity.rs),
including those of rewound messages. A missing or ambiguous legacy number
displays no image.

## FH-073 · A substituted images directory can redirect an upload

**Impact** · A session can write an attachment outside its folder.

In a temporary home, replace a test session's `images` directory with a
symbolic link to an empty sibling folder. A Freehand ACP image prompt
created `0001.png` in that sibling and proceeded to the local model.
Coder [rejects the directory](tests/cli/image_parity.rs) before recording
the prompt or sending it. Forking also rejects the substituted folder.

## FH-074 · Command summaries can confuse arguments with file writes

**Impact** · The collapsed summary can describe a command that modifies
files as a read, or a search for literal text as a modification.

Freehand's `command_kind` classified `grep 'a>b' data` and `cat tee` as
general commands, but classified `cat data 1>out`, `cat out &>copy` and
`cat a 2>errors` as reads. Coder [distinguishes these forms](tests/cli/terminal.rs).
The classification only affects display.

## FH-075 · A suggestion request can be sent twice

**Impact** · A background suggestion can make a second request despite
both retry limits being set to zero.

Have a Chat Completions fixture reject `stream_options` with HTTP 400.
Freehand's `Suggestions.request` attempted two POSTs, first with
`include_usage` and then without it. Coder [omits this optional field
on previews](tests/cli/summaries.rs). Normal model calls retain it.

## FH-076 · Empty Vim deletions can duplicate text

**Impact** · A no-op or failed character search can silently change the draft.

With the Freehand Vim editor in navigation mode and the draft `abc abc abc`,
enter `0d0`. Repeat from the original draft with `0df!`. In both cases
the buffer became `abc abc abc abc abc`. Coder [leaves the draft
unchanged](src/terminal/tests.rs) when the range is empty or the target
is absent.

## FH-077 · A filtered shell can reload excluded variables at startup

**Impact** · A command can receive values the user asked the shell policy to remove.

Give Freehand's `runtime/shellenv.py` a synthetic environment containing
`EXAMPLE_TOKEN` and a `BASH_ENV` file that exports `EXAMPLE_TOKEN=restored`.
With `ignore_default_excludes` false, the filtered map omits the token but
keeps the startup file. Bash with `--noprofile -lc` still printed `restored`.
Coder [drops inherited startup files](tests/cli/hook_parity.rs) under a policy
and honors a deliberate `set.BASH_ENV` override.

## FH-078 · An overflowing Bash timeout raises an exception

**Impact** · An invalid tool argument bypasses the normal validation response.

Call Freehand's `Agent.tool_bash` with a stub process launcher and the string
`1e9999` as `timeout_s`. Converting infinity to an integer raised
`OverflowError`. Coder [checks finiteness](src/shell.rs) before conversion
and reports a validation error without running a command.

## FH-079 · Invisible text can end a turn or suppress reminders

**Impact** · A user can get an empty answer and no explanation.

Return ANSI color escapes around a space, or U+200B followed by U+FEFF,
then a visible reply. Freehand's `Agent.submit("hello")` returned
`replied` after the first response. Passing the same text to
`Reminder.observe` on the fourth of five silent tool responses also
suppressed the next reminder. Coder [checks visibility](src/progress.rs)
and [tests all three APIs and a terminal](tests/cli/progress.rs).

## FH-080 · Malformed transcript items prevent restart

**Impact** · One malformed entry can make an otherwise recoverable session unusable.

Start a Freehand agent, save history, replace the transcript with
`{"items":[null]}` and start again. Loading raised `AttributeError`
on the null entry. Coder [recovers from the last accepted snapshot](tests/cli/task_start.rs)
when one is available.

## FH-081 · Restart loses a pending image edit

**Impact** · An unaccepted edit can lose its rollback state and context estimate.

Replace the saved history with a valid image edit between runs. After
`Agent.start()` and `load_transcript_if_edited()`, Freehand reported no
pending edit, zero edits and no estimate. Coder [records the change](src/session.rs)
and [tests consecutive edits across restarts](tests/cli/task_start.rs).

## FH-082 · Image recovery misses tool output

**Impact** · A rejected image can remain in the next request.

Pass a Responses `function_call_output` with an `output` array containing
an `input_image` data URL to Freehand's `strip_image_parts`. It reported
zero removals although `text_size` counted one image. Coder
[removes the rejected image and preserves the tool text](tests/cli/task_start.rs).

## FH-083 · A missing final Harbor report leaves stale usage

**Impact** · A progress sample can become the reported trial total.

Poll Freehand's Harbor adapter with a sample of 100 input, 2 cached and
8 output tokens at $0.50. A failed final metadata read left those amounts
in the context. A malformed report with 4 input tokens, 9 cached tokens
and boolean `true` for output then published 4, 9 and 1. Coder
[clears old samples and validates all three counts together](tests/harbor_adapter.py).
A valid charge remains independently reportable.

## FH-084 · Chat alternatives share one stream accumulator

**Impact** · Text, reasoning and tool calls from different alternatives can be combined.

Feed `providers.Chat.read_stream` a chunk with choice 1 containing
`alternate ` followed by choice 0 containing `primary`. Freehand returned
`alternate primary`. Coder [selects choice zero](src/chat/choice.rs)
before accepting deltas or dispatching tools. [Process tests](tests/cli/limits.rs)
cover alternative commands, refusal flags, text, history and request usage.

## FH-085 · Sparse reasoning details corrupt earlier signatures

**Impact** · A gateway can receive corrupted reasoning data on the next tool turn.

Send encrypted fragments with index/data pairs 7/ab, 0/12, 7/cd and 0/34.
Freehand's `_merge_stream_list` returned 0/ab1234 and 7/cd. Coder
[groups by the declared index and type](src/stream.rs), preserving the
first encounter order, and sends 7/abcd and 0/1234.

## FH-086 · A completed tool item can erase a refusal

**Impact** · An explicitly declined response can still present a runnable tool call.

Send a Responses `response.refusal.done` event, a completed function call,
then a final envelope with a refusal in an assistant message. Freehand's
`providers.read_stream` returned the function call alone with status
`completed`. Coder [retains the refusal](tests/cli/limits.rs), accounts
for usage and discards tool calls without writing the refused text into history.

## FH-087 · A lookalike host gets provider-specific reasoning history

**Impact** · Reasoning content can be sent to an unrelated service, or omitted
when a provider needs it.

Use `Chat.body` with model `hosted-reasoner`, high effort and a prior
assistant message containing reasoning. Freehand applied DeepSeek reasoning
and replay to `notdeepseek.com`, and OpenRouter behavior to
`openrouter.ai.example`. It missed DeepSeek at `api.deepseek.com.`.
Coder [matches domain boundaries and handles a final DNS dot](src/agent/conformance.rs).

## FH-088 · MCP timeout omits a blocked request write

**Impact** · A server that stops reading can block a call and subsequent
requests to the same worker.

Start a stdio fixture that answers initialization, reads the initialized
notification and then sleeps for 1.5 seconds. With a 0.2 second timeout and
a 2 MB argument, Freehand's `Client.call` returned only after the worker
exited, 1.507 seconds later. Coder [bounds writes](src/mcp/input.rs)
and [checks fresh workers in direct and persistent modes](tests/cli/mcp.rs).

## FH-089 · A redirected snapshot lock permits cleanup

**Impact** · Undo can clear the index lock without owning the intended file lock.

After checkpointing a new file, replace the private `freehand.lock` with
a symlink to a missing test path and place a marker in `index.lock`.
Freehand's `Snapshots.undo(require_end=True)` created the link target,
removed the marker and deleted the file. Coder [checks the opened lock
before cleanup](tests/cli/snapshots.rs) and refuses links and special files.

## FH-090 · Undo can delete the sole copy of an aliased filename

**Impact** · A case-only rename can lose the file on a case-insensitive volume.

On macOS, checkpoint `É.txt`, rename through a temporary name to `é.txt`,
add another file and finish the checkpoint. Freehand's private index
contained both spellings. Undo left an empty directory. The same loss
occurred with composed and decomposed spellings of `é.txt` after setting
`core.precomposeunicode=false` on the private repository. The case probe
also returned false for `ıFoo.txt` on this volume. Coder [probes an ASCII
letter and rejects ambiguous restores](src/snapshots/guard.rs) before
changing any files.

## FH-091 · Slash commands fail on multiline arguments

**Impact** · The editor recognizes a command that the runtime cannot expand.

Create an `inspect.md` command and pass `/inspect` followed by a tab or
newline and `now` to Freehand's `usercommands.expand`. Both returned
`None`, while a space worked. Coder [splits on whitespace](src/skills.rs).

## FH-092 · A template can select local images the user never entered

**Impact** · A slash command can attach an unrelated private image.

Create a local `reference.png` and a command template containing
`Check $ARGUMENTS against reference.png`. Freehand selected the local
file when composing `/inspect now`. Coder [selects images from the
original arguments](tests/cli/skill_parity.rs), preserving the bytes
captured when a screenshot was dropped.

## FH-093 · Forking a personal session carries stale project consent

**Impact** · A session with no project can retain a contradictory permission.

Create an interactive Freehand session with `project=None`, set
`project_instructions` to true in its config and fork it. The fork kept
both the null project and the stale true flag. Coder [keeps the personal
scope on resume, fork and new chat](tests/cli/skill_parity.rs). Older
sessions without the project field continue to use their working folder.

## FH-094 · A subcommand silently replaces a print task

**Impact** · A script can run a management command when it expects a model reply.

In an empty temporary home, `freehand --json -p hello sessions list`
returned plain text saying there were no sessions and exited successfully.
Coder had the same behavior. With Coder's `trust` command, the same
combination even changed the project setting. Coder now [rejects mixed
launch modes](tests/cli/invocation.rs) before touching the home or contacting
a provider.

## FH-095 · An invalid sessions directory can cause trace deletion

**Impact** · Cleanup can delete the only copy of a model request log.

In a temporary Freehand home, create a regular file named `sessions` and
a fixture under `trace/saved/events`. Running `freehand gc` reported the
trace as orphaned and removed it. Coder [stops cleanup](tests/cli/maintenance.rs)
if it cannot establish the state of the sessions or trash directories.

## FH-096 · A connection check can execute a different command

**Impact** · The diagnostic can run a model-selected shell command outside
the advertised probe and report success.

A local provider replied to `freehand check --api-base URL --model local`
with a tool call for `printf freehand-check-other-command`. The next request
contained that output and Freehand reported that all checks passed.
Coder [allows only the fixed probe](tests/cli/runtime.rs) inside the
temporary check directory.

## FH-097 · A catalog alias replaces an exact model's price

**Impact** · Cost estimates depend on catalog order and can materially
understate spending.

Sync `demo` at $10 per million input and output tokens, followed by
`team/demo` at $1 and $2. Freehand kept the exact context size but
assigned the alias name and rates to `demo`. Reversing the order restored
the correct rates. Coder [gives exact IDs priority](tests/cli/catalog.rs)
and checks the resulting charge after a real inference request to a fixture.

## FH-098 · Catalog conflicts leave stale input capabilities

**Impact** · The model picker can continue advertising image support after
a refresh finds no agreement between providers.

Sync a provider advertising image input for `demo`, then add a second
provider advertising only audio for the same ID. Freehand computed an
empty intersection but retained image input in the saved cache. Coder
[clears conflicting metadata](src/catalog/capabilities.rs) while preserving
fields absent from a later partial discovery row.

## FH-099 · Model discovery discards additional Anthropic pages

**Impact** · Some available models never appear in the picker.

A loopback Anthropic endpoint returned `has_more: true` and a `last_id`
cursor. Freehand fetched only the initial 1,000-row page. Coder
[follows explicit cursors](src/catalog/discovery.rs) on the original
endpoint within a single time limit. A malformed or repeated cursor
fails the discovery without publishing partial results.

## FH-100 · A tool result can escape its Markdown fence

**Impact** · Tool output can become a heading and the next answer can
disappear into a code block.

Return a line of four backticks between `body` and `# literal output`
from a shell command. Parsing Freehand's Markdown export showed the
literal output as a heading and the next answer and usage footer as code.
Coder [chooses a fence longer than the enclosed runs](tests/cli/listing.rs)
and preserves the original tool text.

## FH-101 · Terminal disconnect raises an error during shutdown

**Impact** · Closing a terminal during the first request can produce an
abnormal exit and leave an incomplete session.

Open an isolated PTY without shell-delivered SIGHUP. Send `hey` and close
the master while a loopback server holds the first request. Freehand
exited 120 after a write to the closed terminal failed in `ui.py`.
Coder previously exited 101 in full-screen mode. The [terminal tests](tests/cli/terminal.rs)
exercise cancellation and immediate resume, editor shutdown and ordinary
pipe EOF separately.

## FH-102 · A misspelled allowlist restores full shell inheritance

**Impact** · A command can receive environment variables the user meant to omit.

Pass a single synthetic `EXAMPLE_TOKEN` to `runtime.shellenv.filter_env`
with `{"include-only":["PATH"]}` or `{"inherit":null}`. Both returned
the token. Coder [rejects unknown fields and invalid filter values](tests/cli/hook_parity.rs)
before starting a command or its preflight hooks.

## FH-103 · Invalid hook settings can silently disable a blocking rule

**Impact** · A user can believe that every Bash command requires a check
when the check never runs.

Use `{"hooks":{"pre-bash":"exit 7"}}` or `{"hooks":["exit 7"]}`.
Freehand's `hooks.configured("pre_bash")` returned an empty list.
With `pre_bash` set to a list containing a valid command and a Boolean,
only the valid command remained. Coder [validates the entire blocking
list](src/hooks/plan.rs) before launching its first command. Observers
continue past invalid entries.

## FH-104 · Git index flags can hide edits during worktree removal

**Impact** · A clean status can conceal local edits that removal deletes.

In a linked checkout, mark a tracked file with `git update-index
--assume-unchanged -- file` or `--skip-worktree`, then replace its contents.
The workbench's `git worktree remove -- PATH` command returned success and
discarded the edit with Git 2.54. Coder [checks against a temporary
index](src/git.rs) before merge or removal without changing index flags.

## FH-105 · A redirected worktree directory changes where Git writes

**Impact** · New linked checkouts can appear outside the configured home.

Make `worktrees` in the configured home a symlink to another temporary directory.
Freehand's `gitflow.new_worktree` followed the link and created a checkout
there. Coder [refuses redirected storage and removal by a symlink
alias](tests/cli/git_parity.rs).

## FH-106 · Image conversion can lose detail or the whole message

**Impact** · Switching gateways can silently change how an image is
interpreted, or leave a user message empty.

Convert an inline Responses image with `detail=high` to Chat, or a Chat
image with `detail=low` to Responses. Freehand's `providers.convert` lost
the detail in both directions. A missing URL could leave empty content.
`Anthropic.materialize_images` left foreign wrappers inside tool results.
Coder [retains supported detail](src/conversion.rs), converts compatible
wrappers and emits a text explanation for missing images.

## FH-107 · Image requests can include a local filename

**Impact** · A provider can receive a private path unrelated to the image bytes.

Give an inline Anthropic image or a native Chat image an extra `path`
field. Both `Anthropic.params` and `Chat.normalize_parts` retained the path.
`Responses.body` also sent it alongside a file ID and sent a local
`file://` address verbatim. Freehand's own image recovery fixture expects
that address to reach its server. Coder [checks the request separately
from the saved transcript](tests/cli/runtime.rs). The [standalone
cases](tests/private_images.py) also verify that a later inline image works.

## FH-108 · Auto theme treats bright xterm grays as dark

**Impact** · Fallback colors can be difficult to read on a light background.

With no background reply, set `style._asked[:] = [None]` and try
`COLORFGBG=15;231`, `15;244` and `15;255`. Freehand's
`style.detect("auto")` chose dark for all three. Coder [distinguishes
dark and light grays](src/terminal/theme.rs) and tests appearance changes
while a draft is active.

## FH-109 · A retry can cross accounts or reuse a removed key

**Impact** · A request may go out under credentials the user has changed.

Switch ChatGPT accounts between the first read and the locked read in
`Store.access_token(force_refresh=True)`. The second account was refreshed
and used for the retry. In a separate `Agent.call_model` run, deleting
the saved API key after a 503 still let the next request use that key.
Coder checks [account identity](src/auth.rs) and [retry credentials](src/transport.rs).
[Loopback tests](tests/cli/setup.rs) change the store during a call.

## FH-110 · Issuer changes and reduced grants leave stale login state

**Impact** · An old grant can reach another issuer or authorize a request
after the plan scope was removed.

With a stored issuer and a different `FREEHAND_AUTH_BASE`, Freehand
returned a cached token, used the old client and hint for login and passed
the old refresh token to a mocked endpoint on the new base. A refresh
returning only `openid profile` supplied an access token despite
`has_login` returning false. An empty scope retained the old plan grant.
Coder [checks the known issuer](src/auth.rs) and distinguishes an omitted
refresh scope from an explicit reduction in [token processing](src/oauth.rs).

## FH-111 · Different MCP names can share one process

**Impact** · Private mutable tool state can cross server registrations.

Register the same counter under `persistent-server-000001` and
`persistent-server-000002`. Calls returned the same PID and counts 1 and 2.
On a case-insensitive volume, `Counter` and `counter` also collided.
Coder [preserves the full name in the socket identity](src/mcp/persistent.rs)
when shortening or folding could lose information.

## FH-112 · MCP startup and streaming can outlast the requested timeout

**Impact** · A slow server can delay the next invocation.

Delay initialization by four seconds. A call with `--timeout 0.2` timed
out but left a worker behind. The next call with `--timeout 0.3` spent
1.907 seconds waiting and reused it. An HTTP stream with 14 comments
50 milliseconds apart also returned success after a 200 millisecond limit.
Coder [tests the deadlines](tests/cli/mcp.rs) across initialization and reads.

## FH-113 · Automatic titles can expose expanded commands

**Impact** · An extra model request can contain template text and credentials.

Submit `/audit exports --token PRIVATE-KEY` with a private command template.
After a successful local reply, `session.auto_title` sent the expansion
and test key in a second request with Bash available. Coder uses
[bounded text without tools](src/hints.rs) and [tests literal commands and
common credential arguments](tests/cli/runtime.rs). Arbitrary secrets in
prose can still reach a model.

## FH-114 · Terminal clipping splits displayed characters

**Impact** · Mouse selections and clipped text can lose parts of a character.

In `tui.cells`, clipping `中文` from column 1 returned only `文`.
Selecting the first cell of a decomposed accented e dropped its mark.
Selecting the first two cells of `👩‍💻X` returned only `👩`.
Coder uses [grapheme boundaries](src/terminal/selection.rs) for selection.

## FH-115 · Nested error fields can change the retry decision

**Impact** · The runner can repeat a terminal request or miss a permitted retry.

Return a successful HTTP status with a top-level `quota_exceeded` and
nested error message with zero delay, or with the quota code under
`response.failed` → `response.error`. Both produced two requests.
Conversely, JSON overload with a `Retry-After` header and streamed
overload with string delay advice both stopped after one request despite
available budget. Coder [collects evidence across layers](src/transport/failure.rs)
and [checks the decision against Lean](verification/Coder/Faults.lean).

## FH-116 · An editor binding can select another session’s tools

**Impact** · One session can reach another editor’s private MCP server.

In two isolated sessions, replace B's `.state/acp-mcp.json` with a symlink
or hard link to A's live marker. Running `mcp tools host --json` with B as
`FREEHAND_SESSION` returned A's private tool. A named pipe in that position
stalled `mcp list`. Coder [requires a single regular file](src/mcp/editor/binding.rs)
and [tests dispatch and editor reload](tests/cli/acp.rs).

## FH-117 · Session replay follows a journal outside the selected directory

**Impact** · An editor can receive unrelated conversation history.

Link `log/journal.jsonl` to a synthetic journal with the assistant text
`foreign history`. Freehand's ACP `session/load` succeeded and emitted that
message. Coder [opens each path component without following links](src/history/files.rs).
[Task and fork tests](tests/cli/history/links.rs) also exercise missing
legacy logs, linked prompts, named pipes and a journal with two hard links.

## FH-118 · Transpose can split one displayed character

**Impact** · Ctrl+T changes the contents of a draft.

In a pseudo-terminal, enter `A👩‍💻`, transpose and submit. The model received
`A👩💻` followed by a zero-width joiner. With `A`, `e` and a combining acute
accent, the accent moved to the A. Coder [transposes complete graphemes and
folded pastes](src/terminal/editing.rs).

## FH-119 · A skipped large file can displace a different snapshot entry

**Impact** · Undo can leave an edited file behind or restore an oversized file.

Start with an ordinary file named `library` and a 1,048,577-byte file named
`library` followed by a newline and `notes`. Freehand wrote two exclusion
lines, dropped the ordinary file and staged the large file. After shrinking
the latter and editing the former, undo restored the large file and missed
the ordinary file. A project rule `!large` also overrode the size exclusion.
Coder [persists the literal paths with NUL delimiters](src/snapshots/guard.rs)
and [checks restore after shrinking](tests/cli/snapshots.rs).

## FH-120 · Merging a worktree can overwrite an ignored file

**Impact** · A successful merge can discard local data.

On a case-insensitive macOS volume, set the main checkout's local exclude
pattern to `*`, disable Git's case and composition options, and commit
`Σ` in a task worktree. Create an ignored `ς` with personal contents in the
main checkout. Freehand's `gitflow.merge_back` replaced the personal bytes.
The same loss occurred with identical names. Coder [checks path collisions](src/git/overlap.rs)
and [tests Unicode aliases](tests/cli/git_parity.rs).

## FH-121 · Regional setup can accept an invalid region or lose a deployment

**Impact** · A saved profile can fail its own connectivity check.

A 64-byte region made from `us-`, 59 lowercase a characters and `-1`
was accepted by `login bedrock-openai` and won over a valid fallback
region. Separately, after `login azure --resource demo --deployment my-deploy`,
`check azure` required an address and an explicit matching address still
selected a default model. Coder [checks regional settings](src/config.rs)
and [tests the selected deployment and override behavior](tests/cli/setup.rs).

## FH-122 · Remote sign-in can advertise the wrong callback port

**Impact** · Following the SSH instructions can leave the login waiting.

In an SSH environment, run `login --no-browser --port 0` or request a port
already held by another loopback listener. Freehand printed the requested
port for forwarding in both cases. The actual redirect used another port.
Coder builds both values from the [bound address](src/oauth.rs) and
[tests the redirect with a local callback](tests/cli/oauth.rs).

## FH-123 · Imported usage can miss long-context rates

**Impact** · The same request receives two different price estimates.

In the isolated reference, `stats.estimate("gpt-6-astra", 300000, 200000, 0, 1000)`
returned $1.25. The agent charged $2.475 for the same usage. The full
input crosses the 272,000-token threshold. Coder applies the threshold
[per request](tests/cli/stats_parity.rs), including cached input.

## FH-124 · An export can include unrelated command logs and images

**Impact** · Sharing a session can reveal material from outside the session.

Set the journal's `tool_result.output` to an absolute path to a sibling
file containing `$ other` followed by a private marker on a separate line.
Freehand included the marker in both Markdown and HTML. A hard link to a
PNG at `images/0001.png` was also embedded in HTML. This extends the
linked journal example in FH-030. Coder [reads local artifacts](src/history.rs)
through the session directory and [skips linked files](tests/cli/history.rs).

## FH-125 · Markdown repeats lines of a multiline command as output

**Impact** · Readers can mistake part of a command for the program's reply.

Run `echo first` and `echo second` as successive lines of one command.
A saved log beginning with `$ echo first` and `echo second` followed by
`first` and `second` displayed `echo second` twice in Freehand Markdown
and once in HTML. Coder [removes the complete command prefix](tests/cli/history.rs)
before displaying the output.
