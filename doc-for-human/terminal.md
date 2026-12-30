# Chat in the terminal

[All guides](README.md)

Start with `coder`. Type `?` on an empty draft for keyboard help or `/` to find a command. Press Ctrl+C to interrupt work and use `/quit` to leave.

Use `/tools` between turns to [enable or disable Bash](sessions.md#remember-or-revoke-bash-access)
for the model and your own shell commands. Bash runs as you without a sandbox.

When using a [Sigil terminal agent](sigil.md#terminal-agents), `/tools`
changes only the initial open chat. The tool-free `--session-program`
profile cannot enable Bash from the menu.

After [installing the experimental Coder Scope viewer from source](coder-scope.md#install-the-viewer),
use [`/coderscope`](coder-scope.md#watch-a-terminal-chat) to open its shared
read-only window. In a local full-screen `--session-program` chat or the
initial `--terminal-program ... --allow-bash` chat, this also watches live
execution, including when you invoke it during an answer. Repeating it
reopens the window without restarting the feed. Native chats and `--scope off`
open Sessions only. The command never sends a prompt or grants Bash access.

## Work toward a goal

Set one objective for the current conversation. **Starting or resuming a goal
can make multiple paid requests.** A goal never enables Bash. For example,
in a chat with Bash already enabled:

```text
/goal Reproduce the parser failure, fix it and run the parser tests.
```

This starts work immediately. Coder continues after a progress reply until the model reports completion, a blocker
or a pause, you interrupt, or a limit is reached. The model is asked to verify
the whole objective. A completion report is not independent proof of success.
Review the results and file changes.

If Bash is enabled, the order of calls in one reply matters. A command
before an accepted stop can run. Later commands in that reply are skipped;
stopping does not undo earlier changes. If the reply exhausts a goal token
budget or lacks the usage needed to check it, Coder skips **all** Bash
commands in that reply.

If a saved connection changes after the model replies, Coder can refuse to
start the command. The reply still counts toward your goal. Check `/goal`
before resuming; reopening the chat does not retry the refused command.

| Command | Effect |
|---|---|
| `/goal` | Show the objective, status, active time and token usage locally, even during a full-screen reply. |
| `/goal pause` | Pause the run. In full-screen chat, Esc or Ctrl+C also interrupts it. |
| `/goal edit` | Open the editor (Esc cancels) or use `/goal edit NEW OBJECTIVE` in either mode. Usage and the budget stay with the goal. A paused goal stays paused. |
| `/goal resume` | Explicitly continue a paused, blocked or usage-limited goal. |
| `/goal clear` | Remove the goal, not earlier charges, chat history or file changes. |
| `/goal --budget 20000 OBJECTIVE` | Start with a positive token budget. |

In full-screen chat the line above the input shows the goal's state and the
start of its objective until you clear it:

```text
── Goal · active · Reproduce the parser failure, fix it and run the parser tests. ────
```

A narrow window shows less of the objective, then only the word `Goal`.

Type `/goal` to check progress. In this example the model reported completion
and used 27 of 100 tokens. Check the test output before trusting that report.

![Example terminal output for /goal: complete, objective Check the parser tests, 27 of 100 tokens used](screenshots/goal.png)

**Editing a completed goal restarts work and can cost money.** An inline
edit can send images named in the command. If another terminal completed
the goal, Coder may refuse your edit. At the idle prompt, check `/goal`.
In full-screen chat, widen the window until you see `Goal · complete`.
Submit again only if you intend to restart. In plain chat, send one line
at a time and wait for the result.

Replacing an unfinished goal asks for confirmation in full-screen chat. In
plain mode clear it first. Reopening a session never starts work by itself;
use `/goal resume`. A fork does not inherit an active run. A blocked run can
be retried after the obstacle is removed. The model should report `blocked`
only after the same obstacle persists through three consecutive goal turns.

In full-screen chat, `/goal pause` and `/goal clear` target the active run
shown when you press Enter. If another terminal edits that goal before
Coder can apply the command, Coder drops it instead of changing the new
objective. Check `/goal` and submit the command again if you still want it.
Wait for the result before sending another stop. `Interrupted` describes
the turn, not necessarily the saved goal. An answer can still count and
leave the goal complete or at its budget limit. Check `/goal` before retrying.

If another terminal edits the goal while yours is idle, `/goal resume` uses
the updated objective. A title change alone is fine. If the saved session ID
or working directory changed, Coder stops with `Session identity changed`
before sending your prompt. Check the session and working directory, then
reopen the intended session and inspect `/goal` before resuming.

After an interruption, check `/goal` before resuming. A saved tool result
can say “complete” even if Coder stopped before saving the goal status.
In that case the goal can reopen paused, with that reply’s usage counted.
Check the work already done before asking Coder to continue.

If a save fails, check the transcript and `/goal` before repeating work.
When the terminal takes the session lock again, a pending turn or unfinished
checkpoint makes it reload the session before accepting new work. If reload
fails, resolve the reported problem and reopen the chat. A missing tool
result does not mean a command had no effect.

If a tool fails, Coder tries to recover the saved reply before it records an
interruption or pauses the goal. If Coder asks you to reopen, fix the storage
problem and use `coder --resume ID` with the session ID. If the transcript is
missing, Coder can restore a matching backup. If it cannot verify the backup,
restore the original transcript rather than starting the command again.
If you edited the transcript during an interrupted save and Coder cannot
verify it, keep a separate copy of your edit. Restore the exact original
before reopening. Do not delete the pending reply or checkpoint.

The token budget counts new input, including cache writes, plus output.
Reported cache reads are excluded. With unknown cache reads Coder counts
all input and marks the estimate. Missing usage stops a budgeted run. The
limit is checked **after each reply**, so one reply can exceed it. A goal
that exhausted its budget needs a new goal. `--max-cost-usd` still applies
to the whole session. A native goal run has **no default step limit**: it can
keep spending until the goal ends or you stop it. Set `--budget`,
`--max-cost-usd` or `--max-turns` before leaving it unattended. `--max-turns`
covers the run, not each continuation. Sigil chats have a
[separate limit](sigil.md). A run that reaches its step limit pauses; `/goal resume` continues it
with a fresh allowance. Text waiting after a progress reply takes priority
over automatic continuation.

Use this command in native or [Sigil terminal chats](sigil.md#goals).
It is not forwarded to Google Antigravity, and `-p` is not a slash-command
interpreter.

## Read the screen

Run `coder` in a terminal for the full-screen conversation. The header shows
the version, model, connection and working directory. The input stays visible
as replies and Bash output arrive. Replies support Markdown, tables and
syntax highlighting for completed code blocks. The footer shows the
model, reasoning effort, context usage and estimated cost when space allows. Use
`coder --plain` for a line prompt. Redirecting a standard stream or
setting `TERM=dumb` also selects plain mode.

![Terminal chat with the message area above the draft and status bar](screenshots/terminal.png)

Scroll up with the mouse wheel or PgUp to read earlier lines. New output
keeps the first visible line in place. Press End or scroll back to the
bottom to follow the live reply again.

Consecutive model commands share a summary such as “Read 2 files, ran
1 shell command”. The activity line shows what is running and its last
four lines of output. Failed commands keep their status and output tail
in view. To avoid flashes, temporary activity labels and command previews
appear only after 200 ms. Once live output appears, the preview reserves
up to four rows. Between commands, the text clears immediately but the
space stays open for 200 ms so the conversation doesn't bounce. Finishing
the turn releases the space immediately.
Press Ctrl+O to expand commands, including multiline scripts and
their output, then PgUp or PgDn to scroll. Large live previews retain
the first and last 64 KiB. The saved command log holds the full output.
Collapsed failures show the exit status and any explicit timeout alongside
a shortened command. A long manual command preview shows both ends of its output.

After a turn of at least 30 seconds, Coder rings the terminal bell.
Set `"notify": "off"` in `~/.coder/config.json` to silence it. Use
`"notify": "system"` for macOS notifications. Other platforms use the
terminal bell for this setting.

See [Read the context ruler](context.md) for the color bands and the compaction marker.

## Send or withdraw a follow-up

While the model works, send a text follow-up to steer it. Press Up on an
empty draft to take back the newest queued message you typed. Up skips
shell results. A queued message stays text even if an image named in it
appears on disk before the next model call. On
interruption or failure, Coder restores unsent messages in order, separated
by blank lines, with the cursor at the end of the returned messages.
For a custom command, Coder captures the expanded prompt at submission.
Taking it back restores the command and arguments so you can edit them.

After a final answer in full-screen chat, Coder combines the messages still
waiting into one new prompt, separated by blank lines. It gets a fresh
`--max-turns` budget and its own rewind point. During a tool call or a
cutoff, queued messages go into the current turn if another step remains.
If the turn runs out of steps, the editor returns unsent messages to you.

If a turn stops while shared shell output is waiting, the editor shows
a removable `[Command output #1]` marker. Enter sends the captured output
as text in a regular message. Backspace removes the whole marker. File
paths and image markers printed by the command cannot attach images.
You can still add an image yourself alongside the marker. History recall
keeps your typed text and leaves captured command output behind.

## Interrupt a turn or exit

In full-screen chat, `/help`, `/status`, `/usage`, [`/model-info`](models.md#inspect-the-current-model), `/skills`, `/diff`, `/copy`,
`/theme`, `/thinking`, `/vim` and `/mouse` work during a turn. Usage reflects
the latest reported totals. Commands such as `/new` and messages with images
stay in the draft. Press Enter again after the turn finishes to submit them.
If your `!` or `!!` command is still running when the model finishes,
wait for the command to exit or press Esc to stop it. The editor becomes
available again when the command finishes.

Piped lines run sequentially. Ctrl+C interrupts the model request, retry
wait or Bash process group. Use `/quit` or EOF to exit.
On SIGTERM or SIGHUP the full-screen UI restores shell input modes and
stops active work. An editor that leaves echo or line editing disabled
cannot change the shell modes that Coder restores. When writing to a
terminal, print mode filters control sequences from provider replies.
Pipes receive the original reply, and parsed JSON preserves its contents.
On exit, the full-screen UI writes up to 5,000 rendered lines to terminal
scrollback. This can include command output. Unknown slash commands return
to the draft for correction when the input is empty.

`/exit` is another spelling of `/quit`. Both leave the chat. To start an
empty chat without exiting, use `/new` instead.

## Control automatic titles and suggestions

By default, after the first successful exchange in a new full-screen chat,
Coder asks the same model for a short title in the background. Set
`"session_titles": "off"` in `config.json` to keep the first line as the title.
A manual `/rename` takes priority. Enable `"next_question": true` to suggest
a follow-up after each successful exchange. Press Tab to put it in the
draft, edit it, then press Enter to send it. Esc dismisses the suggestion.

These optional requests can incur charges. They use bounded conversation
text without Bash logs, instructions, image data or tool definitions. They
use the typed words of queued follow-ups, excluding shell output and
expanded command templates. Coder masks common credential arguments in
command titles. Avoid typing secrets into prompts. Dismissing a suggestion
cancels pending generation. These requests stay out of the transcript and session
usage totals. Coder skips them
when a cost cap is active and in plain, print and ACP modes.

## Steer a live response

Interactive OpenAI Responses chats try live steering over WebSocket by
default on `api.openai.com` with GPT-6 or newer. Set `"mid_turn_steering": true`
for a compatible gateway or `false` to use HTTP. If the service doesn't
support the upgrade, Coder switches to HTTP for the rest of this run.

A spending limit (`--max-cost-usd` or `max_cost_usd`) or an active `/goal`
run disables live steering even with `true`. You can still queue follow-ups.
A message handed to the live transport can no longer be withdrawn with Up.

Steering honors `HTTPS_PROXY`, `HTTP_PROXY`, `ALL_PROXY` and `NO_PROXY`,
including lowercase spellings.
The WebSocket and HTTP model transports bypass the proxy for localhost,
loopback addresses and matching `NO_PROXY` entries. A throttled CONNECT
request honors the proxy's `Retry-After` delay before retrying the tunnel.

You can send several follow-ups before the service acknowledges the first.
Coder tracks them by submission order, so identical messages stay separate.
When a continuation starts, Coder shows the accepted messages together.
Refused messages and those still waiting at a tool call keep their order
for the next step. Until the exchange finishes, the replies and follow-ups
on screen are provisional. If a continuation breaks off before it finishes,
full-screen chat removes those entries and returns the follow-ups to the
queue in order. Output from commands you ran stays visible.

**A reply can count toward usage even if it disappears.** If Coder reads a
usage report with a completed reply and the connection drops while waiting
for an acknowledgement or during the continuation, Coder records that
usage and stops instead of retrying the request. Without a report, Coder
may [retry or switch to HTTP](scripting.md#control-retries-and-backoff).

If the connection loss ends the turn, full-screen chat shows `Stopped`.
If Esc interrupts the turn, it shows `Interrupted`. Neither undoes usage
or messages already delivered. Review any text returned to the editor
and check `/usage` before sending it again. In interactive plain mode,
returned text can start another turn automatically.

If Coder needs credentials before it can send a message, the full-screen
editor offers sign-in and restores your draft, including any dropped
images. Press Enter again when you want to send it.

## Choose a connection

Use `/mcp` to pick a configured server and inspect its tools. `/status` shows
credential sources, context size, session totals, cache hits, skills, MCP
server count and session location. It also works during a request.

Use `/login` to add credentials or `/logout` to choose a saved credential
to remove. Use `/provider` to choose a saved connection without logging in
again. Confirm [switching an existing conversation](sessions.md#switch-providers-without-starting-over)
only if the new provider should receive its history. If sign-in interrupted a
message, review the restored draft and press Enter to send it.
`/new` uses the current default and honors command-line overrides.
Choosing a different model or effort in chat replaces the corresponding
launch override for later sessions in the same process.

## Change display and input settings

Coder defaults to the dark theme. Use `/theme light` for a light terminal
or `/theme auto` to follow the terminal background. Display and input
preferences persist in `config.json`.

Auto mode checks the background at startup and follows appearance notifications
when supported. At startup, if the terminal gives no answer, Coder uses
`COLORFGBG` or defaults to dark. Switching back to `/theme auto` keeps
the current palette until a new terminal report arrives. Coder keeps delayed
appearance replies out of your prompt. If a reply ends after a color
value and you start typing after a pause, Coder keeps your draft editable.
Long picker labels wrap on narrow screens. A position indicator appears
when more choices are available. A single action taller than the available
space shows only its visible portion. Coder keeps common Chinese and
Japanese punctuation with the adjacent text when wrapping a reply.
Drag to copy text without the conversation guides, or double-click a word to copy it.
Use `/mouse off` for the terminal's own selection.
The Vim option supports basic navigation and editing. Press Esc for
normal mode and `i` to resume typing. The usual keys return with `/vim off`.
New interactive sessions request provider summaries by default. The session
keeps its `reasoning_summary` setting when resumed, including with `-p`. Set
it to `null` in the session's `config.json` to disable the request. Providers
vary in which summaries they support.

## Show or hide reasoning summaries

`/thinking` controls how Coder displays the summaries it receives. The
default `titles` shows the current step in the activity line. `full` adds
each title and its paragraphs to the conversation and replay. `off` hides
them. Completed steps read “Checked tests” and interrupted steps keep
“Checking tests”. In print mode, `-p` writes step titles to stderr and
leaves stdout for the answer. `-p --json` streams structured events.
For summaries without a bold heading, the activity line and print preview
use up to 100 characters of the first line. Full mode keeps the entire
first line, including when reopening a session.

---

[Keyboard shortcuts and slash commands](shortcuts.md) · [Attach screenshots and paste text](images.md) · [Resume, fork and export conversations](sessions.md)
