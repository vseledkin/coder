# Script a task and set limits

[All guides](README.md)

Use `coder -p` for one task, `-p -` to read from stdin, and `--json` for newline-delimited events. Treat `--allow-bash` as permission to run commands with your account.

## Run a task or manage saved conversations

`--print` (also `-p` or `--prompt`) runs one task instead of opening chat.
Use `--print -` to read the task from standard input. This can make paid
requests. To find a saved conversation without contacting a provider, run
`coder sessions list`.

Replace the sample ID with one from `coder sessions`. Run the examples individually. The removal command moves the selected conversation to trash.

```sh
printf '%s\n' 'Explain the design' | coder -p - --json
coder -c -p "Give me an example"
coder --resume 20261213-104215-abc --fork --allow-bash -p "Try a different approach"
coder sessions --all --limit 50
coder sessions export 20261213-104215-abc > conversation.md
coder sessions export 20261213-104215-abc --json > transcript.json
coder sessions export 20261213-104215-abc --html > conversation.html
coder sessions export 20261213-104215-abc -o conversation.html
coder sessions rename 20261213-104215-abc "Design discussion"
coder sessions rm 20261213-104215-abc
coder stats --days 30
```

Use a separate invocation for a management command. Combining one with
`-p`, `--continue`, `--resume`, `--fork` or worktree selection fails before
Coder opens its home. A command name is still valid as a prompt value,
for example `coder -p status`. With `--json`, print tasks and standalone
runs report startup failures as a single result event.

When a terminal disappears during a request, Coder cancels the turn
and leaves the conversation available for resume. The end of a pipe
in plain mode still lets the submitted prompt finish.

## Limit turns and spending

A fresh `-p` task defaults to 1,000 model turns. Interactive and ACP tasks
have no default cap. Use `--max-turns` to limit a task. A resumed task gets
a fresh turn budget and honors the saved limit unless overridden. In chat,
`/resume` uses the selected session's limit and `/new` resets it. An explicit
`--max-turns` applies across both commands. Bash calls default to 120 seconds
and can specify `timeout_s` from 1 through 86400. A per-call value takes
precedence over `bash_timeout_s`. Both accept numbers and numeric strings,
discard fractional seconds and check the range before launching Bash.
The loop pairs results by call ID and only executes completed tool requests.
If the provider reports an output limit, Coder saves the partial answer and
usage, adds a note explaining the cutoff, and asks for the next turn within
the same budget. A partial answer cannot replace the context during
compaction. A tool that finished before the cutoff can still run. Coder
skips incomplete calls and Claude tool blocks marked by a `max_tokens` stop.
A stream that disconnects without a final event follows the retry policy.

Session metadata counts all requested tools in `tool_calls` and executed
Bash commands in `bash_calls`. Rejected arguments and blocked commands
do not count as Bash executions. Each saved Bash log starts with the command,
followed by its output. Only the output and status go back to the model.

## Set a deadline

Use `--timeout-s 300` to bound a task's inference, backoff and Bash time.
`--max-cost-usd 1.50` checks cumulative session cost before each request.
A single response can cross the limit. Missing usage or pricing blocks the
next request when a limit is set. A new turn or resume keeps this spending
limit check. In config files, `max_cost_usd` accepts a positive number or a
numeric string. A missing or null value means unlimited. The command-line
flag takes precedence. Invalid settings stop the run. A malformed saved
cost or an assistant reply with missing cost metadata makes the total unknown.

Coder checks the total before saving a new prompt, including ACP image
attachments and `run-session --message`. A rejected prompt leaves no
user message or rewind point. The full-screen editor restores the draft.
ACP returns a JSON-RPC error. Tasks report `stopped_max_cost` at the limit
and `error` when pricing is unknown.

The deadline also covers the Vertex AI token exchange and Copilot requests. ChatGPT token rotation can finish
before cancellation takes effect.

## Control retries and backoff

A failed model request can still cost money. If an ordinary session HTTP
request fails with a recognized usage report, Coder counts the call toward
the session and any active goal. It stops instead of retrying, even if the
server sends `Retry-After`. Check `/usage` before starting another turn.
A missing report does not tell you whether the provider billed the request.

Without a report, transient HTTP and network errors retry with backoff. Explicit quota
errors such as `insufficient_quota` and `quota_exceeded` end the request
immediately, even on HTTP 429 or 503. Provider errors include the host,
status and a short service message when available. Coder filters the
request token, common credential patterns and URLs from this message.
A retry replaces the interrupted draft reply in the full-screen UI.
Plain text and streamed clients may see the repeated prefix. Coder honors
`Retry-After` seconds and dates. A heartbeat keeps a connection alive for
at most four idle intervals without progress.

`config.json` accepts `request_max_retries` (4), `stream_max_retries` (5),
`retry_budget_s` (total retry delay per request), `stream_idle_timeout_ms`
(300000), `bash_timeout_s` (120) and `max_cost_usd`. By default, a lost
network connection can restart the request cycle with increasing waits
up to 60 seconds. Set `unbounded_connection_retries` to `false` to bound
reconnection attempts. Set both retry counts to zero as well to disable
transient retries. If a [live steering](terminal.md#steer-a-live-response)
connection drops without a recognized usage report, Coder can still switch
to HTTP without waiting. Look for `WebSocket unavailable. Continuing over
HTTP with follow-ups between steps.`

New sessions inherit retry preferences. Changing the home configuration
leaves earlier sessions on their saved settings or runtime defaults.
Retry counts accept integers or their quoted decimal forms and clamp to
0–100. The wait budget accepts a finite nonnegative number of seconds or
`null` for no cap. Request and stream waits share the same budget for a
model call, including a server-advised wait before falling back to HTTP.
A wait that exactly uses the remaining time is allowed.
`unbounded_connection_retries` takes a JSON boolean. Invalid settings
stop the task before inference.

---

[Run a coding agent with Bash](agents.md) · [Resume, fork and export conversations](sessions.md) · [Token usage and cost estimates](pricing.md) · [Run a standalone task directory](task-directories.md)
