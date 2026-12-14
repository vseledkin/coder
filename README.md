# Coder

Coder is a Rust port of Microsoft's Freehand agent harness for macOS and Linux.
Run an interactive conversation or one task per invocation. The default is `gpt-6.3-astra` with
`high` reasoning on OpenAI Responses.

Run `make install` from the repository root to build and install the release
binary. Cargo installs it at `~/.cargo/bin/coder` by default. With
`~/.cargo/bin` on your `PATH`, run `coder` from any directory.

To use an OpenAI API key, run these commands from the repository root.
When `make login-openai` asks for the key, paste it and press Enter.
The terminal hides the input.

```sh
make login-openai
make status
make run-openai PROMPT="Hello"
```

For ChatGPT sign-in, use `make login`. Run `make hello` to send a short
prompt with the default credentials, or `make run PROMPT="Your question"`
to supply your own. Run `make help` for all targets.

You can also use Cargo directly.

```sh
cargo build --locked
./target/debug/coder login
./target/debug/coder status
./target/debug/coder -p "Explain Rust ownership in one paragraph."
```

## Start a conversation

```sh
make chat                      # direct questions
make chat-agent                # enable unsandboxed Bash
make sessions                  # list conversations in this directory
make continue                  # latest local conversation, tools off
make continue-agent            # latest local conversation with Bash
make resume ID=20261213-104215-abc  # substitute a unique prefix from make sessions
make stats                     # usage across sessions for the last seven days
```

Run `coder` in a terminal for the full-screen conversation. Ratatui
renders the screen and Crossterm handles terminal events and raw mode.
The UI and OpenAI chat run in Rust without Python. The input stays visible
as replies and Bash output arrive. Replies support Markdown, tables and
syntax highlighting for completed code blocks. The footer shows the
model, reasoning effort, context usage and estimated cost when space allows. Use
`coder --plain` for a line prompt. Redirecting a standard stream or
setting `TERM=dumb` also selects plain mode.

The context ruler shows how much of the model's window the last request
used. The filled line turns amber at 70% and red at 90%. The `┊` marker
shows the compaction threshold and `░` marks the reserved tokens. The
center label shows the space left before compaction, including any
earlier threshold you configured. After compaction or rewind, Coder
estimates usage until the next request. On small screens the ruler
collapses to a percentage.

While the model works, send a follow-up to steer it. Press Up on an empty
draft to take back the newest message still in the queue. On interruption
or failure, Coder restores unsent messages before your draft. Slash commands
wait until the task finishes. Piped lines run sequentially. Ctrl+C interrupts
the model request, retry wait or Bash process group. Use `/quit` or EOF to exit.
On exit, the full-screen UI writes up to 5,000 rendered lines to terminal
scrollback. This can include command output. Unknown slash commands return
to the draft for correction when the input is empty.

### Automatic titles and suggestions

By default, after the first successful exchange in a new full-screen chat,
Coder asks the same model for a short title in the background. Set
`"session_titles": "off"` in `config.json` to keep the first line as the title.
A manual `/rename` takes priority. Enable `"next_question": true` to suggest
a follow-up after each successful exchange. Press Tab to put it in the
draft, edit it, then press Enter to send it. Esc dismisses the suggestion.

These optional requests can incur charges. They use bounded conversation
text without Bash logs, instructions, image data or tool definitions. They
stay out of the transcript and session usage totals. Coder skips them
when a cost cap is active and in plain, print and ACP modes.

### Steering and keyboard shortcuts

Interactive OpenAI Responses sessions with GPT-6 or newer try live steering
over WebSocket. Set `"mid_turn_steering": true` for a compatible gateway
or `false` to use HTTP. If the handshake fails, Coder uses HTTP for the
rest of the connection. Images, messages after a queued image, and sessions
with a cost limit wait for the next step. A message handed to the live
transport can no longer be withdrawn with Up.

| Keys | Action |
|---|---|
| `/` or `@` | Suggest commands or fuzzy-match files and folders. Select with arrows, Tab to fill, Enter to accept |
| Enter, Alt+Enter or Ctrl+J | Send, or insert a newline with the latter two shortcuts |
| Up / Down, Ctrl+R | Recall or search prior messages |
| Ctrl+G, Alt+P | Edit the draft in `$VISUAL` or `$EDITOR`, or choose a model |
| Ctrl+O, Ctrl+F, PgUp / PgDn | Expand drafts and output, find text, or scroll |
| Esc, Esc twice on an empty draft | Interrupt work, or list rewind points while idle |
| Ctrl+V | Paste a PNG image reference into the draft |
| Ctrl+W, Ctrl+U, Ctrl+K | Cut a word, text before the cursor, or text after it |
| Ctrl+Y | Restore the last cut, including folded pastes |
| Ctrl+D | Delete the next character or folded block, or exit on an empty draft |

Type `?` on an empty draft for shortcut help. In Bash mode, prefix a
command with `!` to run it yourself and add its output to the next model
request. Use `!!` to keep the command and output out of model context.
Output may still be saved locally in the session's `log/outputs` folder.
A leading space sends a command as literal text. For example, ` !pwd`
goes to the model, while `!pwd` runs locally when Bash is enabled.

**Interactive chat sends existing local image files mentioned in your
message to the provider.** This includes typed or pasted prose like
`explain shot.png`, quoted filenames, shell-escaped spaces, and explicit
references like `@"my picture.jpg"`. PNG, JPEG, WebP and GIF images up to
4 MB are supported. The files are also stored in the session. Headless
`-p` and ACP text do not scan local paths. Editors can send ACP image blocks.

In full-screen chat, drop an image or a space-separated group of image paths
into the draft. The draft shows `explain @[Image #1] here`. Ctrl+O reveals the
underlying `@"…"` reference. Coder captures the bytes at drop time, including
when a message waits in the queue. Replacing or removing the file before
pressing Enter leaves the captured image intact.

For paths typed into a message or mentioned in pasted prose, Coder reads
the file at send time. You can use `@"Screen Shot.png"`, `@'Screen Shot.png'`
or `@Screen\ Shot.png`. Coder tries a literal
filename first, then checks for a regular or narrow no-break space before
AM or PM in macOS screenshot names. On Linux, Coder can use `wslpath`
to resolve absolute Windows drive and UNC paths. Multiple references
to the same resolved file attach it once per message. If the provider rejects image data, Coder replaces the image
parts in the current conversation with explanatory text and retries.
The original files stay in the session.

Ctrl+V reads a clipboard PNG. On macOS, Coder also converts TIFF using
`sips`. Linux uses wl-paste or xclip. Text pastes over 1,500 characters or
20 lines collapse into a numbered label. Ctrl+O expands them, and Ctrl+G
opens the full draft. The model receives the full text.

Up and Ctrl+R recall the current conversation, then earlier inputs from
this folder, then other folders. The history includes up to 1,000 messages
from other sessions. Alt+P opens the model picker, which shows cached or
bundled names while it requests the active provider's list in the background.

| Goal | Commands at the prompt |
|---|---|
| Manage conversations | `/sessions`, `/resume ID`, `/new`, `/fork`, `/rewind NUMBER`, `/rename TITLE`, `/export FILE` |
| Inspect or change a run | `/model NAME`, `/effort high`, `/status`, `/usage`, `/context`, `/compact` |
| Find tools and instructions | `/skills`, `/mcp [SERVER]`, `/init`, `/review` |
| Inspect files and Git | `/git`, `/git diff --staged`, `/worktree`, `/diff`, `/diff PATH`, `/diff all`, `/undo` |
| Configure the screen | `/theme auto`, `/theme light`, `/theme dark`, `/thinking titles`, `/thinking full`, `/thinking off`, `/mouse off`, `/vim on` |
| Copy a reply, the previous reply or the first code block | `/copy`, `/copy 2`, `/copy code` |

Use `coder "Explain this project"` to start a chat with an initial message.
The exit hint gives the command to resume a saved conversation.
In the `coder --resume` or `/resume` picker, press Ctrl+A to toggle all
folders, Ctrl+R to rename a session and Ctrl+D to move it to trash. Press
`y` to confirm removal. Esc cancels the action. In plain mode, `--resume`
asks for an ID or prefix.

In full-screen mode, `/context` opens the editable transcript in your editor. Plain mode lists sessions or
prints the transcript path. Use `/login` or `/logout` to choose ChatGPT,
OpenAI or Anthropic in the terminal. Enter API keys only at the hidden
key prompt. The current conversation retains its provider settings.

Display and input preferences persist in `config.json`. Auto theme uses
`COLORFGBG` and defaults to dark. Mouse capture supports wheel scrolling
and drag to copy. Use `/mouse off` for the terminal's own selection.
The Vim option supports basic navigation and editing. Press Esc for
normal mode and `i` to resume typing. The usual keys return with `/vim off`.
Reasoning summaries depend on provider support. The default `titles`
shows the current step, `full` adds summaries to the conversation, and
`off` hides them.

With the built binary on PATH you can also script a task.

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

`-c` starts a session if there is no previous task here. Resume reopens the
saved working directory and provider settings. Credentials are resolved
again. Use `--allow-bash` on each invocation that should run commands, even
on resume. Earlier messages and tool output remain in the conversation.
`--fork-session` is an alias for `--fork`. A fork gets a new ID and inherits the conversation, attachments and usage
totals. Rust stats exclude the duplicated portion of a fork's journal.
Use `/rewind` to list stored messages. `/rewind NUMBER` archives the
transcript, removes conversation turns starting at that message and puts
the original text back into the full-screen editor. Usage stays recorded.
In the full-screen UI, review the file summary first. Press `y` to restore
the conversation and its recorded file changes, `c` to rewind only the
conversation or Enter to cancel. `/rewind NUMBER chat` keeps files, including
when a conflict prevents file restoration. In plain mode, `/rewind NUMBER`
changes only the conversation. Preview with `/rewind NUMBER files` and
confirm with `/rewind NUMBER files --yes`. A file rewind can itself be
reversed with `/undo`. File checkpoints cover a whole agent task, including
follow-ups delivered while it runs.

`coder sessions export ID` writes a Markdown journal to stdout, including
model calls, tool calls, token totals, cache usage and estimated cost when
available. Use `--json` to get the editable transcript or `--html` for a
standalone page. With `-o`, the filename extension selects the format unless
you specify a flag. A long tool result keeps its first and last 30 lines.

In the full-screen UI, `/export` saves `coder-SESSION_ID.html` in the
current folder. The HTML includes inline images, messages and tool activity
without loading remote assets. Use `/export notes.md` for a Markdown journal with up to
60 lines per tool result or `/export session.json` for the current transcript.
Exports preserve existing files and fail if the destination exists.
`coder sessions rm ID` asks before moving a session to `$CODER_HOME/trash`.
Use `--yes` to skip the prompt. The trace remains on disk until cleanup.
Stats count usage events from active sessions.

### Diagnostics and maintenance

| Command | Behavior |
|---|---|
| `coder doctor` | Check local tools, authentication, permissions, proxy settings and storage offline. |
| `coder check [SERVICE]` | Contact the provider and test model listing, streaming and a tool round trip. This can incur provider charges. Only the fixed Bash probe can run, in a temporary directory. |
| `coder models --sync` | Refresh pricing, context limits and reasoning options from models.dev. Override the URL with `--catalog-url URL` or `model_catalog_url`. |
| `coder stats --by-model --days 30` | Group recorded usage by the requested model. |
| `coder trace [ID]` | List model requests, outcomes and usage. Defaults to the latest session here. |
| `coder trace [ID] --verify` | Reconstruct requests and check their SHA-256 hashes. |
| `coder trace [ID] --request 2 -o request.json` | Write the second request to a new private file. Omit `-o` to print it. |
| `coder gc --dry-run --days 30` | Preview removal of expired trash, old tool outputs, orphan traces, stale snapshots and rotated logs. Omit `--dry-run` to apply it. Orphan traces and rotated logs have no grace period. |
| `coder update` | Reinstall from the recorded local Cargo checkout, or print source build instructions. Pull source changes separately. |

Traces contain **private prompts, images, tool results and model replies**.
Coder records model request JSON before transport framing, excluding HTTP
headers, under `$CODER_HOME/trace/ID`. Each distinct input item is stored
once. These files use Coder's own format. The trace command reads calls
recorded by Coder. A rewind leaves earlier trace data intact.

The `/effort` picker uses the selected provider and model. The synced
catalog takes priority over bundled Freehand effort metadata. Changing
models selects the nearest supported level. Responses requests honor
`service_tier` from session settings. If the provider rejects encrypted
reasoning after a model switch, Coder removes those reasoning items and
retries once, preserving the visible conversation and tool results.

Set `model_options` in `config.json` to override the connection defaults for
a particular model. Switching models restores the defaults for any fields
the new model leaves unspecified. ChatGPT sign-in skips `max_output_tokens`
because the plan endpoint rejects it. For example, with a Responses API key
you can set

```json
{
  "service_tier": "default",
  "model_options": {
    "gpt-6.3-astra": {
      "service_tier": "priority",
      "reasoning_effort": "high",
      "max_output_tokens": 4096
    }
  }
}
```

You can also set `context_window` and, for Chat Completions, `request_extra`
at either level. Coder reserves `model`, `messages`, `tools` and `tool_choice`
so additional request fields cannot change the selected model, replace
history or enable tools. Auxiliary requests omit these extra fields.

For Chat Completions, Coder picks the output limit field by model and
retries once without `stream_options` if a gateway rejects that parameter.
Explicit refusals stop the turn with status `stopped_refusal`. Coder
discards tool calls from the refused response and reports `refusal` to ACP.

Coder preserves streamed tool signatures and reasoning metadata in the
local transcript. The default `"send_reasoning": "auto"` replays reasoning
for compatible providers and models such as DeepSeek, and for histories
with structured reasoning details. Set `send_reasoning` to `true` or `false`
to override automatic replay. Mistral requests use matching nine-character
IDs for tool calls and results. The saved transcript retains the original IDs.

Anthropic requests preserve signed thinking across tool calls. Coder omits
unsigned thinking from outgoing messages. If the provider rejects a thinking
signature, Coder removes the prior thinking blocks and retries once. It keeps
tool results. The default output limit is 128,000 tokens for adaptive thinking
models and 64,000 for older Claude models. Set `max_output_tokens` to override
it. Coder requests ephemeral prompt caching and marks up to three previous
request boundaries within the provider's four-breakpoint limit.

When sending an edited transcript, Coder converts compatible text and image
blocks to Chat Completions format. For Anthropic, it also reads local
`{"type":"image","path":"shot.png"}` blocks, including images inside tool
results. Relative paths use the session working directory. Files must be
regular PNG, JPEG, GIF or WebP images up to 4 MB. Unavailable files become
explanatory text. These conversions leave the original transcript intact.

## Connect an editor with ACP

Coder implements [Agent Client Protocol v1](https://agentclientprotocol.com/protocol/v1/overview)
over newline-delimited JSON-RPC on standard input and output. Sign in from
a terminal first. In your editor's custom ACP agent settings, use the absolute
path from `command -v coder` as the executable and `["acp"]` as its arguments.
For example, an editor that accepts a command and arguments can use

```json
{
  "command": "/Users/me/.cargo/bin/coder",
  "args": ["acp", "--allow-bash"]
}
```

Replace the example path. **Only use `--allow-bash` with a trusted editor,
project and MCP servers.** It permits unsandboxed commands without a
per-command prompt. Coder keeps this flag opt-in, including for ACP.
Omit it for conversation without tools. Run `coder acp --help` for provider,
endpoint, model and effort overrides.

The client initializes the connection and opens a session with an absolute
working directory and an `mcpServers` array (empty is fine). Coder supports
new and loaded sessions, history replay, text, inline images, embedded text
resources, links, streamed replies and tool updates, and cancellation.
Resource links stay as links. Each session runs one prompt at a time.
Separate projects can run concurrently. Frames are limited to 16 MiB and
prompts to eight images.

Editor-supplied stdio and Streamable HTTP MCP servers are scoped to their
session. The same connection serves successive prompts, so stateful tools
can retain their state. A second editor cannot take over a live binding.
Cancellation closes the session broker before the cancellation reply.
A later prompt can reconnect. The client resupplies its configuration on load. Coder passes connection details privately to a local
broker and saves only server names and a temporary socket address. Tool
results can contain sensitive data and enter the transcript like Bash output.

## Run an agent

`make agent` enables Bash and uses the [original Freehand prompt](src/prompt.md).
Interactive agent sessions add the reference interactive note and default to
[progress instructions](src/progress.md). Set `"progress_updates": false`
before starting a new session to disable the latter.
`make hello`, `make run`, and `make run-openai` send direct questions without
tools or automatic project instructions. Both modes save a local transcript.

```sh
make trust
make agent PROMPT="Run cargo test and summarize the results."
```

Run `make trust` once to include project instructions automatically, or
`make untrust` to exclude them. Both update the current repository's entry
in the shared Coder settings. Outside a repository they apply to the
current folder. The CLI equivalents are `coder trust`, `coder untrust`,
and `coder --allow-bash -p "Your task"`.

The first agent message includes the working environment and your personal
`$CODER_HOME/AGENTS.md`, if present. In trusted projects the agent also
loads instructions from the repository root down to the working directory.
Each directory contributes `AGENTS.md` or, if absent, `CLAUDE.md`, up to
40,000 characters per file.

Bash commands run with your permissions, without a sandbox or per-command
confirmation. Each gets a fresh shell and inherits the environment by default. Command
output goes back to the provider. Use a trusted directory and provider.
The read-only rule for `external/` appears in the Bash tool description and
[AGENTS.md](AGENTS.md). The shell has no filesystem isolation.

```text
prompt → model ── final reply ──→ stdout
           ↑  │
           │  └── Bash calls ──→ combined output and exit status
           └───────────────────────────────────┘
```

### Bash environment and lifecycle hooks

Configure filters and trusted hook commands in the user's `config.json`.
For example, this configuration filters common secret names and runs
a local policy script before Bash.

```json
{
  "shell_environment_policy": {
    "inherit": "all",
    "ignore_default_excludes": false,
    "exclude": ["PRIVATE_*"],
    "set": {"PAGER": "cat"}
  },
  "hooks": {
    "pre_bash": [{"command": "$HOME/.coder/hooks/check.sh", "timeout_s": 10}]
  }
}
```

Choose `all`, `core` or `none` for inheritance. The default exclusions
match `*KEY*`, `*SECRET*` and `*TOKEN*` when enabled. Coder applies
case-insensitive `exclude` and `include_only` patterns, then `set`.
It supplies the Coder and Freehand session and home paths to Bash.
Environment filtering reduces accidental disclosure. Commands still
have the user's permissions and shell startup files can set variables.

Hooks run via `/bin/sh` in the working directory and receive a JSON event
on stdin with `event`, `session` and `cwd`. Only user settings can define
hooks. A failing or timed-out `pre_bash` blocks execution and returns the
reason. `post_bash` receives the command, exit code and duration.
`on_session_start` and `post_turn` observe the session and turn outcome.
Observer failures do not stop a task. Hooks default to 15 seconds each,
with a supported range of 1–120 seconds.

A task has 20 model turns by default. Change this with `--max-turns`. Bash
calls default to 120 seconds and can specify `timeout_s` from 1 through 86400.
The loop pairs results by call ID and only executes completed tool requests.
Use `--timeout-s 300` to bound a task's inference, backoff and Bash time.
`--max-cost-usd 1.50` checks cumulative session cost before each request.
A single response can cross the limit. Missing usage or pricing blocks the
next request when a limit is set. Credential refresh and the optional Copilot
adapter use separate blocking calls.

Transient HTTP and network errors retry with backoff. Interrupted streams
retry from the last complete turn. Text already displayed may repeat.
`config.json` accepts `request_max_retries` (4), `stream_max_retries` (5),
`retry_budget_s` (total retry delay per request), `stream_idle_timeout_ms`
(300000), `bash_timeout_s` (120) and `max_cost_usd`. Set retry counts to zero
to disable retries.

## Context compaction

`/compact` asks the current provider for a structured summary of older
messages. **Summary requests consume tokens and can incur cost.** They use
the same credentials, cancellation and cost checks as the main task. They
have no tools and their text stays out of the displayed answer. The meter
counts summary calls separately from conversation turns.

By default Coder attempts a summary near the model's context limit or
after an overflow. To opt into earlier compaction, add a block like this
to `$CODER_HOME/config.json` before starting a session.

```json
{
  "compaction": {
    "enabled": true,
    "threshold_tokens": 100000,
    "reserve_tokens": 16384,
    "keep_recent_tokens": 20000,
    "model_overrides": {
      "openai-responses/gpt-6.3-astra": { "keep_recent_tokens": 30000 }
    }
  }
}
```

Coder preserves recent messages verbatim, keeps tool calls paired with
results and includes any prior summary in the next summary request.
A split task can require a second summary. The original is archived in
`log/outputs/compaction-*.json`. Empty summaries, tool calls, summaries
that do not shorten the conversation and stale summaries after an edit
are discarded. If no safe cut exists outside the recent token budget,
shorten the input or reduce that budget. An overflow gets one recovery
attempt before the error is returned.

## Inspect a run

Plain and headless agent modes print the transcript path and turn summaries to stderr.
With `-p` the final answer goes to stdout. Add `--json` for newline-delimited
events. Each session has a private directory. Treat transcripts, journals,
command output and snapshots as sensitive. They can contain file contents
or secrets printed during a task.

```text
$CODER_HOME/sessions/<id>/
├── prompt.md          System template rendered for this session
├── task.md            Initial environment, instructions and task
├── transcript.json    Editable provider messages and tool results
├── session.json       ID, title, directory and mode
├── config.json        Provider, model and runtime settings
├── messages.json      Message offsets, times and snapshot references
├── images/            Attached images, when present
├── .state/
│   ├── session.lock   Shared advisory lock
│   ├── meta.json      Usage, transcript SHA-256 and run status
│   └── transcript.last_good.json
├── log/               Journal, Bash output and archived contexts
└── snapshots.json     References to before and after commits
```

Rust and Python share the session layout, transcript hashes, lock and
journal. Earlier UUID-based Rust sessions are migrated when resumed.
Rust uses a temporary checkpoint during atomic file replacement and
keeps pending tool results until the batch is saved. After a hard crash
during Bash, reopen in Rust first to recover that batch. Coder checkpoints
a batch of tool calls before execution and after each result. After a crash,
resume keeps completed results and marks uncertain calls interrupted.
Check their effects before retrying. Killing the CLI abruptly can leave a
child process running. `log/journal.jsonl` records the sequence of events.

Bash receives this directory as `$CODER_SESSION`. The model can edit
`transcript.json` to shorten history, reorganize messages, or add image
content in the provider's native format. For OpenAI Responses, append an
`input_image` part with an `image_url` data URL to a user message's content.
Chat Completions uses `image_url` parts and Anthropic uses `image` blocks.
The model must support image input.

The transcript holds an `items` array. A bare array is also accepted on edit.
Edits replace earlier history while the current tool calls and results stay
paired. Invalid JSON leaves the previous context intact. If the provider
rejects an edit during validation, Coder restores the prior context and
keeps the latest tool results. The system prompt stays fixed for the run.

Each agent turn adds a usage line to the conversation. Set `"status_line": false`
in `config.json` to omit it. Context is the most recent request's input size.
Totals include earlier turns even after the model shortens its history.

## Skills and MCP

`make skills` discovers `$CODER_HOME/skills/NAME/SKILL.md`. Trusted projects
also supply `.agents/skills` and `.coder/skills` at the repository root and
current directory. Project entries override personal ones. YAML front matter
supports `name`, `description` and `disable-model-invocation: true`. Manual
skills remain available by typing `/NAME arguments`. Use agent mode so the
model can read the file. For prompt templates, put a Markdown file in
`$CODER_HOME/commands` or a trusted `.coder/commands`. Its filename
becomes a slash command, and `$ARGUMENTS` expands to the user's text.

Register a trusted MCP program or HTTP endpoint. For example, replace the
executable, URL and tool names below with your own.

```sh
coder mcp add local --persistent -- /path/to/server --stdio
coder mcp add docs --url https://example.com/mcp --header 'Authorization=Bearer ${DOCS_TOKEN}'
coder mcp tools docs
coder mcp call docs search '{"query":"rust"}' --json
coder mcp remove docs
```

`make mcp` lists configured servers. Coder stores server definitions in
`config.json` under `mcp_servers`. Use literal `${VARIABLE}` references with
`--env NAME=VALUE` or `--header NAME=VALUE` to avoid storing credentials.
By default each operation opens a fresh stdio or HTTP session. The optional
`--persistent` flag keeps a stdio program running behind a private Unix
socket until it is idle for five minutes or the server definition changes.
It inherits the launching process's working directory and environment.
Use `--timeout SECONDS` on `mcp tools` and `mcp call` to change the default
120-second response timeout. Pass `-` as the argument to `mcp call` to read
JSON from stdin. Agent mode advertises server names and uses the same CLI
through Bash.

## Git and linked worktrees

```sh
coder git status
coder git diff --staged
coder --worktree task/example --base HEAD --allow-bash
coder worktree list
```

The last two commands start an agent on a new branch and list checkout
paths. Alternatively, `coder worktree add task/example` creates a checkout
without starting a session. Linked checkouts live under
`$CODER_HOME/worktrees`. Trust applies to each checkout separately.
`coder git commit -m "message"` commits staged changes and
`coder git push` invokes Git's configured push. From a clean linked
checkout, `coder worktree merge` checks for conflicts and merges into
the branch currently checked out in the clean main checkout. From outside
the linked checkout, `coder worktree remove PATH` removes it and retains
the branch.

Agent tasks in Git repositories share a private Git store per working directory under
`$CODER_HOME/snapshots`. Older per-session stores remain readable.
Coder takes best-effort snapshots of the working
directory, including untracked, non-ignored files. Snapshots exclude
`external/`, the Coder home beneath the working directory and Git metadata.
They are disabled when running directly in your home or Coder home.
`/diff` shows the latest recorded change. `/diff all` compares the first and
last snapshots. `/undo` previews the latest change. Press `y` in full-screen
mode to reverse it, or run `/undo --yes` for explicit confirmation in scripts.
Git checks for conflicts before applying changes. Review the diff first,
since concurrent edits made during a turn may be included. Undo leaves the project index and commits alone.

## Cost estimates

Coder uses a provider-reported cost when present. Otherwise it estimates
the API equivalent from token usage and rates in `config.json` (`pricing_per_token`),
the local `models.json` cache, or the [bundled table](src/models.json), in
that order. Missing rates or incomplete usage can leave the cost unknown.
ChatGPT plan estimates do not indicate a separate API charge.

GPT-6.3 Astra Standard rates in USD per million tokens, checked December 13,
2026 against the [OpenAI model page](https://developers.openai.com/api/docs/models/gpt-6.3-astra)
and [prompt caching guide](https://developers.openai.com/api/docs/guides/prompt-caching).

| Input tokens in one request | Input | Cached read | 30 min write | 12 h write | Output |
|---|---:|---:|---:|---:|---:|
| Up to 272,000 | $8 | $0.40 | $10 | $20 | $40 |
| Above 272,000 | $16 | $0.80 | $20 | $40 | $60 |

The higher rate applies to the whole request. The meter subtracts cache
reads and writes from ordinary input and counts each write once. Other
bundled model rates come from the Freehand reference snapshot.

## Sign in

Coder stores credentials, settings and sessions in `~/.coder` for new installs.
If that directory is absent and `~/.freehand` already exists, Coder reuses
it in place. Sign-in, sign-out and settings changes then affect both CLIs.
To select a specific directory, set `CODER_HOME` before starting Coder.

```sh
export CODER_HOME="$HOME/.coder"
```

Coder accepts `FREEHAND_HOME`, `FREEHAND_AUTH_BASE` and `FREEHAND_COPILOT_PYTHON`
as fallbacks for the corresponding `CODER_*` variables. Bash commands receive
both names for the home and session directories. Trusted projects can keep
using `.freehand/skills` and `.freehand/commands`. Matching entries in `.coder`
take precedence in the same directory.

The home directory uses mode 0700. The CLI writes `auth.json`
and `host_id` atomically with mode 0600. Credentials are stored in plaintext.
`config.json` holds provider settings and connection profiles.

| Command | Behavior |
| --- | --- |
| `coder login` | Continue with ChatGPT in the browser. Reuse the issued client ID on later sign-ins. |
| `coder login --new-account` | Register another account and make it active. |
| `coder login --no-browser --port 1455` | Print the browser link and listen on IPv4 loopback. A busy port falls back to an available one. |
| `coder login openai` | Save an OpenAI key from hidden input or the first line of stdin. |
| `coder login anthropic --default` | Save an Anthropic key and select Anthropic for new tasks. |
| `coder login --key-env GATEWAY_KEY` | Save a key for a named environment variable. |
| `coder status` | Show the active account, key sources and provider, without displaying secrets. |
| `coder models` | Ask the selected provider for its visible models, when supported. |
| `coder logout` | Attempt to revoke the active ChatGPT token, clear local tokens, and retain the registration. |
| `coder logout openai` | Remove the saved key. An environment key still applies. |

ChatGPT sign-in uses a loopback callback, PKCE, state, and nonce. The CLI checks
ID token claims on the response received directly from the issuer. It refreshes
within five minutes of expiry and retries once after HTTP 401. Refreshes share
an interprocess lock. A terminal grant error clears the tokens. A transient
failure leaves them available for retry.

In automatic mode a ChatGPT plan grant takes precedence at OpenAI's Responses
endpoint unless another available key variable is named. Environment values
override saved keys of the same name. A custom endpoint gets no implicit
OpenAI or Anthropic key. Name its key explicitly with `--api-key-env`. Forcing
`--auth chatgpt` sends the plan token to the configured Responses endpoint.

```sh
coder --provider openai-chat --api-base http://127.0.0.1:8080/v1 \
  --api-key-env GATEWAY_KEY --model local-model -p "Say hello"
```

The [service catalog](src/services.json) lists the supported key presets,
regional templates and model defaults. For example, use `login azure --resource
my-resource --deployment my-deployment` or `login bedrock --region us-east-1`.
Use `--model` and `--effort` to override saved settings for one task.

## Optional providers

- Vertex AI uses Google Application Default Credentials. Build with
  `cargo build --locked --features vertex`, then use `coder login vertex
  --project my-project` or `login vertex-claude`. Google retains the credentials.
- GitHub Copilot uses the separately installed `freehand-ai[copilot]` SDK
  adapter. Set `CODER_COPILOT_PYTHON` to that environment's Python executable.
  `coder login copilot` asks for permission to store the sign-in under
  `copilot-sdk/` before starting device authorization. For noninteractive use,
  `--allow-plaintext` supplies that consent.

## Development

```sh
cargo test --locked
cargo test --locked --all-features
cargo fmt --check
cargo clippy --locked --all-targets --all-features -- -D warnings
```

The tests use temporary homes, loopback HTTP servers, simulated browser
callbacks, a test Copilot adapter, and real local Bash commands. They require
no provider accounts. The reference checkout under `external/` is read-only
and is unnecessary for building or running the port.

`make parity` is an opt-in comparison requiring the reference checkout and
Python 3. It runs a temporary copy of the Python runtime and the Rust CLI
against the same scripted Responses server. It compares the prompt, model,
effort, tool call and result, file side effect, usage, and final answer.
The comparison suite also checks alternating Rust and Python turns in one
session, lock contention, compaction prompts and retained messages, journal
replay, and sharing Git snapshots across the two implementations.

`make parity-acp` uses `uv` and Python 3.13 to run Freehand's ACP process
tests on both programs in a temporary directory. The Coder copy changes
only the executable invocations and enables Bash for the agent tests.
Python-only internal unit tests are excluded.

Ported behavior, service presets and the bundled reasoning options in
`src/efforts.json` come from Microsoft Freehand.
See [the upstream MIT license](LICENSE-Freehand) and [the pi-mono license](LICENSE-pi-mono) for compaction.
