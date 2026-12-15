# Coder

Coder is a Rust port of Microsoft's Freehand agent harness for macOS and Linux.
Run an interactive conversation or one task per invocation. The default is `gpt-6.3-astra` with
`high` reasoning on OpenAI Responses. The default home is `~/.coder`.
See [compatibility checks](PARITY.md) for the scope and the reproducible tests.

Run `make install` from the repository root to build and install the release
binary. Cargo installs it at `~/.cargo/bin/coder` by default. With
`~/.cargo/bin` on your `PATH`, run `coder` from any directory.

On a first launch without credentials, the full-screen chat offers sign-in.
Choose ChatGPT, an API key, another provider or GitHub Copilot. To reuse
a Codex sign-in or create a private one, choose **Continue with ChatGPT (codex)**. Press Esc
to skip setup and use `/login` when ready. Paste keys only into the masked
field. Coder stores saved API keys in `~/.coder/auth.json` with mode `0600`.

To use an OpenAI API key from the command line, run these commands from the repository root.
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
The plain text header shows the version, model, connection and working
directory. The UI and OpenAI chat run in Rust without Python. The input stays visible
as replies and Bash output arrive. Replies support Markdown, tables and
syntax highlighting for completed code blocks. The footer shows the
model, reasoning effort, context usage and estimated cost when space allows. Use
`coder --plain` for a line prompt. Redirecting a standard stream or
setting `TERM=dumb` also selects plain mode.

Consecutive model commands share a summary such as “Read 2 files, ran
1 shell command”. The activity line shows what is running and its last
four lines of output. Failed commands keep their status and output tail
in view. Press Ctrl+O to expand commands, including multiline scripts and
their output, then PgUp or PgDn to scroll. Large live previews retain
the first and last 64 KiB. The saved command log holds the full output.
Collapsed failures show the exit status and any explicit timeout alongside
a shortened command. A long manual command preview shows both ends of its output.

After a turn of at least 30 seconds, Coder rings the terminal bell.
Set `"notify": "off"` in `~/.coder/config.json` to silence it. Use
`"notify": "system"` for macOS notifications. Other platforms use the
terminal bell for this setting.

The context ruler shows how much of the model's window the last request
used. The filled line turns amber at 70% and red at 90%. The `┊` marker
shows the compaction threshold and `░` marks the reserved tokens. The
center label shows the space left before compaction, including any
earlier threshold you configured. After compaction or rewind, Coder
estimates usage until the next request. On small screens the ruler
collapses to a percentage.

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

In full-screen chat, `/help`, `/status`, `/usage`, `/skills`, `/diff`, `/copy`,
`/theme`, `/thinking`, `/vim` and `/mouse` work during a turn. Usage reflects
the latest reported totals. Commands such as `/new` and messages with images
stay in the draft. Press Enter again after the turn finishes to submit them.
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

### Automatic titles and suggestions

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

### Steering and keyboard shortcuts

Interactive OpenAI Responses sessions with GPT-6 or newer try live steering
over WebSocket. Set `"mid_turn_steering": true` for a compatible gateway
or `false` to use HTTP. If the handshake fails, Coder uses HTTP for the
rest of the connection. Text follow-ups in sessions with a cost limit
wait for the next step. A message handed to the live
transport can no longer be withdrawn with Up. Steering honors `HTTPS_PROXY`,
`HTTP_PROXY`, `ALL_PROXY` and `NO_PROXY`, including lowercase spellings.
The WebSocket and HTTP model transports bypass the proxy for localhost,
loopback addresses and matching `NO_PROXY` entries. A throttled CONNECT
request honors the proxy's `Retry-After` delay before retrying the tunnel.

You can send several follow-ups before the service acknowledges the first.
Coder tracks them by submission order, so identical messages stay separate.
When a continuation starts, Coder shows the accepted messages together.
Refused messages and those still waiting at a tool call keep their order
for the next step. Until the exchange finishes, the replies and follow-ups
on screen are provisional. If the continuation disconnects or you press
Escape, the full-screen terminal removes those entries and returns the
messages to the queue. Output from commands you ran stays visible. If the
turn stops, the editor restores unsent messages as you typed them.

If Coder needs credentials before it can send a message, the full-screen
editor offers sign-in and restores your draft, including any dropped
images. Press Enter again when you want to send it.

| Keys | Action |
|---|---|
| `/` or `@` | Suggest commands or fuzzy-match files and folders. Select with arrows, Tab to fill, Enter to accept |
| Enter, Alt+Enter or Ctrl+J | Send, or insert a newline with the latter two shortcuts |
| Up / Down | Move between draft lines. At the top or bottom, browse prior messages |
| Ctrl+R | Filter message history. Enter loads a draft and Esc returns to the original |
| Ctrl+G or Ctrl+X Ctrl+E | Edit the draft in `$VISUAL` or `$EDITOR`. Save and exit to review the text before sending |
| Alt+P | Choose a model while idle. The draft stays intact |
| Ctrl+O, PgUp / PgDn | Expand drafts and output, or scroll |
| Ctrl+F | Visit each match, including multiple matches on one line. Enter steps back, then `n` and `N` move between results. Esc restores the draft |
| Alt+Up / Alt+Down or Ctrl+Up / Ctrl+Down | Jump between your messages |
| Ctrl+A / Ctrl+E | Move to the beginning or end of the current line |
| Ctrl+Home / Ctrl+End | Move to the beginning or end of the draft |
| Ctrl+Left / Ctrl+Right, Alt+B / Alt+F | Move by word |
| Ctrl+B / Ctrl+T | Move back one character or swap adjacent characters. Folded pastes stay intact |
| Esc | Close the menu or interrupt a running turn |
| Esc twice while idle | Clear a draft (Up restores it), or show rewind points on an empty draft |
| Ctrl+C | Interrupt a turn, clear an idle draft, or press twice on empty input to quit |
| Ctrl+Z | Suspend Coder in a shell with job control. Run `fg` to resume |
| Ctrl+V | Paste a PNG image reference into the draft |
| Ctrl+W, Ctrl+U, Ctrl+K | Cut a word, cut to the start of this line, or cut to its end |
| Alt+Backspace / Alt+D or Ctrl+Delete | Cut to the previous or next word boundary |
| Ctrl+Y | Restore consecutive word cuts together, including folded pastes |
| Ctrl+_ or Ctrl+X Ctrl+U | Undo the last draft edit. Alt+_ redoes it |
| Ctrl+D | Delete the next character or folded block. On an empty draft, exit while idle or press twice within three seconds to stop work and quit |

With `/vim` enabled, Esc leaves insert mode. Use `j` and `k` to move
between lines, `dd`, `cc` and `yy` to delete, change or copy a line, and
`p` or `P` to put it back. A folded paste or image is one editable unit.
For example, `"adw` cuts a folded paste into register `a` and `"ap`
inserts it after the cursor. Use `u` to undo and `i` to resume typing.

Counts multiply across a Vim operator. For example, `2d3w` deletes six
words. Coder caps the combined count at 999 and limits repeated puts to
4 MiB per operation. Use `ciw` to change a word, `daw` to delete one
with surrounding space, or `diW` to delete a whitespace-delimited word.
The `f`, `F`, `t` and `T` motions search the current line. Use `gg` or
`G` to jump to the first or last line and `J` to join lines.

Type `?` on an empty draft for shortcut help. In Bash mode, prefix a
command with `!` to run it yourself and add its output to the next model
request. Use `!!` to keep the command and output out of model context.
In the full-screen terminal, both forms run immediately during a model
turn. Esc or Ctrl+C stops the foreground command and leaves the model
running. A completed `!` command shares text and exit status at the next
step. If the model finishes first, the output waits for your next message.
Filenames in this output do not attach images automatically. Manual
commands use temporary output storage. The terminal, shell environment,
hooks and files created by the command can still contain local data.
A leading space sends a command as literal text. For example, ` !pwd`
goes to the model, while `!pwd` runs locally when Bash is enabled.

**Interactive chat sends existing local image files mentioned in your
message to the provider.** This includes typed or pasted prose like
`explain shot.png`, quoted filenames, shell-escaped spaces, and explicit
references like `@"my picture.jpg"`. PNG, JPEG, WebP and GIF images up to
4 MB are supported by default. Set `image_max_bytes` in `config.json`
to change the attachment limit for new sessions. The limit also applies to
image drops and ACP prompts. Coder keeps each attachment number reserved
after a deletion or rewind. A missing image leaves a gap in replay.
If two files share a number and a legacy message supplies no filename,
Coder omits the ambiguous attachment. Headless
`-p` and ACP text do not scan local paths. Editors can send ACP image blocks.
An unquoted name can end with sentence punctuation. For example,
`explain shot.png.` attaches `shot.png`. A longer name like `shot.png.bak`
or `@shot.png?width=200` leaves that image out.

In full-screen chat, drop an image or a space-separated group of image paths
into the draft. The draft shows `explain @[Image #1] here`. Ctrl+O reveals the
underlying `@"…"` reference. Coder captures the bytes at drop time, including
when the model is busy. Replacing or removing the file before
pressing Enter leaves the captured image intact. The `@` file picker keeps
the original spelling of filenames containing quotes, backslashes, Unicode,
tabs or line breaks. It displays tabs and line breaks as `\t` and `\n`
in the menu. Tab keeps the picker open inside folders containing spaces,
quotes or a literal `@`. Slash commands rank exact and prefix matches
before substring matches. Enter fills a substring match for review and
keeps existing arguments when you edit the command name.

Some terminals deliver a drop as several bursts of ordinary keys.
For an absolute path, a space or Enter finishes the drop. You can keep
typing in the same burst. Coder waits for that boundary because a name
ending in `.png` may continue in the next read. A URL containing a local
path stays text.

After saving an interactive message, Coder shows each attached image's
name and size beneath the message. The size comes from the captured bytes,
so replacing the file after a drop cannot change it. The confirmation stays
in the live terminal and adds no text to the provider request.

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
`sips`. Linux uses wl-paste or xclip. Coder removes the temporary file
after capture and keeps the image with the draft. When you send it, the
session stores the image and its `[Image #1]` marker. Up and Ctrl+R omit
clipboard markers from submitted prompts and keep dropped file paths.
Press Down to return to a draft with its pending images.

Pastes longer than 1,500 characters or 20 lines collapse into a numbered
label. Identical pastes have separate numbers that follow each insertion
through edits, undo and queue withdrawal. Numbering restarts when you
switch conversations. Ctrl+O expands
the labels, and Ctrl+G opens the full draft. A folded block starting with
`!` or `/` goes to the model as message text. Ctrl+O preserves that choice.
To run a long command, type `!` first and then paste the command. A leading
`!!` always stays visible in private shell mode and requires Bash permission.
Short command pastes keep their usual behavior.

Up and Ctrl+R recall the current conversation, then earlier inputs from
this folder, then other folders. The history includes up to 1,000 messages
from other sessions. Alt+P opens the model picker. It picks up edits to a
saved list while the session still matches the connection profile.
With no active connection ID it also checks the legacy `connections.current`
profile. Model display names stay on one line.
Otherwise it shows cached or bundled names during discovery. The picker
and `coder models` use the gateway's shared `api_base` for discovery, even
when a Claude model uses a separate `anthropic_api_base` for inference.
Changing protocols on the same gateway reuses the list. If the service lists models and
a typed name is missing, Coder offers close matches. You can use the typed
name anyway or press Esc to keep your current model.

| Goal | Commands at the prompt |
|---|---|
| Manage conversations | `/sessions`, `/resume ID`, `/new`, `/fork`, `/rewind NUMBER`, `/rename TITLE`, `/export FILE` |
| Inspect or change a run | `/model NAME`, `/effort high`, `/status`, `/usage`, `/context`, `/compact` |
| Find tools and instructions | `/skills`, `/mcp [SERVER]`, `/init`, `/review` |
| Inspect files and Git | `/git`, `/git diff --staged`, `/worktree`, `/diff`, `/diff PATH`, `/diff all`, `/undo` |
| Configure the screen | `/theme auto`, `/theme light`, `/theme dark`, `/thinking titles`, `/thinking full`, `/thinking off`, `/mouse off`, `/vim on` |
| Copy a reply or select a code block | `/copy`, `/copy 2`, `/copy code`, `/copy code 2` |

Reply numbers count back from the latest reply. If a reply contains several
fenced code blocks, use the arrows to choose one and press Enter to copy.
Esc cancels. Over SSH or if a local clipboard program is unavailable,
Coder sends the selection to the terminal using OSC 52. Your terminal
settings determine whether it accepts clipboard writes.

Use `coder "Explain this project"` to start a chat with an initial message.
The exit hint gives the command to resume a saved conversation.
The `coder --resume` and `/resume` pickers start with interactive chats here.
Press Ctrl+A to include scripted tasks and other folders, Ctrl+R to rename
a session and Ctrl+D to move it to trash. Press `y` to confirm removal.
Esc cancels the action. A session locked by another process stays in the
picker even if you confirm removal. After a rename or export, a child
process starting in the background cannot keep the session locked.
In plain mode, `--resume` asks for an ID or prefix.

You can keep a conversation open in more than one terminal. The session
lock is released at the prompt. On your next submission, Coder picks up
the other process’s completed turns and usage totals. If a turn is still
running elsewhere, full-screen chat restores your draft so you can submit
it later. If another process removed the conversation, Coder keeps the
draft in a new session and waits for you to send it. Each process keeps
its own Bash permission.

In full-screen mode, `/context` opens the editable transcript and reports
whether it changed. Plain mode prints the transcript path. After an edit,
the ruler updates as soon as Coder loads the change. When a previous token
count is available, `/status` marks estimated context with `~` until the
provider reports usage again. Estimates never add to billed tokens. At 85%
of the context window Coder suggests trimming the transcript.

Use `/mcp` to pick a configured server and inspect its tools. `/status` shows
credential sources, context size, session totals, cache hits, skills, MCP
server count and session location. It also works during a request.

Use `/login` to add credentials or `/logout` to choose a saved credential
to remove. An empty session that lacks usable credentials can switch to
the newly configured service. Existing conversations keep their provider.
`/new` uses the current default and honors command-line overrides.
Choosing a different model or effort in chat replaces the corresponding
launch override for later sessions in the same process.

Display and input preferences persist in `config.json`. Auto theme checks
the terminal background at startup and follows appearance notifications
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

`/thinking` controls how Coder displays the summaries it receives. The
default `titles` shows the current step in the activity line. `full` adds
each title and its paragraphs to the conversation and replay. `off` hides
them. Completed steps read “Checked tests” and interrupted steps keep
“Checking tests”. In print mode, `-p` writes step titles to stderr and
leaves stdout for the answer. `-p --json` streams structured events.
For summaries without a bold heading, the activity line and print preview
use up to 100 characters of the first line. Full mode keeps the entire
first line, including when reopening a session.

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

Use a separate invocation for a management command. Combining one with
`-p`, `--continue`, `--resume`, `--fork` or worktree selection fails before
Coder opens its home. A command name is still valid as a prompt value,
for example `coder -p status`. With `--json`, print tasks and standalone
runs report startup failures as a single result event.

When a terminal disappears during a request, Coder cancels the turn
and leaves the conversation available for resume. The end of a pipe
in plain mode still lets the submitted prompt finish.

The session list and `-c` skip empty chats and include untitled conversations.
Each row includes model calls and input tokens. A question mark indicates a
missing count, and partial usage is labeled. A newline in a folder name
cannot split one entry into two.
The latest user message determines the order, so a background model call
doesn't move an older conversation to the top. You can still address an
empty session by ID. The local list and default trace use the actual working
directory. Continuation also considers linked worktrees. A damaged model
configuration need not prevent inspecting, exporting, renaming or trashing
a session. Resuming it still requires a usable configuration.
In the full-screen terminal, `-c` continues the latest
interactive chat here. Use `--resume ID` to open a scripted task in the
terminal. Both `-c -p` and `--resume -p` continue the latest local session
of either kind. With no eligible history these commands start a new session.
The local session ID selects the directory. A separate UUID in
`.state/meta.json` keeps provider requests together across resumes and
between Coder and Freehand. Forks receive a fresh UUID.
Resume reopens the saved working directory and resolves credentials again
using the saved service settings. Coder warns and ignores `--provider`,
`--api-base` and `--api-key-env` when resuming. An explicit `--auth`
override stops the resume. Use `--allow-bash` on each invocation that
should run commands, even on resume. Earlier messages and tool output
remain in the conversation.

Use `coder -c --effort low -p "Summarize the patch"` for a single low-effort
turn. On resume, `--model` and `--effort` apply for the current invocation,
including follow-up messages in the terminal. Another process can continue
the same conversation with its saved preferences. Use `/model` or `/effort`
to save a choice. A gateway change that converts the transcript to a
different API also saves the new model so the next run can read it.

In chat, `/fork` and `/branch` start a branch from the current conversation
with its saved model and effort. An empty chat stays open. After a fork,
Coder shows the new ID and the command to return to the original.
`/new` and `/clear` start with empty history and use the current defaults
plus any launch overrides.

`--fork-session` is an alias for `--fork`. A fork gets a new ID and inherits
the conversation, attachments, file snapshots and usage totals. Recovery
runs in the branch, leaving the original journal and transcript intact.
A branch keeps the full single-line title, including names longer than
80 characters. Forking it again keeps a single `(branch)` suffix.
When forking an edited transcript, Coder keeps the objects in a bare list
or in `items`. An unreadable JSON structure produces an empty branch
transcript. Rust stats exclude the duplicated portion of a fork's journal.

In full-screen chat, type `/rewind` or press Esc twice on empty input.
The picker selects the newest turn first. Type to filter, or use the arrows
and press Enter. Review the file summary and choose whether to restore
the conversation, the files or both. The initial choice is **Never mind**.
If later changes conflict with the checkpoint, you can still restore the
conversation and keep your files. A conversation rewind archives the
transcript, removes turns starting at the selected message and puts that
message back in the editor. Usage stays recorded. Follow-ups delivered
mid-turn stay with that turn. Rewinding a later batch restores the text
you typed and omits captured command output.

Use `/rewind NUMBER` to skip the picker and review that turn directly.
`/rewind NUMBER chat` keeps files. In plain mode, `/rewind NUMBER`
changes only the conversation. Preview with `/rewind NUMBER files` and
confirm with `/rewind NUMBER files --yes`. A file rewind can itself be
reversed with `/undo`. File checkpoints cover a whole agent task, including
follow-ups delivered while it runs.

For an explicit session ID, supply a nonblank prefix matching exactly one
session directory. A second match makes the prefix ambiguous even if its
metadata is damaged. Coder rejects linked session roots and lock files.
On resume and fork, Coder checks the prompt, journal, transcript, state
and log directories before loading them. Missing optional files in older
sessions are allowed. Symlinks and named pipes in those locations prevent
the session from opening. Journal appends also require a single hard link.
Use `--all` and `--limit` only for listing. Options can precede or follow
their action, so `coder sessions --yes rm ID` also moves a session to trash.

`coder sessions export ID` writes a Markdown journal to stdout, including
model calls, tool calls, token totals, cache usage and estimated cost when
available. Use `--json` to get the editable transcript or `--html` for a
standalone page. With `-o`, the filename extension selects the format unless
you specify a flag. For example, `coder sessions --html -o page.txt export ID`
writes HTML. Coder publishes the file only when the export succeeds and
never replaces an existing destination. Markdown keeps the first and last 30 lines of long tool
results. HTML keeps up to 400 lines, renders Markdown replies and embeds
saved screenshots. It never fetches remote images.

Both readable exports follow the conversation journal. They preserve earlier
turns through context compaction, omit rewound messages and keep visible
fragments of interrupted replies. For sessions without a journal, HTML falls
back to the provider transcript. JSON always returns the current transcript.

The editor, terminal and readable exports match each recorded tool result
to one command. A later command can reuse the same identifier after an
interruption without changing the earlier command's status. Coder skips
unmatched output during replay and preserves the original journal. Older
Freehand journals shortened long replies and command arguments. Coder
restores their endings from the transcript only when enough matching
records remain and they agree. A partial command is for display only.

In the full-screen UI, `/export` saves `coder-SESSION_ID.html` in the
current folder. The HTML includes inline images, messages and tool activity
without loading remote assets. Use `/export notes.md` for a Markdown journal with up to
60 lines per tool result or `/export session.json` for the current transcript.
Exports preserve existing files and fail if the destination exists.
`coder sessions rm ID` asks before moving a session to `$CODER_HOME/trash`.
Use `--yes` to skip the prompt. Coder moves the trace into the trashed
session as `.archived-trace`. The next eligible `coder gc` removes both.

`/usage` reports calls, input, cache hits, output and estimated cost for the
current session. For ChatGPT plans it also gives the usage dashboard link.
If any call lacks input or output counts, `/status`, `/usage` and session
exports show `total tokens unknown`. A provider quote can still supply the
cost. A reported zero remains visible.

`coder stats` compares active Coder sessions with local Codex and Claude Code
logs in `~/.codex/sessions` and `~/.claude/projects`. It reads these files
locally and prints aggregate usage. `--days` accepts fractions, so `--days 0.5`
selects the last 12 hours. Coder uses journal timestamps. External logs are
selected by file modification time and counted for the whole session.
For Codex, each increase in cumulative usage counts toward the model active
at that snapshot. If counters decrease, Coder keeps the latest totals and
marks them partial and unpriced. For Claude Code, it deduplicates entries by
message and request ID and counts anonymous calls individually. If several
records describe the same message, the latest complete usage wins.
Repeated identical Codex counters count once, including across model switches.
Coder labels partial counts and omits their cache percentage. This includes
saved cache reads and writes that exceed the input total. A recorded charge
remains visible. Coder applies long-context rates to individual calls and
labels API price estimates. New journals record the billing mode per call.
For older events Coder uses the session's last recorded mode. It sums recorded charges and counts unpriced
records separately. It leaves missing historical charges unpriced even
when a rate for the current model is available.

### Diagnostics and maintenance

| Command | Behavior |
|---|---|
| `coder doctor` | Check local tools, authentication, permissions, proxy settings and storage offline. |
| `coder check [SERVICE]` | Contact the provider and test model listing, streaming and a tool round trip. A ChatGPT plan check also makes two requests to test encrypted reasoning reuse. These calls can incur charges. Only the fixed Bash probe can run, in a temporary directory. |
| `coder models --sync` | Refresh pricing, context limits and reasoning options from models.dev. Override the URL with `--catalog-url URL` or `model_catalog_url`. |
| `coder stats --by-model --days 30` | Group recorded usage by the requested model. |
| `coder trace [ID]` | List model requests, outcomes and usage. Defaults to the latest session here. |
| `coder trace [ID] --verify` | Reconstruct requests and check their SHA-256 hashes. |
| `coder trace [ID] --request 2 -o request.json` | Write the second request to a new private file. Omit `-o` to print it. |
| `coder gc --dry-run --days 30` | Preview removal of expired trash, old tool outputs, orphan traces, stale snapshots and rotated logs. Omit `--dry-run` to apply it. Orphan traces and rotated logs have no grace period. |
| `coder update` | Reinstall from the recorded local Cargo checkout, or print source build instructions. Pull source changes separately. |

`coder check` accepts the model, endpoint, provider, key variable and
effort before or after `check`. An explicit value after the command takes
precedence. A ChatGPT plan check requires a successful model listing.
A custom address needs an explicit key variable to use credentials
from another connection.

Anthropic discovery follows explicit cursors for up to 16 pages of
1,000 models within five seconds. A failed page leaves the previous
cache intact. Exact catalog IDs take precedence over aliases when
selecting prices, display names and context sizes.

Cleanup stops if `sessions` or `trash` exists but is not a directory.
Cleanup skips busy sessions, trash entries and snapshot repositories.
The preview checks existing locks without creating lock files. A later
cleanup checks again because locks and files can change between runs.
Snapshots stay available when the project folder exists, including names
that end in whitespace.

Traces contain **private prompts, images, tool results and model replies**.
Coder records model request JSON before transport framing, excluding HTTP
headers, under `$CODER_HOME/trace/ID`. Each distinct input item is stored
once. Coder and Freehand share `requests.jsonl` and `blobs.jsonl`.
The trace records retries, response usage, refusals and context edits.
Edits appear between the calls they separate, including compaction and
mid-turn changes. Each occurrence of a repeated message counts separately.
Claude cache markers are restored when rebuilding the original request.
The listing shows each request number, turn, item count and number of new
items. Missing token counts appear as unknown. Verification reports every
request that failed its hash check. Coder refuses to export those requests.
An interrupted final JSON record is ignored when reading. The next writer
repairs that tail before appending, preserving a complete record even if
its final newline was missing. Coder
sanitizes provider errors before recording them. `coder trace` also reads
the older Coder `calls.jsonl` format. A rewind leaves earlier trace data intact.

`coder models` and the terminal picker cache discovered context windows,
display names and input capabilities in `models.json`. A refresh preserves
catalog pricing, reasoning levels and entries for other providers.

`/model NAME` and `/effort LEVEL` also update the defaults for new sessions
when the current session still belongs to the active connection. Resuming
an older connection leaves the active profile alone. Command-line `--model`
and `--effort` overrides apply only to the session.

For a gateway serving several APIs, set `gateway` in `config.json`. For example,

```json
{
  "model": "gw-gpt-6-astra",
  "gateway": {
    "api_base": "http://127.0.0.1:4000/v1",
    "api_key_env": "GATEWAY_KEY",
    "accounts": { "gw-": "team-a" }
  }
}
```

Names containing `claude-` use Anthropic Messages at `anthropic_api_base`
or the gateway base without its trailing `/v1`. Names containing `gemini-`
use Chat Completions. Other names use Responses. The optional `accounts`
map sends `gw-gpt-6-astra` as `gw/gpt-6-astra@team-a`. The UI and usage
records keep the configured name. For a new session, explicit `--provider`
or `--api-base` bypasses gateway routing. The runtime also accepts a top-level `accounts`
map for deployment names on a single provider. A gateway's own `accounts`
map takes priority.

Gateway sessions retain their routing settings on resume. When `/model`
or `-c --model` changes APIs, Coder converts visible messages, inline
images and tool calls with their results, omitting provider-specific
reasoning. Parallel tool results stay together. If a gateway requires
text-only tool output, Coder sends tool images after the last result.
Sessions created before gateway settings were recorded keep
their original endpoint.

The `/effort` picker uses the selected provider and model. The synced
catalog takes priority over bundled Freehand effort metadata. Changing
models keeps an available level or selects the closest positive level,
preferring the higher level on ties. Use `/effort off` where supported.
For a simple toggle, `/effort on` selects `high`. The picker uses the same
labels. A model without configurable levels leaves the setting alone.

For ordinary sessions, an explicit context window takes priority over a
cached exact model limit, a built-in window and finally the offline catalog.
Catalog sync uses the smallest valid limit reported for an ID across hosts.
An exact capability record takes priority over a short-name alias.

Responses requests honor
`service_tier` from session settings. If the provider rejects encrypted
reasoning after a model switch, Coder removes those reasoning items and
retries once, preserving the visible conversation and tool results.
Responses WebSockets can be enabled independently of HTTP streaming and
prompt caching. An unsupported upgrade falls back to HTTP with the same
service tier. Authentication and rate limits apply to the upgrade itself.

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
at either level. Coder reserves `model`, `messages`, `tools`, `tool_choice`,
`functions` and `function_call` so additional request fields cannot change
the selected model, replace history or enable tools. Compaction preserves
settings such as temperature while supplying its own summary input, tool
policy, output limit and format.

For Chat Completions, Coder picks the output limit field by model and
retries once without `stream_options` if a gateway rejects that parameter.
When a gateway supplies multiple choices, Coder takes only index zero.
It ignores other choices even when they arrive first or in separate
packets. A single choice can omit its index. Duplicate primary choices
and ambiguous indexes stop the request before tool execution.
For streamed replies, each unindexed tool call starts a separate entry.
Coder assigns missing call IDs without reusing IDs from the conversation.
Either a finish reason or an explicit `[DONE]` ends a Chat Completions
stream. A dropped connection alone never releases pending tool calls.
Explicit refusals stop the turn with status `stopped_refusal`. Coder
discards tool calls from the refused response and reports `refusal` to ACP.
A Responses stream can signal a refusal in a delta, a content part, an
output item or the final envelope. Later items cannot undo it.

Coder preserves streamed tool signatures and reasoning metadata in the
local transcript by default. Coder groups reasoning fragments by their
declared index and type, keeping the order in which each first appeared.
Provider routing recognizes a trailing dot in a DNS name and applies
model-specific effort settings to tagged IDs such as `MiniMax-M4@pool`.
Set `"keep_reasoning_items": false` to omit
reasoning from new assistant turns on Responses, Chat Completions and
Anthropic. This leaves existing history and separate request traces intact.
The default `"send_reasoning": "auto"` replays reasoning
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
request boundaries within the provider's four-breakpoint limit. On adaptive
Claude models, `reasoning_summary` requests summarized thinking.
`"parallel_tool_calls": false` disables parallel tool use on Claude and
Responses.

When sending an edited transcript, Coder converts compatible image blocks
for Responses, Chat Completions and Anthropic. It preserves supported
detail levels between Responses and Chat. It omits local fallback paths
from outgoing image blocks and replaces a local file URI with a note.
Responses file IDs still work. For Anthropic, Coder also reads explicit local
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

After cancellation the editor receives `stopReason: cancelled`. The
saved session returns to `idle` and keeps the interruption in its journal.
Google and Copilot clients stay with the open editor session across prompts.
Concurrent editor sessions use separate SDK clients.

On reload, Coder restores the messages, images, streamed summaries and
tool results that survived any rewinds. Every tool gets its own editor ID,
including calls imported from older journals. The editor receives command
output separately from the completion status. Long output keeps the first
and last 10,000 characters, independently of the model's output limit.
Full logs stay in the session. Unsupported binary resources are rejected
before Coder records the prompt.

An exact session ID wins over longer IDs with the same prefix. The saved
working directories must agree with the editor. If another client changes
the API endpoint, reload the session before sending the next prompt.

The editor holds the session's `.state/acp.lock` until disconnect, even
when it supplies no MCP servers. An editor can reopen a session after the
previous client disconnects. Coder and Freehand use the same lock when
pointed at the same home. The saved `max_turns` applies to each prompt,
with an explicit `coder --max-turns N acp` taking precedence. Reaching
that limit returns `max_turn_requests`. A new prompt gets a fresh budget.

Editor-supplied stdio and Streamable HTTP MCP servers are scoped to their
session. The same connection serves successive prompts, so stateful tools
can retain their state. An ordinary JSON-RPC tool error preserves the
connection. If an HTTP session expires, the next explicit request opens
a fresh one. Coder never silently repeats the failed tool call. A busy server rejects overlapping requests while
other servers in the same session remain available. Both CLIs can use the
same active session broker. A second editor cannot take over a live binding.
The binding file must be a regular file unique to the session. Enabling
Bash when loading a chat adds project context on the next turn.
Cancellation closes the session broker before the cancellation reply.
A later prompt can reconnect. The client resupplies its configuration on load.
Coder passes connection details privately to a local broker and saves only
server names and a temporary socket address. A removed editor server keeps
its name reserved for that session. A global server with the same name
cannot take its place. If the socket marker is missing, reconnect the ACP
client to rebuild it from the saved session and the current server list.
Coder rejects malformed bindings. Tool results can contain sensitive data
and enter the transcript like Bash output.

## Run an agent

`make agent` enables Bash and uses the [original Freehand prompt](src/prompt.md).
Interactive agent sessions add the reference interactive note and default to
[progress instructions](src/progress.md). After five silent responses, or
after a minute with at least one silent response, Coder adds a reminder
to the next model request. It sends at most three reminders until the
assistant writes a visible update or the user sends another message.
Reminders never trigger extra requests. ANSI formatting, whitespace and
zero-width characters alone count as silence. After three consecutive
empty final replies, the interactive editor reports the error and stays
open for another message. Set `"progress_updates": false` in
`config.json` before starting a new session to disable both the instructions
and reminders. Print mode defaults to off.

To customize an agent session, edit its `prompt.md` between turns.
Coder expands `{transcript_path}` and `{image_part}` for the active provider
and adds progress instructions in memory when enabled. You can change
`progress_updates` and `status_line` in the session's own `config.json`
even during a turn. The next submission picks up the changes. A broken
settings file blocks submission until repaired. The full-screen editor
keeps the draft and still accepts `/help` and `/quit`.

`make hello`, `make run`, and `make run-openai` send direct questions without
tools or automatic project instructions. Both modes save a local transcript.

```sh
make trust
make agent PROMPT="Run cargo test and summarize the results."
```

In a new folder, full-screen `coder --allow-bash` asks whether to load
project instructions and skills. The answer is saved per project. Bash
access is a separate decision made by passing `--allow-bash`.

Run `make trust` once to include project instructions automatically, or
`make untrust` to exclude them. Both update the current repository's entry
in the shared Coder settings. Outside a repository they apply to the
current folder. Folder names retain trailing spaces in the trust settings.
An invalid trust value leaves the folder undecided. Answering the prompt
or running a trust command repairs a malformed `projects` field while
preserving other settings. The CLI equivalents are `coder trust`, `coder untrust`,
and `coder --allow-bash -p "Your task"`.

A session that excluded project instructions keeps project skills and
commands out too. That choice follows the session through resume, fork
and `/new`. After granting trust, start a fresh Coder process to use the
project files. Revoking trust stops future project loads. Earlier turns
can still contain project context.

The first agent message includes the working environment and your personal
`$CODER_HOME/AGENTS.md`, if present. In trusted projects the agent also
loads instructions from the repository root down to the working directory.
Each directory contributes `AGENTS.md` or, if absent, `CLAUDE.md`, up to
40,000 characters per file.

Bash commands run with your permissions, without a sandbox or per-command
confirmation. Each gets a fresh shell and inherits the environment by default.
Coder and `coder doctor` look for an executable `bash` anywhere on the
caller's PATH, then fall back to `sh`. The tool name and `--allow-bash` grant
stay the same. On a system with only `sh`, use portable shell syntax. Command
output goes back to the provider. Use a trusted directory and provider.
The read-only rule for `external/` appears in the Bash tool description and
[AGENTS.md](AGENTS.md). The shell has no filesystem isolation.

`tool_output_max_chars` controls the amount of a Bash result sent to the
model. The default is 40,000 Unicode characters. Integer strings also work.
Numeric zero selects the default. The string `"0"` and negative limits
disable character clipping. Coder keeps the beginning
and end, reports how much it omitted and gives the file path to the full
output. For very large results, it first bounds the read to 4 MB.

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
When you supply a policy, Coder checks the field names and types before
running Bash hooks. Use `include_only` with an array of patterns. A
misspelling such as `include-only` blocks execution. Coder
uses `bash --noprofile -lc` or `sh -c` to skip login profiles and
drops inherited `BASH_ENV`. Use `set` to supply a startup file explicitly.
Without a policy, the selected shell runs with `-lc`. Commands retain the
user's permissions and can read files or set variables themselves.

Hooks run via `/bin/sh` in the working directory and receive a JSON event
on stdin with `event`, `session` and `cwd`. Only user settings can define
hooks. Coder checks the event names and the entire `pre_bash` list before
invoking its first entry. A malformed gate blocks Bash. Remove the entry
or use an empty list to disable it. A failing or timed-out `pre_bash`
stops the list, blocks execution and returns the reason. `post_bash` receives the command, exit code and duration.
`on_session_start` and `post_turn` observe the session and turn outcome.
Observer failures do not stop a task. Hooks default to 15 seconds each,
with a supported range of 1–120 seconds.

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

Transient HTTP and network errors retry with backoff. Explicit quota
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
transient retries. A failed WebSocket can still fall back to HTTP.

New sessions inherit retry preferences. Changing the home configuration
leaves earlier sessions on their saved settings or runtime defaults.
Retry counts accept integers or their quoted decimal forms and clamp to
0–100. The wait budget accepts a finite nonnegative number of seconds or
`null` for no cap. Request and stream waits share the same budget for a
model call, including a server-advised wait before falling back to HTTP.
A wait that exactly uses the remaining time is allowed.
`unbounded_connection_retries` takes a JSON boolean. Invalid settings
stop the task before inference.

## Context compaction

`/compact` asks the current provider for a structured summary of older
messages. **Summary requests consume tokens and can incur cost.** They use
the same credentials, cancellation and cost checks as the main task. They
have no tools and their text stays out of the displayed answer. The meter
counts summary calls separately from conversation turns. A completed
provider reply counts even when the model refuses or the returned content
cannot be used. A failed connection without a reply adds no model call.
Silent summaries use the configured stream idle timeout. A rate-limit
error mentioning context size does not trigger a summary. Reordering
JSON object keys preserves saved usage estimates across clients. A
changed model or changed conversation invalidates the estimate.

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
A cut cannot separate parallel calls from their results or split consecutive
assistant output items. If tool IDs are missing or overlap, or a result
has no pending call, Coder skips compaction so you can inspect the history.
A split task can require a second summary. Coder checks the session total
before each part and again before continuing the conversation. If the
limit blocks a later part, Coder retains the original messages and the
charges already incurred. A successful summary archives the original in
`log/outputs/compaction-*.json`. Empty summaries, tool calls, summaries
that do not shorten the conversation and stale summaries after an edit
are discarded. If no safe cut exists outside the recent token budget,
shorten the input or reduce that budget. An overflow gets one recovery
attempt. If the summary fails, Coder keeps the original `context_full`
diagnostic and any recorded usage. A spending limit reached during
recovery still stops the task. A successful compaction saves the new
context estimate with the transcript. Coder validates compaction settings
before saving a prompt and treats `max_output_tokens` of zero as unset.

## Inspect a run

Plain and headless agent modes print the transcript path and turn summaries to stderr.
With `-p` the final answer goes to stdout. Add `--json` for newline-delimited
events. A successful new task ends with a `result` event with status `done`,
and a successful continuation reports `replied`. Setup failures such as
missing credentials also produce a final error result after argument parsing.
Each session has a private directory. Treat transcripts, journals,
command output and snapshots as sensitive. They can contain file contents
or secrets printed during a task.

```text
$CODER_HOME/sessions/<id>/
├── prompt.md          Editable system template for this session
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
resume keeps completed results and their tool and Bash counts. Older pending
files lack these counts, so recovery retains the last committed totals.
Coder marks uncertain calls interrupted, including an error flag in
Anthropic Messages. Check their effects before retrying. Killing the CLI abruptly can leave a
child process running. `log/journal.jsonl` records the sequence of events.

When a saved or edited transcript contains an unanswered tool call, Coder
inserts an interruption result and a note with the number of repairs.
A result can satisfy only one earlier call in the same exchange, even if
a later prompt reuses an ID. Coder never runs a command to reconstruct
a missing result. If a live response repeats a tool ID within the current
turn, Coder rejects the batch before dispatch and records the reply's usage.

Bash receives this directory as `$CODER_SESSION`. The model can edit
`transcript.json` to shorten history, reorganize messages, or add image
content in the provider's native format. For OpenAI Responses, append an
`input_image` part with an `image_url` data URL to a user message's content.
Chat Completions uses `image_url` parts and Anthropic uses `image` blocks.
The model must support image input.

Coder tracks the estimated context change across successive edits and
restarts. For older pending edits without saved sizes it uses the last
accepted context as the baseline. Recovering an interrupted tool result
keeps a later edit pending until the provider sees it.

The transcript holds an `items` array. A bare array is also accepted on edit.
Edits replace earlier history while the current tool calls and results stay
paired. Invalid JSON leaves the previous context intact. If the provider
rejects an edit during validation, Coder restores the prior context and
keeps the latest tool results. The system prompt stays fixed for the run.
The recovery file stores the last accepted input in `items` and any newer
tool calls, results and follow-ups in `tail`. A schema error in the edited
input can trigger recovery. An unrelated HTTP 422 error leaves the edit
intact. A rejected image added in a pending edit can be rolled back without
losing previously accepted images.

Each agent turn adds a usage line to the conversation. Set `"status_line": false`
in `config.json` to omit it. Context is the most recent request's input size.
Totals include earlier turns even after the model shortens its history.

## Skills and MCP

`make skills` discovers `$CODER_HOME/skills/NAME/SKILL.md`. Trusted projects
also supply `.agents/skills` and `.coder/skills` at the repository root and
current directory. When the list is empty, `coder skills` shows where it
looked. Headless agent tasks also warn when an untrusted folder contains
only project skills. Project entries override personal ones even when only
the capitalization differs. YAML front matter
supports `name`, `description` and `disable-model-invocation: true`. Manual
skills stay out of the model's skill list even if the flag has an inline
YAML comment or follows a long description. Coder recognizes UTF-8 byte
order marks, legacy line endings and indented dividers in YAML descriptions.
Manual skills remain available by typing `/NAME arguments`. Use agent mode so the
model can read the file. For prompt templates, put a Markdown file in
`$CODER_HOME/commands` or a trusted `.coder/commands`. Its filename
becomes a lowercase slash command, and `$ARGUMENTS` expands to the user's text.
For example, `Fix-Issue.md` supplies `/fix-issue`. Use up to 40 ASCII
letters, digits, hyphens or underscores, starting with a letter or digit.
The menu shows the Markdown file's `description` or its first nonempty
line. Commands from files take precedence over skills of the same name.
Terminal commands such as `/quit` keep their usual meaning.

In interactive chat you can drop a screenshot after a command such as
`/review` or a personal prompt command. Coder sends the bytes captured
at drop time. Only image references you entered can attach files.
Image names supplied by a template remain text. Arguments can begin on
the next line. An imported session with an explicit null project keeps
personal commands and skills across resume, `/fork` and `/new`.

Register a trusted MCP program or HTTP endpoint. For example, replace the
executable, URL and tool names below with your own.

```sh
coder mcp add local --persistent -- /path/to/server --stdio
coder mcp add docs --url https://example.com/mcp --header 'Authorization=Bearer ${DOCS_TOKEN}'
coder mcp tools docs
coder mcp call docs search '{"query":"rust"}' --json
coder mcp remove docs
```

By default `coder mcp call` prints text and saves image and audio results
in a private `coder-mcp-*` directory under the system temporary directory.
The printed paths remain usable after exit. Remove the files when you
finish with them. Use `--json` to get the original result with inline
media and skip file creation. A valid `isError: true` result still prints
its diagnostic and exits with status 1. Coder rejects malformed results
before printing the payload or saving files. It accepts an empty content
array and results that provide only a `structuredContent` object.

`make mcp` lists configured servers. Coder stores server definitions in
`config.json` under `mcp_servers`. Use literal `${VARIABLE}` references with
`--env NAME=VALUE` or `--header NAME=VALUE` to avoid storing credentials.
HTTP event streams accept LF, CRLF or CR separators and a leading UTF-8
byte order mark. Coder redacts configured credentials from JSON-RPC error
messages. Treat successful tool output as potentially sensitive.
By default each operation opens a fresh stdio or HTTP session. The optional
`--persistent` flag keeps a stdio program running behind a private Unix
socket until it is idle for five minutes or the server definition changes.
Stdio servers inherit the launching process's working directory unless the
server definition sets `cwd`. The `env` map overrides inherited variables.
Coder follows up to 50 pages of tools. Each page must include a `tools`
array. If a page is malformed, a cursor repeats, or page 50 still points
to another page, Coder reports an error and prints no partial list.
A persistent server can keep its state
across Coder and Freehand calls when both explicitly use the same home and
the socket fits under `mcp/` with a short, unambiguous server name.
Names that would collide after shortening, sanitizing or folding case use
separate sockets. When both a URL and a command are set, the URL wins.
For long paths Coder isolates sockets by home
in a private directory under `/tmp`. Coder reads a queued reply even if
the worker closes the connection immediately after answering.
Use `--timeout SECONDS` on `mcp tools` and `mcp call` to change the default
120-second response timeout. For stdio, sending the request and reading
the reply share that deadline. If a write times out, Coder retires the
worker to keep partial JSON out of the next call.
Pass `-` as the argument to `mcp call` to read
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
`coder git push` honors Git's push configuration. For an initial push
without tracking or push settings and with one remote and one push URL,
Coder sets the upstream to the branch of the same name. From a clean linked
checkout, `coder worktree merge` checks for conflicts and merges into
the branch currently checked out in the clean main checkout. From outside
the linked checkout, `coder worktree remove PATH` removes it and retains
the branch. Coder checks that Git still links the checkout to the original
project before resume, merge or removal. A merge stops if an incoming path
would overwrite an ignored file or replace one of its parent directories.
Coder checks for edits hidden by `assume-unchanged` or `skip-worktree`
without changing those flags. It refuses redirected worktree directories
when creating a checkout and requires the directory itself for removal.
Removal requires a clean checkout, including untracked and ignored files,
and no saved session using it as its working directory or originating
project. Move local files out and move those
sessions to trash first.

Agent tasks share a private Git store per working directory under
`$CODER_HOME/snapshots`. This also works in ordinary folders without a
Git repository. Older per-session stores remain readable. New stores can
read committed objects from the project’s Git repository to avoid copying
them. A checkpoint that uses those objects depends on their availability.

Coder begins the checkpoint alongside the first model request. Tool calls
wait for that initial capture attempt to finish. Coder takes best-effort
snapshots, including untracked, non-ignored files. It skips
`external/`, the Coder home beneath the working directory, Git metadata,
common build caches and newly encountered files larger than 1 MiB.
The private store remembers each skipped large file by its exact path,
including newlines, so shrinking it later cannot make undo treat it as new.
Checkpoints are disabled in the filesystem root, your home and Coder home.

Coder clears a stale snapshot index lock only while holding the private
repository lock. A checkpoint command has 30 seconds to finish. After two
consecutive timeouts Coder stops taking checkpoints for the rest of the
running session.

`/diff` compares the files on disk with the latest checkpoint, including
edits made after the agent finished. `/diff all` starts at the earliest
remaining checkpoint. Add a file or folder to either command, such as
`/diff all src`. The summary counts every matching file and the first
400 lines of changes appear below it.

`/undo` previews the latest change. Choose **Yes, restore
these files** in full-screen chat or run `/undo --yes` in a script.

Both `/undo` and `/rewind` reverse the agent’s edits one turn at a time.
Coder merges independent edits in the same text file. When changes overlap,
full-screen chat lists the conflicts and asks separately before replacing
your work. The default keeps all files. After choosing to overwrite, use
`/undo` to put back just the replaced files. Scripts cannot approve an
overwrite with `--yes`. Coder tells the model about an undo or recovery
with your next message.

A nested Git repository or an overlapping checkpoint from another session
in the same folder blocks the restore and keeps the checkpoints. Review
the diff first, since other edits made during a turn may still be included.
Undo leaves the project index and commits alone. Coder checks for paths
that would refer to the same file under the worktree's case and Unicode
rules. An ambiguous restore stops before touching files. A file rewind
with no matching changes leaves the conversation intact.

## Cost estimates

Coder calculates the session total using the first available source in
this order.

1. Custom `pricing_per_token` rates in the session's `config.json`.
2. The [bundled rates](src/models.json) for models priced by Freehand.
3. Synced rates in the local `models.json` cache.
4. The cost reported by the provider.
5. Additional Coder estimates, including GPT-6.3 Astra.

Gateway prefixes, account suffixes and deployment versions are stripped
for price lookup. The journal records per-call amounts and session totals
round to six decimal places after each call. A provider quote is retained
separately as `provider_cost_usd` in the usage event.

Rates must be finite and nonnegative. Catalog sync skips an invalid price
table and can still import the model's capabilities. Cache reads and writes
must fit within the total input. A 12-hour write is part of the write count.
Coder adds separate Anthropic cache counters to uncached input first.
When a Chat Completions gateway reports zero cached tokens but supplies
`prompt_cache_hit_tokens`, Coder uses the latter count.

Inconsistent counters make the token totals incomplete. If either the
counters or rates are invalid, Coder can still use a valid provider quote.

For `--max-cost-usd`, Coder counts a higher provider quote against the limit
and carries amounts smaller than the displayed precision across requests.
The additional amount used by the limit is saved as `cost_limit_extra_usd`
so reopening a session keeps the same protection. If a call cannot be priced,
the session retains its known subtotal and sets `cost_known` to false.
A capped run then stops before the next request.

For ChatGPT plan sessions, `/usage`, `/status` and exports mark the
API equivalent with `≈` and “at API prices”. This is an estimate, and
does not indicate a separate API charge.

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

Coder stores credentials, settings and sessions in `~/.coder` by default.
It creates that directory even if `~/.freehand` already exists. Existing
Freehand credentials and sessions stay in their original location. Sign in
with `coder login` to set up a separate account in the new home.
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
| `coder login` | Continue with ChatGPT in the browser. Reuse the issued client ID on later sign-ins with the same issuer. |
| `coder login codex` | Use the active Codex ChatGPT sign-in, reuse a private login or create one. Select this connection for new Coder sessions. |
| `coder login codex --no-browser` | Use Codex device authorization if sign-in is needed. |
| `coder login codex --new-account` | Create or replace Coder's private Codex login without switching the standalone account. |
| `coder login --new-account` | Register another account and make it active. |
| `coder login --no-browser --port 1455` | Print the browser link and listen on IPv4 loopback. A busy port falls back to an available one. |
| `coder login openai` | Save an OpenAI key from hidden input or the first line of stdin. |
| `coder login anthropic --default` | Save an Anthropic key and select Anthropic for new tasks. |
| `coder login --key-env GATEWAY_KEY` | Save a key for a named environment variable. |
| `coder status` | Show the active account, key sources and provider, without displaying secrets. |
| `coder models` | Ask the selected provider for its visible models, when supported. |
| `coder logout` | Disconnect the Codex link if that profile is selected. Otherwise perform `coder logout chatgpt`. |
| `coder logout codex` | Remove Coder's link. Leave the Codex session and other credentials intact. |
| `coder logout codex-local` | Delete only Coder's private Codex credential file and disconnect it if active. A shared Codex link stays active. |
| `coder logout chatgpt` | Attempt to revoke Coder's direct ChatGPT token, clear local tokens, and retain the registration. |
| `coder logout openai` | Remove the saved key. An environment key still applies. |

**Codex sign-in** is optional. Choose **Continue with ChatGPT (codex)**,
use `/login codex` or run `coder login codex`. Only authentication uses Codex.
Coder keeps its own system prompt, model settings, tools, agent loop, history
and traces. The ordinary **Continue with ChatGPT** option works independently.

| Situation | What Coder does |
| --- | --- |
| An active ChatGPT login exists in `$CODEX_HOME` (default `~/.codex`) | Read the active access grant from `auth.json`. The shared refresh token stays with Codex. |
| Neither a shared nor a private login exists | Run `codex login` in an isolated temporary home. Only a successful sign-in publishes `~/.coder/codex/auth.json` with mode 0600. |
| A matching shared login appears later | On the next credential request, use the shared login when both user and workspace match. Keep the private file until explicitly removed. |
| A different shared user or workspace appears | Keep using the private login. To choose the shared account explicitly, run `coder login codex`. |
| The linked shared login disappears or changes identity | Stop and ask to reconnect. A saved private login is never silently reactivated. |

Run `coder status` to see which source is linked and whether a private file
is present. `coder logout codex` disconnects the link and keeps both caches.
Run `coder logout codex-local` to remove the private credentials. Neither
command signs out the standalone client. If Codex uses an API key, use
`coder login codex --new-account` for a separate ChatGPT login.

Coder stores the account and workspace fingerprint and the source in
`~/.coder/auth.json`. It restricts the delegated bearer to the Responses
and model-list routes under `https://chatgpt.com/backend-api/codex`.
An ordinary valid file login can be used without starting Codex. Fresh
sign-in and refresh require the `codex` CLI on `PATH`. For keyring access,
managed authentication settings and token refresh, Coder asks the local
[Codex app server](https://learn.chatgpt.com/docs/app-server) over stdio
using its legacy `getAuthStatus` method. See OpenAI's
[authentication guide](https://learn.chatgpt.com/docs/auth) for storage
options and shared session behavior.

For direct ChatGPT SSH sign-in, use the port in the forwarding instructions that Coder
prints after opening its listener. This may differ from the requested
port when that port was busy or you specified `--port 0`.

Direct ChatGPT sign-in uses a loopback callback, PKCE, state, and nonce. The CLI checks
ID token claims on the response received directly from the issuer. It refreshes
within five minutes of expiry and retries once after HTTP 401. Refreshes share
an interprocess lock. A terminal grant error clears the tokens. A transient
failure leaves them available for retry. Switching accounts or removing
a saved key during a retry stops the pending request. If the configured
issuer differs from the saved issuer, sign in again. An explicit loss of
the plan scope also stops inference, even if refresh returned a new token.

In automatic mode a ChatGPT plan grant takes precedence at OpenAI's Responses
endpoint unless another available key variable is named. Environment values
override saved keys of the same name. A custom endpoint gets no implicit
OpenAI or Anthropic key. Changing `--api-base` also releases any key
name or sign-in mode inherited from the previous address. Name its key explicitly with `--api-key-env`. Forcing
`--auth chatgpt` sends the plan token to the configured Responses endpoint.

```sh
coder --provider openai-chat --api-base http://127.0.0.1:8080/v1 \
  --api-key-env GATEWAY_KEY --model local-model -p "Say hello"
```

The [service catalog](src/services.json) lists the supported key presets,
regional templates and model defaults. For example, use `login azure --resource
my-resource --deployment my-deployment` or `login bedrock --region us-east-1`.
An explicit deployment change updates the selected Azure profile for new
sessions. Rotating just the key keeps its model. The commands `coder check
azure` and `coder check azure-claude` reuse the selected deployment only
when the API, resource and key setting match. Select a key explicitly with
`--api-key-env` after changing the regional endpoint. Coder checks for the
configured service key before sending a prompt to an Azure or Bedrock
preset. Custom endpoints can still accept anonymous requests.
Use `--model` and `--effort` to set the initial session preferences without
changing your home defaults.

## Optional providers

- Vertex AI support is included in the default build. Use
  `coder login vertex --project my-project` for Gemini or
  `coder login vertex-claude --project my-project` for Claude.
  You can also supply the project through `GOOGLE_CLOUD_PROJECT`,
  `CLOUDSDK_CORE_PROJECT` or `GCLOUD_PROJECT`. Coder saves the provider
  settings and leaves credentials with Google.

  To configure local Application Default Credentials, use
  `gcloud auth application-default login`. An explicit
  `GOOGLE_APPLICATION_CREDENTIALS` file takes precedence over
  `CLOUDSDK_CONFIG/application_default_credentials.json` and the
  default `~/.config/gcloud/application_default_credentials.json`.
  `coder status` checks file availability. The first model request verifies
  the credentials. Enter a model ID directly with `--model` or `/model`.
  The Vertex routes do not provide model listing here.
  Use `cargo build --locked --no-default-features` to omit the Google SDK.
- GitHub Copilot uses the separately installed `freehand-ai[copilot]` SDK
  adapter. Set `CODER_COPILOT_PYTHON` to that environment's Python executable.
  `coder login copilot` asks for permission to store the sign-in under
  `copilot-sdk/` before starting device authorization. For noninteractive use,
  `--allow-plaintext` supplies that consent. Use the official endpoint and
  automatic authentication. Omit `gateway`, `request_extra` and
  `max_output_tokens` for this provider.

  During a conversation Coder reuses the SDK process across tool calls
  and follow-ups. Each call imports the current editable transcript into
  a fresh SDK session. Coder streams text and reasoning summaries and
  runs permitted tools only after the adapter returns a result. Changing
  the saved sign-in, interrupting a call or leaving the process idle for
  one minute retires the worker. The next request starts a fresh one.

## Run a standalone task directory

`coder run-session` runs a trusted Freehand container task directory in
place. It accepts the task files directly, without a Python runtime.

```sh
coder run-session --allow-bash --json /path/to/task
coder run-session --message "Summarize the result" /path/to/task
```

The directory supplies `config.json` and the initial `task.md`. Set
`workdir` in the config to an absolute path or a path relative to the task
directory. The container default is `/app`. With Bash enabled Coder reads
`prompt.md` if present and expands the image and transcript placeholders.
Review the task files and provider settings first. Bash executes directly
as the current user. Run untrusted tasks in an isolated environment.

On the next invocation Coder resumes `transcript.json` without sending the
initial task again. Each invocation needs its own `--allow-bash` flag.
Use `--message` to append one user turn. A successful reply returns the task
to idle and leaves the last headless result in `log/result.md`. An explicit
message can start a session without a `task.md` file.
The task keeps its lock, metadata, logs and tool output beside the
transcript. Sign-in and user hooks still use the configured Coder home.
The runner records starts, retries and stops in `log/harness.log`. Bash
creates the configured work directory on first use. A configured
`on_session_start` or `post_turn` hook can also create it on demand.
Standalone runs send those events on both launch and resume. A directory error
goes back to the model as a tool result.
The task stays outside the normal session list. It stores its private
call trace beside the task directory. For example, `run-session batch`
uses `.batch.trace/`. Under a directory named `sessions`, it uses the
standard sibling `trace/ID` location. Inspect it with `coder trace --task batch`,
verify request hashes with `coder trace --task batch --verify`, or select a
request with `--request N`. The task can continue if its parent is read-only,
in which case Coder reports that tracing is unavailable.

Check `.state/meta.json` or the last JSON event for the stop reason.
Like the Freehand container runner, a turn or cost cap is a controlled
stop. A provider error or exhausted ChatGPT plan returns exit code 1.
If another process holds the task lock, Coder exits with code 2 and leaves
its state alone. If Coder owns the lock but cannot read malformed metadata,
it exits with code 1 and writes a diagnostic to `.state/last_error.txt`.
The transcript and metadata remain available for repair.
Once saved state loads, a setup failure such as an invalid `max_turns`
records one crash and an error status. If no initial turn was saved, fix
the input and rerun the task. Coder will still send the initial prompt.
Metadata records model latency separately from completed waits on HTTP
429 and server errors in `throttle_waits` and `throttle_wait_s`.

## Run a Harbor benchmark

[Harbor's optional Python adapter](coder_harbor.py) stages a Rust executable
in the task environment. Each trial runs `coder run-session` with Bash
enabled and a fresh home. Use a new adapter instance for each trial.
Setup and execution must use the same environment. A turn or cost limit ends the trial normally
and leaves the stop reason in the task metadata.
The adapter downloads events, diagnostics and session files to `agent/harness`.
Benchmark logs may contain task data. Keep them private.

For the offline tests, use a Linux Docker engine with Compose and Buildx.
From macOS or Linux, run

```sh
uv venv --python 3.13 target/harbor-env
uv pip install --python target/harbor-env/bin/python 'harbor==0.28.0'
PATH="$PWD/target/harbor-env/bin:$PATH" make parity-harbor
```

The test builds a Linux release in Docker and writes it to
`target/harbor-linux/coder`. It sends the Rust sources, Cargo manifests
and [build recipe](tests/harbor-build.Dockerfile) to the builder. To reuse
a Linux binary matching the engine's CPU and Debian Bookworm libc, set
`CODER_HARBOR_BINARY` to that file. The fixture uses a non-root Docker
user, a loopback provider and no external task network. The adapter includes
the container user and working directory in the instruction. It defaults
to `/app` and accepts `workdir` or `task_dir` for other images. The first run
may need to download container images. The verifier checks `answer.txt`,
the exact task text, provider options, transcript, tool count, cache, token
usage, cost and stop reason across seven trials. To check the adapter alone
against a local provider, use `make test-harbor-adapter` with the same
Python environment. With Elan installed, use `make prove-harbor` in the same
environment to run the trials and compare their results with Lean.
For the same seven accounting checks without Docker, run
`make prove-harbor-native`. It uses the host binary and a temporary
workspace for each task. Docker additionally tests the non-root runner,
container file transfers and verifier reward.

Harbor reports unknown token totals and unknown costs as `null` independently.
The session metadata retains the measured subtotals and the flags
`usage_complete` and `cost_known`. A quoted charge can be known even when
token usage is missing. A measured zero remains zero. Invalid or inconsistent
token counts make all three token totals unknown. If the final metadata
is unavailable, Coder clears earlier progress samples.

For other tasks, put the repository root on `PYTHONPATH` and pass
`--agent coder_harbor:CoderAgent` to Harbor. Set the model, endpoint and
credential environment for the task. Use `pricing_per_token` for the
benchmark's rates. The default fixture rates are $10 per million input
tokens, $1 per million cached tokens and $50 per million output tokens.

## Development

Use Elan for [Lean verification](verification/README.md). Both commands
can run independently from the project root.

```sh
make lean-verify-model
make lean-verify-implementation-conform-to-model
```

The first command checks the design and its proofs without Cargo. The
second builds and tests Coder against the model. It follows a standalone
task across 11 launches and a terminal conversation across four turns.
The terminal test drops a screenshot, interrupts a streamed reply, submits
the recovered draft and resumes the conversation in a fresh process.
The [CI workflow](.github/workflows/verification.yml) runs the two commands
as separate jobs on pushes and pull requests.
`make prove` runs the second command. `make check` adds formatting and Clippy.
Lean checks every compiled
test name and result against the [test plan](verification/rust-tests.txt).
The runner repeats the first secure WebSocket turn with Vertex disabled.
With the local Freehand checkout present, it also runs the reference tests
using Python 3. Building and using Coder and
running the following Rust checks require only the Rust toolchain and
the usual native build dependencies.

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

`make parity` runs just the reference comparisons using Python 3. It runs
a temporary copy of the Python runtime and the Rust CLI
against the same scripted Responses server. It compares the prompt, model,
effort, tool call and result, file side effect, partial answer, cutoff note,
usage, and final answer.
The comparison suite also checks alternating Rust and Python turns in one
session, lock contention, compaction prompts and retained messages, journal
replay, and sharing Git snapshots across the two implementations. It also
compares 1,656 complete request bodies generated by both runtimes for
Responses, Chat Completions and Anthropic. These comparisons run offline
with and without tools, including variants with image and tool histories.
Another 34 cases compare how both runtimes decode provider replies into
saved messages, visible text, tool calls, and output-limit details.
The catalog comparison checks both bundled inventories, 5,148 context-window
lookups and 7,853 service and model effort lookups.

`make parity-cli` uses `uv` and Python 3.13 to run selected upstream CLI tests
against both programs. Each run uses isolated homes and local services.
Eight model-discovery cases check gateway errors and timeouts.
Nine regional login cases check saved Azure deployments, Foundry defaults,
Bedrock region selection and rejection of invalid address components.
Print continuation checks cover stdin, saved connections, missing IDs and
empty prompts with both `-c` and `--resume`. Three-turn comparisons check
the request settings before, during and after temporary overrides.
The Rust bridge invokes the executable, enables Bash for agent tasks, and
maps the test home and product name. Two additional tests alternate Coder
and Freehand calls to the same persistent MCP server. They check its process
ID, state, working directory and paginated tools with each client starting
the server in turn. Two more MCP tests check URL precedence and the
ability to save state on stdin closure. An HTML comparison checks legacy clipped replies,
rewinds, compaction notices and escaped markup on the same saved session.
Three paired print-mode tests check streamed summary titles, stdout,
cache writes, long-context pricing and custom rates in a saved session
with a conflicting provider quote.

`make parity-runtime` runs standalone task tests against Freehand and
`coder run-session`. The bridge replaces the Python agent entry point with
the Rust process and checks the recorded version against each program's own
version. Some tests seed existing sessions with the Python persistence API.
Each Rust case must invoke the binary. Tests use temporary homes, local
providers, fake tokens and real Bash processes. The Vertex cases exercise
the Google Rust SDK against a local token exchange and verify how both
programs configure Gemini and Claude. The suite also checks image recovery
after a stream error, HTTP client identification, Bash hooks, lock contention
and malformed task metadata. For these comparisons the bridge uses Coder's
own user agent and the Rust JSON error message.

`make parity-copilot` uses `uv`, Python 3.13 and the native Microsoft
Copilot SDK. The first run downloads the SDK's verified runtime bundle
under `target/copilot-contract-runtime`. A temporary copy of Freehand's
adapter connects both runners to a loopback model. Tests cover the
device-code API, tool execution, usage, transcript replay and a policy
change during inference. Sign-in and the policy change are simulated.
No GitHub account or paid inference is required.

`make parity-terminal` uses `uv` and Python 3.13 to run upstream
full-screen and theme tests against both executables in pseudo-terminals.
They cover setup, help paging, initial prompts, terminal restoration and
appearance notifications. Paired editing tests also split appearance replies
across several reads while typing the first prompt. Ten shortcut cases
compare word movement, cuts, transpose and multiline navigation.
Seven Vim comparisons check the message sent after editing. On Linux,
[30 image requests](tests/linux_image_paths.py) use a simulated `wslpath`
to check Windows drive and UNC paths, quoting and failed conversion.
Other cases check clipboard contents,
merging local edits, overwrite confirmation, recovery and the next model
request. Two cases hold a response open to check immediate `!` and `!!`
execution and inspect the next model request. Five [queue comparisons](tests/terminal_queue.py)
check late file creation, withdrawal alongside shell output, multiple
messages on one live WebSocket response and new prompts after a final
answer with one- and two-step limits. Session switches check
paste numbering, empty forks, parent preservation and
the model and effort sent after `/branch` and `/new`. The same fragmented
summary stream runs in each of the three
`/thinking` modes. All homes are temporary.

`make parity-acp` uses `uv` and Python 3.13 to run Freehand's ACP process
tests on both programs in a temporary directory. The Coder copy changes
only the executable invocations and enables Bash for the agent tests.
It also runs [independent ACP SDK checks](tests/acp_client.py) with
`agent-client-protocol` 1.1.0. These check session handoff in both
directions, history replay, retries, locks, turn limits, and access to
stateful MCP servers, including worker shutdown and file release on
disconnect. [HTTP server tests](tests/acp_http.py) exercise
isolation, credential handling, replacement, cancellation and validation
through both ACP processes. The upstream 0.8.1 SDK smoke test runs separately
against both executables. Python-only internal unit tests are excluded.

`make parity-neovim` runs both agents through CodeCompanion's ACP
client inside headless Neovim. It creates a temporary project, writes a
file, calls an editor-supplied MCP tool, cancels a running command,
restarts the agent, reloads history and continues. The test downloads
pinned CodeCompanion and plenary revisions and verifies the Neovim 0.12.1
archive checksum. Set `NVIM_BIN` to the absolute path of a local Neovim
0.12 or newer to skip the editor download. Your editor profile and
credentials are excluded from the test environment.

Ported behavior, service presets and the bundled data in `src/efforts.json`
and `src/capabilities.json` come from Microsoft Freehand. The two files
contain the effort and model tables from its offline models.dev snapshot
(upstream source SHA-256 `54c11b505e87be6cc09a8a40dd19a85f3767652624e5c27e7299f79942755a36`).
See [the models.dev MIT license](LICENSE-models.dev).
See [the upstream MIT license](LICENSE-Freehand) and [the pi-mono license](LICENSE-pi-mono) for compaction.
