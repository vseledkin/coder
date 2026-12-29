# Resume, fork and export conversations

[All guides](README.md)

Run `coder -c` to continue the latest local chat. Use `coder --resume` to choose one.

## Choose a conversation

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

A [pause or clear](terminal.md#work-toward-a-goal) sent for an active run
is not a draft. If the session is busy, removed or cannot reload its
configuration, Coder drops that command. Check which chat is open and
read `/goal` before submitting a new command.

A [model picker selection](models.md#which-models-appear-in-the-picker) is
not a draft. If Coder cannot reclaim the chat or reload its configuration,
check which chat is open and choose the model again with Alt+P. Review any
unsent text before pressing Enter.

## Find the right session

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
using the saved service settings. Changing your default in another terminal
never silently redirects a conversation. Without `--switch-provider`, Coder
warns and ignores `--provider`, `--api-base` and `--api-key-env` on resume
and rejects an explicit `--auth` override.

## Switch providers without starting over

In full-screen chat, use [the model picker](models.md#which-models-appear-in-the-picker)
to select a model and connection together, or `/provider` to choose the current
default or a saved connection. Use `/login` if you need a new credential. For an existing
conversation, select **Switch and keep history** to confirm. Esc keeps the
current connection. It does not undo a key or default you already saved.
Check `/status` before sending the next message.

```sh
coder -c --switch-provider                 # adopt the current home default
coder --resume ID --switch-provider --provider anthropic
coder -c --fork --switch-provider          # change only a new branch
```

`--switch-provider` authorizes the change without another prompt, including
with `-p`. Coder resolves the destination as for a new session, not from the
old endpoint. The destination model, effort and connection are saved together.
The next ordinary resume uses them. A previous connection's Bash grant does
not authorize the new connection.

**Future requests can share the conversation with the new provider**, including
prior messages, images and tool output. Use `/new` instead to start without
history. A model change on the same connection and API normally keeps the
existing format. A smaller context window can require compaction. When
changing connections or switching APIs, Coder converts the transcript locally,
keeps tool calls paired with results, and only carries portable message data.
Coder checks the converted text, including its own compaction summary, and
the order and IDs of calls and results before saving. If the check fails,
the switch stops. Conversion itself does not ask a model to summarize or
send the conversation to the destination.
Encrypted compaction records, reasoning, provider IDs, annotations and unknown
record types stay behind even between providers using the same API. An image
that requires a provider file handle is replaced with an omission note.
Switching back does not restore omitted records. Use `/fork` before switching
if you need to keep the original conversation intact. Session usage totals carry over;
the new provider gets a fresh request UUID.

## Remember or revoke Bash access

This section describes **native** terminal grants. A [Sigil terminal agent](sigil.md#terminal-agents)
uses temporary authority and does not persist menu choices or inherit a
native grant. A tool-free graph resume does not revoke a native grant unless
you explicitly pass `--no-bash`.

In an idle full-screen chat, type `/tools`, select **Enable Bash** or
**Disable Bash** with the arrow keys, and press Enter. Esc keeps the current
setting. This changes both the model's Bash tool and your `!` and `!!` commands
without starting a new chat. It does not change project trust. If the saved
permission cannot be removed, Bash stays off locally. Repair the grants
folder and select **Disable Bash** again before closing the chat.

An interactive terminal chat remembers this choice just like `--allow-bash`
or `--no-bash`. If you open a print-mode session in the full-screen UI, the
menu changes access only while that session is open.
`-c`, `--resume ID`, the picker and `/resume` restore it. Look for a green **bash
on** in the footer; `bash off` means the model has no shell access. Shell commands run as you, without a sandbox.

```sh
coder --resume ID --allow-bash  # enable and remember for this chat
coder -c                        # continue the latest chat with its own permission
coder --resume ID --no-bash     # disable Bash and forget this chat's grant
```

The flags target the session you open at launch. `--no-bash` locks Bash off
in `/tools` for this run and suppresses
restoration if you switch chats during that run, without revoking those other
grants. It does not stop commands or revoke access in an already open terminal.
New chats and forks do not inherit another chat's grant.

Grants live under `$CODER_HOME/bash-grants`, not in the transferable session
files. Older chats need one explicit grant. Changing the working directory,
replacing the session folder or changing the saved connection can prevent
restoration. Keep your Coder home private. You can remove the grant files to
forget all saved grants.

Only interactive chats with terminal input, output and error streams use
saved grants, including `--plain` in a terminal. Print mode, redirected
streams, standalone tasks and ACP do not read or change those grants. They
still require explicit `--allow-bash` for each invocation.

## Override a model for one run

Use `coder -c --effort low -p "Summarize the patch"` for a single low-effort
turn. On resume, `--model` and `--effort` apply for the current invocation,
including follow-up messages in the terminal. Another process can continue
the same conversation with its saved preferences. Use `/model` or `/effort`
to save a choice. A gateway change that converts the transcript to a
different API also saves the new model so the next run can read it.

## Fork a conversation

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
transcript. `coder stats` excludes the duplicated portion of a fork's journal.

## Rewind a turn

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

## Select an ID or prefix

For an explicit session ID, supply a nonblank prefix matching exactly one
session directory. A second match makes the prefix ambiguous even if its
metadata is damaged. Coder rejects linked session roots and lock files.
On resume and fork, Coder checks the prompt, journal, transcript, state
and log directories before loading them. Missing optional files in older
sessions are allowed. Symlinks and named pipes in those locations prevent
the session from opening. Journal appends also require a single hard link.
Use `--all` and `--limit` only for listing. Options can precede or follow
their action, so `coder sessions --yes rm ID` also moves a session to trash.

## Export a conversation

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

## Move a session to trash

`coder sessions rm ID` asks before moving a session to `$CODER_HOME/trash`.
Use `--yes` to skip the prompt. Coder moves the trace into the trashed
session as `.archived-trace`. The next eligible `coder gc` removes both.

---

[Script a task and set limits](scripting.md) · [Review changes and use Git worktrees](git.md) · [Inspect a run and edit its transcript](transcripts.md) · [Diagnose connections and inspect traces](diagnostics.md)
