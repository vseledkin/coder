# Inspect a run and edit its transcript

[All guides](README.md)

Use `/context` to open the current transcript. Keep a copy before making large edits. The next request can include the changes.

## Find the session files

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

## Resume across clients

Coder and Freehand can share saved sessions. If Coder crashes during a Bash
command, reopen the session in Coder first. It recovers completed results and
marks uncertain calls as interrupted. A child process may still be running.
Check what changed before retrying, and inspect `log/journal.jsonl` to see
the order of events.

If Coder reports that it cannot verify the transcript after an interrupted
save, stop editing and back up the whole session directory. A saved answer
or provider switch may still need to finish. Restore the exact original
`transcript.json` from before your edit, then reopen the session before
reapplying the edit. Even valid JSON can conflict. Do not delete files in
`.state/` or substitute the last-good copy: it may lack the latest answer.

If only a new chat question was being saved, Coder can keep a valid edit
when it verifies that the complete earlier conversation is still backed up.
This exception does not apply to answers, pending tools or provider switches.

## Recover unmatched tool calls

When a saved or edited transcript contains an unanswered tool call, Coder
inserts an interruption result and a note with the number of repairs.
A result can satisfy only one earlier call in the same exchange, even if
a later prompt reuses an ID. Coder never runs a command to reconstruct
a missing result. If a live response repeats a tool ID within the current
turn, Coder rejects the batch before dispatch and records the reply's usage.

## Edit the active context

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

## Understand the transcript format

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

---

[Resume, fork and export conversations](sessions.md) · [Read the context ruler](context.md) · [Diagnose connections and inspect traces](diagnostics.md)
