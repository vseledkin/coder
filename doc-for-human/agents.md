# Run a coding agent with Bash

[All guides](README.md)

**Bash runs with your permissions and has no sandbox.** Start `coder --allow-bash` in a trusted working directory. Use a container when you need isolation.

## Grant project access

`make hello`, `make run`, and `make run-openai` send direct questions without
tools or automatic project instructions. Both direct questions and agent
tasks save a local transcript.

```sh
make trust
make agent PROMPT="Run make test and summarize the results."
```

In a new folder, full-screen `coder --allow-bash` asks whether to load
project instructions and skills. The answer is saved per project. Bash
access is a separate decision. `--allow-bash` is [remembered for that
interactive terminal chat](sessions.md#remember-or-revoke-bash-access).
Use `/tools` in an idle full-screen chat to enable or disable Bash.
You can also revoke it with `coder --resume ID --no-bash`. For scripts, including `-p`,
pass `--allow-bash` each time.

The experimental [Sigil terminal agent](sigil.md#terminal-agents) is different:
`coder --terminal-program benchmarks/sigil/coder.sgl --allow-bash` grants
Bash for the initial open chat only. Its `/tools` choices do not change
saved native grants. Switching chats drops that permission.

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

## Understand command execution

Bash commands run with your permissions, without a sandbox or per-command
confirmation. Each gets a fresh shell and inherits the environment by default.
Coder and `coder doctor` look for an executable `bash` anywhere on the
caller's PATH, then fall back to `sh`. The tool name and `--allow-bash` grant
stay the same. On a system with only `sh`, use portable shell syntax. Command
output goes back to the provider. Use a trusted directory and provider.
The shell has no filesystem isolation.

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

## Customize the prompt and progress updates

`make agent` enables Bash and uses the [original Freehand prompt](../src/prompt.md).
Interactive agent sessions add the reference interactive note and default to
[progress instructions](../src/progress.md). After five silent responses, or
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

## Filter environment variables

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

## Control commands with lifecycle hooks

Hooks run via `/bin/sh` in the working directory and receive a JSON event
on stdin with `event`, `session` and `cwd`. Only user settings can define
hooks. Coder checks the event names and the entire `pre_bash` list before
invoking its first entry. A malformed gate blocks Bash. Remove the entry
or use an empty list to disable it. A failing or timed-out `pre_bash`
stops the list, blocks execution and returns the reason. `post_bash` receives the command, exit code and duration.
`on_session_start` and `post_turn` observe the session and turn outcome.
Observer failures do not stop a task. Hooks default to 15 seconds each,
with a supported range of 1–120 seconds.

---

[Script a task and set limits](scripting.md) · [Review changes and use Git worktrees](git.md) · [Add skills and MCP servers](skills-mcp.md) · [Inspect a run and edit its transcript](transcripts.md)
