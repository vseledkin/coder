# Run a chat or task with Sigil

[All guides](README.md) · [Watch a terminal chat in Coder Scope](coder-scope.md#watch-a-terminal-chat)

Sigil is an experimental way to run Coder. A graph file (`.sgl`) describes
which steps an agent can take and how it moves between them. You supply the
task, choose a model and decide whether to grant Bash access. Without a
program flag, Coder uses its normal built-in workflow.

## Choose a workflow

| Task | Launch option | Bash access |
| --- | --- | --- |
| [Chat or resume a conversation](#persistent-sessions) | `--session-program` | None |
| [Run a task directory](#standalone-tasks) | `run-session --program` | None |
| [Run a single workspace task](#workspace-print-tasks) | `--agent-program` | Required |
| [Start a terminal agent](#terminal-agents) | `--terminal-program` | Initial chat only |
| [Connect an editor](#editor-agents) | `acp --program` or `acp --agent-program` | Only with the agent option and `--allow-bash` |

Use a matching Coder build and the [reviewed graph](../benchmarks/sigil/coder.sgl)
from the same checkout. From the repository root, you can check the graph
without credentials, network access or model calls:

```sh
coder program check benchmarks/sigil/coder.sgl
```

## Inspect or replay a graph offline

To inspect a graph without running it, use `coder program check FILE` for
validation or `coder program graph FILE` for the checked graph as JSON.
From a Coder checkout, try:

```sh
coder program graph benchmarks/sigil/coder.sgl > graph.json
```

For a simulation, `coder --program FILE` runs the offline interpreter.
Use `--entry NAME` to choose an agent, `--input FILE` for scalar inputs
and `--script FILE` for synthetic replies, grants and limits. These are
not sign-in options. For a numerical comparison of plans instead, pipe
[scenario data](../benchmarks/planner/README.md) to `coder plan-work`.
It reports choices, not completed work, and never dispatches workers.

### Test a local provider

Only use a test server you control. `--loopback-port PORT` sends fixture
requests to that port on `127.0.0.1`. Use `--loopback-turns N` to bound
the run and `--loopback-policy FILE` to set fixture limits. The optional
`--loopback-tools` and `--loopback-steering` exercise fixed tools and
messages, not arbitrary shell commands. `--loopback-task DIRECTORY` uses
a dedicated fixture session; `--loopback-compact` runs a single authorized
compaction batch there. Do not point these at ordinary session files.
See [fixture examples](../benchmarks/sigil/README.md) for valid combinations.

## Persistent sessions

**These commands can make paid requests.** Unlike top-level `--program`,
they use ordinary Coder settings, credentials, hooks and session storage.
Use `coder program check FILE` for offline validation. Run the following
from the repository root with a build of this branch:

```sh
graph="$PWD/benchmarks/sigil/coder.sgl"
coder --session-program "$graph" -p 'Explain how git bisect works'
coder --session-program "$graph"
coder --session-program "$graph" -c
coder acp --program "$graph"
```

Repeat the program flag every time you resume the chat or start an editor.
For an editor, put `--program` **after** `acp`.

Use the unmodified `coder.sgl` file with `openai-responses` and the `full`
context policy. Each prompt allows up to 65,536 model turns. Set a smaller limit
with `--max-turns N` (before `acp` for editors). A larger limit is rejected.
Set a turn or [spending limit](scripting.md#limit-turns-and-spending) before
leaving a long run unattended.

Ordinary chat has **no model tools**. This is not an agent sandbox. Bash grants, `/tools`
enablement and editor-supplied MCP servers are not supported. A saved
terminal shell grant is not inherited or revoked by graph selection alone;
an explicit `--no-bash` still revokes it. Recovering a native tool turn
restores recorded results or interruption notices, not permission to run
more tools. If a result is missing, check side effects before retrying.

Your usual settings and hooks still apply. `/compact` summarizes older
messages without sending a new chat prompt. A summary or retry can incur
charges and counts toward your spending limit.

## Goals

In an interactive `--session-program` or `--terminal-program` chat, run
[`/goal OBJECTIVE`](terminal.md#work-toward-a-goal). The host keeps the
objective in the session and offers `get_goal` and `update_goal` only during
that run. They do not grant workspace access. The `--session-program`
profile rejects a batch containing a shell call, including one mixed with a
goal update. A terminal agent keeps its separately authorized Bash policy.

The reviewed graph finalizes each progress reply before `DeliverNext` can
request a continuation. `queue.delivered` goes back through `BeginTurn`,
context preparation and spending checks. There is no second controller or
unmetered fallback. A finished or paused goal, a waiting message, or the
turn limit stops automatic delivery. If you have [built the experimental
Coder Scope viewer from source](coder-scope.md#install-the-viewer), use
`/coderscope` to observe the graph.

## Standalone tasks

Use a [trusted task directory](task-directories.md#select-the-reviewed-sigil-controller).
Both paths below can make paid requests. Choose one per invocation:

```sh
# Native Full
coder --context-policy full run-session /path/to/task --json
# Reviewed Sigil Full, no model tools
coder run-session /path/to/task --program "$PWD/benchmarks/sigil/coder.sgl" --json
```

The same reviewed bytes and Full restrictions apply. Responses is the
only default protocol. For a direct Chat Completions or Anthropic Messages
task, [assert the protocol](task-directories.md#select-the-reviewed-sigil-controller)
with `--program-provider openai-chat` or `--program-provider anthropic`.
This is a tool-free standalone option only. It neither switches providers
nor extends the terminal, editor or print grants. Only the
subcommand accepts this selector. Top-level `--program FILE run-session ...`
is rejected. Do not combine it with `--session-program` or `--allow-bash`.
Pass `--max-turns N` before `run-session` to override the task limit with
1–65,536 turns. Otherwise the graph caps the configured limit at 65,536, including
an absent or unlimited setting. A configured zero is a setup error for
Sigil; native tasks still support zero. An invalid selection never switches
to native execution.

Restarting a task without a new message reuses the saved input. Coder checks
the cumulative spending limit before adding a new message.

## Workspace print tasks

**Bash is unsandboxed.** Use this only in a trusted workspace with a
trusted provider. Commands run with your user permissions and are not
confined to the launch directory. Command output can reach the provider.
Both commands below use ordinary credentials, settings and hooks and may
incur charges. Choose **one**, not both, for a real task.

```sh
# Independent native Full
coder --context-policy full --allow-bash -p 'Explain the build'

# Reviewed Sigil graph, fresh print task only
coder --agent-program benchmarks/sigil/coder.sgl --allow-bash -p 'Explain the build'
```

The top-level `--agent-program` requires `--allow-bash`, `-p`, the reviewed graph and
Full Responses. It has the same 65,536-turn ceiling as `--session-program`.
Use an absolute graph path if running from another project. It rejects
resume, continue, fork, worktree creation, provider switching, subcommands
and other program selectors.

To discuss the result later **without tools**, use
`coder --session-program benchmarks/sigil/coder.sgl -c -p 'Summarize the result'`.
The new invocation retains history and billing but not permission to launch
another command. A recorded result or interruption notice is not permission
to retry.

## Terminal agents

Start a **fresh full-screen chat** in a trusted project. Choose one of the
following launches. Both use ordinary settings, hooks and credentials and
can incur provider charges. Bash is **unsandboxed**: commands can access
files outside the working directory and their output can reach the provider.

```sh
# Native Full, with the usual remembered terminal permission
coder --context-policy full --allow-bash

# Reviewed Sigil Full, with permission for this initial open chat only
coder --terminal-program /absolute/path/to/benchmarks/sigil/coder.sgl --allow-bash
```

The terminal selector requires the exact reviewed graph, Full Responses,
up to 65,536 outer turns per prompt and an interactive terminal on all three
standard streams. It rejects plain mode, `-p`, piped input, launch-time
resume, fork, worktree creation, provider switching and other selectors.
Use the separate print or editor profile for those hosts.

- `/tools` can turn Bash off or on **in the initial chat**. Both the model
  and your foreground shell follow that setting. Sigil neither reads nor
  writes the native Bash consent file on this launch. Project instruction
  trust is a separate choice.
- `!command` shares completed output as context; `!!command` runs without
  adding that output to the model conversation. Neither is a model tool
  call. A private command can still have external effects.
- `/compact` runs `CompactContext` without invoking the main agent. Its
  summary requests have no tools. The next main turn retains its own setting.
- `/new`, `/fork`, `/resume` or a successful connection switch leave the
  graph selected but drop shell authority. Reopening a saved chat does not
  restore it. Use `coder --session-program /path/to/coder.sgl -c` to resume
  without tools. Use native Coder for remembered Bash access.
- Escape can stop a running tool and restore an unsent queued draft. Check
  for side effects before retrying. If the project, session or connection
  has been replaced, verify its identity before a new launch.

## Editor agents

For a trusted [ACP client](acp.md), choose **one** launch profile. Use an
absolute path to the reviewed graph. As in print mode, use Full Responses,
with at most 65,536 outer turns per prompt. These are real sessions using your
settings, credentials and hooks. Provider charges can apply.

```sh
graph="$PWD/benchmarks/sigil/coder.sgl"

# Independent native Full with Bash
coder --context-policy full acp --allow-bash

# Reviewed, tool-free Sigil chat
coder acp --program "$graph"

# Reviewed agent with Bash; the editor must supply an empty mcpServers array
coder acp --agent-program "$graph" --allow-bash

# Also allow this trusted editor to supply MCP server definitions
coder acp --agent-program "$graph" --allow-bash --allow-editor-mcp
```

Put the agent flags **after `acp`**. Bash runs as you, without a sandbox
or per-command approval. Trust the editor, projects, provider and any servers
before granting access. The client chooses the project directory for each
chat. The MCP opt-in governs only editor-supplied registrations. It does not
restrict network or file access, your configured servers, or what commands
can do. Tool output can reach the provider.

Grant access again when reconnecting. To continue without tools, restart
with `acp --program` and load with `mcpServers: []`. Check for file changes
before retrying a cancelled command. If the project or session changes
unexpectedly, stop and verify it before reconnecting.
