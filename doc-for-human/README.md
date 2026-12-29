# Coder guides

[Project home](../README.md) · [Changelog](../CHANGELOG.md) · [Set up Coder](getting-started.md) · [Troubleshoot a connection](diagnostics.md)

## First run

1. [Install Coder](getting-started.md) and confirm that the command is on your path.
2. [Choose a provider](authentication.md) and [check your connection](models.md#check-provider-compatibility).
3. [Start a conversation](terminal.md). Enable [Bash access](agents.md) only in a trusted environment.

## How Coder works

Coder sends your message and relevant conversation history to the model you
choose. With [Bash enabled](agents.md), the model can run commands as you,
read their output and decide what to do next. Use `/diff` to review changes
and `/undo` to preview a restore.

Coder saves [sessions](sessions.md) locally. In a long conversation, it can
[summarize older messages](context.md#compact-older-messages) to make room
for new ones. The [context ruler](context.md) shows how much space the last
request used. `/usage` shows totals for the whole session.

## Work in the terminal

| I want to… | Read |
| --- | --- |
| Start, pause or check an objective | [Work toward a goal](terminal.md#work-toward-a-goal) |
| Edit a draft, copy code or find a command | [Keyboard shortcuts and slash commands](shortcuts.md) |
| Drop a screenshot or paste a long message | [Images and pastes](images.md) |
| Dictate a message with your voice | [Voice input](voice.md) |
| Continue, branch, rewind or export a chat | [Sessions](sessions.md) |
| Inspect a request or edit the model's history | [Transcripts and session files](transcripts.md) |
| Review changes, undo edits or isolate work on a branch | [Git and worktrees](git.md) |

## Understand a request

| Question | Guide |
| --- | --- |
| Where do model limits come from? | [Models, gateways and request settings](models.md) |
| Why did a short message use hundreds of tokens? | [Context ruler, price bands and compaction](context.md) |
| What do cache hits and plan estimates mean? | [Token usage and costs](pricing.md) |
| Which credentials are active? | [Sign-in and storage](authentication.md) · [Shared and private accounts](codex-auth.md) |
| Why did the connection fail? | [Diagnostics and request traces](diagnostics.md) |

## Connect tools and automate tasks

- [Add skills and MCP servers](skills-mcp.md)
- [Connect an editor with ACP](acp.md)
- [Run bounded tasks and process JSON output](scripting.md)
- [Run a standalone task directory](task-directories.md)

## Explore programmable agents

- [Run a chat or task with Sigil](sigil.md)
- [Browse sessions and watch a live graph in Coder Scope](coder-scope.md) (experimental, source build only)
- [Edit Sigil files in Winc](../editors/winc/sigil/README.md)

---

Working on Coder itself? See the [development and agent guides](../doc-for-agent/README.md).
