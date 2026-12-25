# Coder guides

[Project home](../README.md) · [Changelog](../CHANGELOG.md) · [Set up Coder](getting-started.md) · [Troubleshoot a connection](diagnostics.md)

## First run

1. [Install Coder](getting-started.md) and confirm that the command is on your path.
2. [Choose a provider](authentication.md) and [check your connection](models.md#check-provider-compatibility).
3. [Start a conversation](terminal.md). Enable [Bash access](agents.md) only in a trusted environment.

## Work in the terminal

| I want to… | Read |
| --- | --- |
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

- [Coder, Sigil and Scope: numbered implementation checklist for review](implementation-plan.md)
- [Rust work planner: architecture, scaling, proofs and benchmark roadmap](agent-plan.md)
- [Coder-to-Sigil behavioral parity audit and compaction contract](sigil-parity.md)
- [Sigil 0 language specification: grammar, ports and hybrid execution](sigil-language-specification.md)
- [Scope observation protocol v1: read-only frames and recovery](scope-protocol.md)
- [Coder Scope: browse sessions, navigate graphs and watch Sigil terminals](coder-scope.md)
- [Sigil agent language and Coder Scope desktop design](sigil.md)
- [Edit Sigil files in Winc](../editors/winc/sigil/README.md)

- [Run bounded tasks and process JSON output](scripting.md)
- [Add skills and MCP servers](skills-mcp.md)
- [Connect an editor with ACP](acp.md)
- [Run a standalone task directory](task-directories.md)
- [Compare context policies: illustrated experiment guide](context-benchmark.md)
- [Browse the benchmark task registry](../benchmarks/tasks/README.md)
- [Run a Harbor benchmark](harbor.md)

## Develop and verify Coder

- [Build, test and maintain the guides](development.md)
- [Speed up Rust builds with Mr Boxington](build-acceleration.md)
- [Where the code and model data come from](development.md#data-sources-and-licenses)
- [Run comparisons with Freehand](parity-tests.md)
- [Issues reproduced in Freehand](../freehand-bugs.md)
- [Lean model and conformance checks](../verification/README.md)
- [Readiness backlog](../doc-for-agent/backlog/backlog.md)

- [Maintainer release gates](release.md) · [Security policy](../SECURITY.md)
