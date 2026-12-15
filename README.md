# Coder

A Rust port of Microsoft Freehand for macOS and Linux. Chat in the terminal,
give an agent a coding task, or connect an editor over ACP. Resume the same
conversation across clients and inspect the requests behind each turn.

Partway through the Rust port, we started using **Coder to write and test
its own code**. Our [Lean model](#what-is-modeled-in-lean) has **360 audited
theorems** across 49 files. They cover selected behaviors, from preventing
duplicate tool calls to enforcing spending limits. We test the Rust
implementation against the model in specific scenarios. The proofs do not
cover the entire Rust program.

## What is modeled in Lean?

Each row gives an example of what the model proves. The counts come from
the [theorem audit](verification/Audit.lean). We also documented
[125 issues reproduced in Freehand](freehand-bugs.md). Cases now covered by
Lean models include [inconsistent cache counts](freehand-bugs.md#fh-021--cache-reads-and-writes-can-exceed-total-input),
[incomplete tool lists](freehand-bugs.md#fh-025--a-malformed-mcp-page-silently-truncates-tool-discovery)
and [incorrect retries](freehand-bugs.md#fh-115--nested-error-fields-can-change-the-retry-decision).

| Model | Theorems | Example of a proven rule |
| --- | ---: | --- |
| [Accounting.lean](verification/Coder/Accounting.lean) | 16 | Unknown costs stay distinct from zero, and a higher provider quote counts toward the spending limit. |
| [Agent.lean](verification/Coder/Agent.lean) | 4 | Model calls stay within the turn limit. Incomplete replies never trigger tool execution. |
| [Attachments.lean](verification/Coder/Attachments.lean) | 6 | Rewinding a conversation does not free old attachment numbers for reuse. |
| [Binding.lean](verification/Coder/Binding.lean) | 3 | An editor's private tool server keeps its name even when a global server has the same name. |
| [Catalog.lean](verification/Coder/Catalog.lean) | 9 | Model IDs are unique, and stale metadata cannot displace an eligible fresh source. |
| [Choice.lean](verification/Coder/Choice.lean) | 5 | A chat response must identify a unique primary choice. Only a single choice may omit its index. |
| [Compaction.lean](verification/Coder/Compaction.lean) | 16 | A failed summary cannot replace conversation history, but its reported charge still counts. |
| [ContextUI.lean](verification/Coder/ContextUI.lean) | 6 | The context ruler keeps the price boundary separate from a custom compaction threshold. |
| [Design.lean](verification/Coder/Design.lean) | 6 | Connection failures do not consume model calls, and tool execution stays within the agent's limits. |
| [Discovery.lean](verification/Coder/Discovery.lean) | 5 | Model discovery uses the active connection's credentials and never silently picks another key. |
| [Draft.lean](verification/Coder/Draft.lean) | 16 | Draft recovery preserves selected attachments without treating shell output as user input. |
| [Effort.lean](verification/Coder/Effort.lean) | 6 | An available reasoning level stays selected. When choosing the nearest positive level, ties go higher. |
| [Faults.lean](verification/Coder/Faults.lean) | 6 | A non-retryable error takes precedence over conflicting retry advice. |
| [Followup.lean](verification/Coder/Followup.lean) | 8 | Queued prompts keep their order. Only a completed answer gives the next prompt a fresh turn budget. |
| [Framing.lean](verification/Coder/Framing.lean) | 7 | A tool request split across timely socket reads reassembles into one request. |
| [Hooks.lean](verification/Coder/Hooks.lean) | 4 | An invalid blocking hook list starts nothing. A valid list stops at the first refusal. |
| [ImageBoundary.lean](verification/Coder/ImageBoundary.lean) | 8 | A nonbreaking space in a screenshot filename does not end the path. |
| [Imports.lean](verification/Coder/Imports.lean) | 5 | Importing the same usage snapshot twice does not double the count. |
| [Interactive.lean](verification/Coder/Interactive.lean) | 5 | An interruption restores queued text to the draft, and a resumed conversation retains earlier messages. |
| [Invocation.lean](verification/Coder/Invocation.lean) | 5 | Conflicting launch options leave the home directory unchanged. |
| [Journal.lean](verification/Coder/Journal.lean) | 10 | A reserved tool call runs at most once, even after repeated attempts to resume it. |
| [Launch.lean](verification/Coder/Launch.lean) | 5 | Implicit resume selects the newest eligible session, or starts fresh if none qualifies. |
| [Login.lean](verification/Coder/Login.lean) | 12 | Sign-in requires a matching nonce. Disconnecting a shared Codex account preserves its credentials. |
| [Manual.lean](verification/Coder/Manual.lean) | 8 | Private shell commands never enter the model's conversation history. |
| [Pagination.lean](verification/Coder/Pagination.lean) | 6 | Tool discovery rejects repeated cursors and stops within the page limit. |
| [Pairs.lean](verification/Coder/Pairs.lean) | 11 | Each tool result fills one execution slot. Repeated recovery does not duplicate completed results. |
| [Paste.lean](verification/Coder/Paste.lean) | 8 | Folding a long paste preserves the original message and keeps private shell commands local. |
| [Playback.lean](verification/Coder/Playback.lean) | 12 | Replay matches a recorded execution to a tool call only once, even when a provider reuses an ID. |
| [Preferences.lean](verification/Coder/Preferences.lean) | 4 | A one-time override survives a settings refresh without replacing the saved default. |
| [Pricing.lean](verification/Coder/Pricing.lean) | 9 | Cached and uncached token counts add up to the input total. Flat rates give the same cost for any split. |
| [Product.lean](verification/Coder/Product.lean) | 5 | A second launch of a locked task leaves saved data unchanged and sends no model requests. |
| [Progress.lean](verification/Coder/Progress.lean) | 5 | Progress reminders respect their time and count limits. Visible output resets the interval. |
| [Retention.lean](verification/Coder/Retention.lean) | 8 | Cleanup protects live sessions and does not treat a failed filesystem check as proof that a project is gone. |
| [Retry.lean](verification/Coder/Retry.lean) | 5 | Retry delays across request batches stay within the shared time budget. |
| [Selection.lean](verification/Coder/Selection.lean) | 9 | A session prefix must match exactly one directory, even when a sibling has unreadable metadata. |
| [SessionFiles.lean](verification/Coder/SessionFiles.lean) | 5 | Unsafe session files block loading. Forking leaves the parent session's metadata unchanged. |
| [Spending.lean](verification/Coder/Spending.lean) | 6 | A request may cross the spending cap, but no later request is admitted under that cap. |
| [Startup.lean](verification/Coder/Startup.lean) | 11 | A busy or failed task load preserves saved contents. A busy task also keeps its prior diagnostic. |
| [Steering.lean](verification/Coder/Steering.lean) | 14 | A queued message is consumed at most once. Unconsumed messages return in their original order. |
| [Summary.lean](verification/Coder/Summary.lean) | 3 | A preview stops changing after 100 characters, while the full view preserves the remaining text. |
| [Switch.lean](verification/Coder/Switch.lean) | 5 | A fork inherits the existing conversation. A new chat starts with an empty history. |
| [Terminal.lean](verification/Coder/Terminal.lean) | 9 | Terminal appearance reports stay separate from keystrokes and pasted text. |
| [ToolResult.lean](verification/Coder/ToolResult.lean) | 5 | Malformed tool replies produce no partial output or media files. |
| [TraceDelta.lean](verification/Coder/TraceDelta.lean) | 10 | Stored request differences reconstruct the original input without duplicating items on retry. |
| [Transcript.lean](verification/Coder/Transcript.lean) | 8 | Rolling back a partial reply preserves the order of permanent transcript entries. |
| [Transport.lean](verification/Coder/Transport.lean) | 4 | After an eligible WebSocket rejection, the session stays on the fallback transport. |
| [Trust.lean](verification/Coder/Trust.lean) | 5 | Only an explicit grant enables project trust. Changing one project's decision leaves others untouched. |
| [Vim.lean](verification/Coder/Vim.lean) | 6 | Operator and motion counts multiply without exceeding the editor's limit. |
| [Worktree.lean](verification/Coder/Worktree.lean) | 6 | A merge cannot overwrite an ignored file or replace a directory containing one. |

[All guides](doc-for-human/README.md) · [Keyboard shortcuts](doc-for-human/shortcuts.md) · [Freehand comparisons](doc-for-human/parity-tests.md) · [Lean verification](verification/README.md)

## Quick start

With Rust, Cargo and Make installed, run these commands from the repository root.

```sh
make install
coder
```

Choose a [sign-in method](doc-for-human/authentication.md). To reuse a ChatGPT
session from Codex, choose [Continue with ChatGPT (codex)](doc-for-human/codex-auth.md).
Press `/` for commands, `?` for shortcuts or `/login` to return to setup.

## Choose how to work

| Goal | Command |
| --- | --- |
| Ask a single question | `coder -p "How does git bisect work?"` |
| Let the agent inspect a project | `coder --allow-bash "Explain how this project builds"` |
| Continue the last chat here | `coder -c` |
| Choose a saved session | `coder --resume` |
| Check local setup without making a model request | `coder doctor` |
| Inspect the active model, limits and [price sources](doc-for-human/models.md#inspect-the-current-model) | `/model-info` |

**Bash is opt-in and unsandboxed.** With `--allow-bash`, commands run with
your permissions and their output can reach the provider. Read the
[agent guide](doc-for-human/agents.md) before enabling it.

## Find a guide

- **Terminal** · [Chat and steering](doc-for-human/terminal.md) · [Screenshots](doc-for-human/images.md) · [Sessions](doc-for-human/sessions.md)
- **Models** · [Providers and gateways](doc-for-human/models.md) · [Context ruler](doc-for-human/context.md) · [Usage and prices](doc-for-human/pricing.md)
- **Tools** · [Git and undo](doc-for-human/git.md) · [Skills and MCP](doc-for-human/skills-mcp.md) · [Editor setup](doc-for-human/acp.md)
- **Automation** · [Scripting](doc-for-human/scripting.md) · [Task directories](doc-for-human/task-directories.md) · [Harbor](doc-for-human/harbor.md)
- **Support** · [Installation](doc-for-human/getting-started.md) · [Diagnostics](doc-for-human/diagnostics.md) · [Development and licenses](doc-for-human/development.md)

## License

Coder is available under the [MIT License](LICENSE). Copyright © 2026
Viacheslav Seledkin. This independent port is not affiliated with or endorsed
by Microsoft. See the [third-party notices](THIRD_PARTY_NOTICES.md) for
upstream credits and the [release guide](doc-for-human/development.md#package-a-release)
for distributing binaries.
