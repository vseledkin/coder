# Coder

A Rust port of Microsoft Freehand for macOS and Linux. Chat in the terminal,
give an agent a coding task, or connect an editor over ACP. Resume the same
conversation across clients and inspect the requests behind each turn.

Partway through the Rust port, we started using **Coder to write and test
its own code**. [Lean verification](verification/README.md) currently covers
only part of Coder. We prove selected properties of the design model in Lean,
then test whether the Rust implementation matches the model in specific scenarios.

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
