# Coder

Coder is a terminal coding agent designed to use fewer tokens and finish the job faster.

Coder uses the same single-tool, minimal-prompt approach as Microsoft Freehand, which scored the highest and cost the least across a variety of tasks in [benchmarks with frontier models](https://github.com/microsoft/FreeHand).

It actively [manages context](doc-for-human/context.md) to optimize token usage based on your model’s pricing.

[Install](#install) · [Quick start](#quick-start) · [Features](#features) · [User guides](doc-for-human/README.md) · [Keyboard shortcuts](doc-for-human/shortcuts.md)

![Coder fixes a free shipping check at exactly $50, runs three boundary tests, and shows a follow-up question in the draft.](doc-for-human/screenshots/terminal.png)

*Rendered from a Coder 0.1.3 terminal session with scripted replies and real shell commands. Usage and cost are illustrative.*

## Install

Homebrew provides prebuilt binaries for Apple Silicon Macs and Linux
(ARM64 or x86-64, glibc 2.39+). No Rust toolchain is required.

```sh
brew tap vseledkin/coder https://github.com/vseledkin/coder.git
brew install vseledkin/coder/coder-agent
coder --version
```

Use the full formula name. Homebrew's `coder` is a different application.
The current 0.1.2 tap installs the CLI. The [0.1.3 release plan](doc-for-human/releases/0.1.3.md)
adds the `coder-voice` executable to the same package. To use voice before
the tap updates, [install from a checkout](doc-for-human/getting-started.md#install-from-a-checkout).
The experimental [Coder Scope viewer](#inspect-a-session-with-coder-scope)
is available only from source.

## Quick start

Run `coder` in your project directory. On first launch, sign in with
ChatGPT or GitHub Copilot, enter an API key, or choose another
[provider](doc-for-human/authentication.md). Type `/` to browse commands.

To work on a trusted project, use `/tools` to enable Bash in the chat or
start a new session with a task:

```sh
coder --allow-bash "Run the test suite, find the first failure, and explain it before editing."
```

**Bash runs with your permissions, without a sandbox.** Coder remembers the
[grant for that chat](doc-for-human/sessions.md#remember-or-revoke-bash-access).
The project trust prompt controls whether to load project instructions and
skills, not whether Bash can run.

## Features

- **Steer a running task.** Expand commands with `Ctrl+O`, interrupt with
  `Ctrl+C`, or [queue a follow-up](doc-for-human/terminal.md) while Coder works.
- **Show or tell.** [Paste a screenshot](doc-for-human/images.md) to explain
  a UI bug, or [dictate a prompt](doc-for-human/voice.md) and edit it as you
  speak. The optional voice helper transcribes audio locally.
- **Try another approach.** Run `coder -c` to continue the latest local chat,
  `/fork` to [branch the conversation](doc-for-human/sessions.md#fork-a-conversation),
  or start a [Git worktree](doc-for-human/git.md) to keep edits separate.
- **Choose a model and track usage.** Switch [models](doc-for-human/models.md)
  with `/model`, adjust reasoning with `/effort`, and see context usage,
  cache hits, and [estimated cost](doc-for-human/pricing.md) in the footer.
- **Work in your editor.** Connect an [ACP client](doc-for-human/acp.md)
  with `coder acp`. Add project-specific [skills and MCP servers](doc-for-human/skills-mcp.md).

### Review and undo changes

Use `/diff` to compare files on disk with the latest checkpoint. Here the
fix changes one comparison, and the tests cover orders just below, at, and
above the free shipping threshold.

![The diff changes subtotal > 50 to subtotal >= 50 and tests $49.99, $50.00, and $50.01.](doc-for-human/screenshots/changes.png)

`/undo` [previews a restore](doc-for-human/git.md#undo-edits-safely) before
changing files. If your own edits overlap, Coder asks before replacing them.

### Script a task

Use `-p` for a single prompt or `-p -` to read from standard input. Add
`--json` for newline-delimited events and `--max-turns` to limit model calls.

```sh
coder -p "Explain the difference between git revert and git reset."
(echo "Review this diff for missing tests:"; git diff --staged) | coder -p - --json --max-turns 3
```

The second command sends the staged diff to your provider. See the
[scripting guide](doc-for-human/scripting.md) for deadlines and spending limits.

### Inspect a session with Coder Scope

**Coder Scope is experimental.** Neither Homebrew nor the v0.1.3 release
archives include the desktop viewer. To add it to an existing installation,
run `make install-scope` from a [source checkout](doc-for-human/getting-started.md#install-from-a-checkout)
that matches your CLI version.

Run `coder coderscope` to browse saved sessions in a read-only desktop
viewer. In a [Sigil terminal session](doc-for-human/coder-scope.md#watch-a-terminal-chat),
type `/coderscope` to watch the agent's execution path and timings live.

![Coder Scope shows two live terminals, the program graph, execution timings and the Sigil source for the selected step.](benchmarks/figures/scope-terminal.png)

*Two local demo terminals with scripted replies. Select a step in Activity to inspect its source and control routes.*

## License

Coder began as a Rust port of [Microsoft Freehand](https://github.com/microsoft/FreeHand).
It is available under the [MIT License](LICENSE). See [third-party notices](THIRD_PARTY_NOTICES.md) for credits and licenses.
