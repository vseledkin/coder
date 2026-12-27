# Connect an editor with ACP

[All guides](README.md)

Run `coder acp` as a subprocess of your editor. Start without shell access and add `--allow-bash` only for a trusted client.

## Configure the editor

Coder implements [Agent Client Protocol v1](https://agentclientprotocol.com/protocol/v1/overview)
over newline-delimited JSON-RPC on standard input and output. Sign in from
a terminal first. In your editor's custom ACP agent settings, use the absolute
path from `command -v coder` as the executable and `["acp"]` as its arguments.
For example, an editor that accepts a command and arguments can use

```json
{
  "command": "/Users/me/.cargo/bin/coder",
  "args": ["acp"]
}
```

Replace the example path. For a trusted editor, project and MCP servers,
set `"args": ["acp", "--allow-bash"]` to let the model run commands.
**Bash runs as you without a sandbox or per-command approval.** Run
`coder acp --help` for provider, endpoint, model and effort overrides.
For experimental graph-based sessions, see [Sigil editor agents](sigil.md#editor-agents).

## Start, cancel and reload sessions

Open a project in your editor and start a new conversation or load a saved
session. The saved working directory must match the project. Reload after
changing the API endpoint in another client.

Each session handles one prompt at a time. Different projects can run
concurrently. Attach text or up to eight images per prompt. Resource links
remain links. Cancelling a prompt leaves the session ready for the next one;
check for side effects before retrying a command.

Reloading restores saved messages, images, summaries and tool results.
For long command output, the editor shows the first and last 10,000 characters.
The [session logs](transcripts.md#find-the-session-files) keep the full output.

## Session locks and ownership

Disconnect the first editor before opening the same session in another one.
The saved turn limit applies separately to each prompt. Override it with
`coder --max-turns N acp`.

## Use editor-supplied MCP tools

With `coder acp`, configure servers in your editor. The `--allow-editor-mcp`
flag is only for [Sigil editor agents](sigil.md#editor-agents), not ordinary ACP.

Editor-supplied servers are available only to that session. Use trusted
servers: their output can enter the transcript.
A server can retain state between prompts. After cancellation or an expired
connection, reconnect if necessary. Coder does not replay failed calls.
A global server cannot take over the name of a removed editor server.

---

[Run a coding agent with Bash](agents.md) · [Add skills and MCP servers](skills-mcp.md) · [Resume, fork and export conversations](sessions.md)
