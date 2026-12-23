# Connect an editor with ACP

[All guides](README.md)

Run `coder acp` as a subprocess of your editor. Start without shell access and add `--allow-bash` only for a trusted client.

For the [experimental Sigil Full controller](sigil.md#persistent-sessions),
use `coder acp --program /absolute/path/to/benchmarks/sigil/coder.sgl` with
no Bash grant or editor MCP servers. This serves real editor sessions on the
configured Responses provider, not the offline script runner. Omit the flag
to keep native ACP. Graph selection is fixed for the life of the server and
is never requested by a JSON-RPC client.

For a separate [Sigil editor agent](sigil.md#editor-agents), start
`coder acp --agent-program /absolute/path/to/benchmarks/sigil/coder.sgl --allow-bash`.
This grants **unsandboxed** Bash to chats opened by this trusted client.
Supply `mcpServers: []` unless the launch also includes `--allow-editor-mcp`.
This extra flag permits editor-supplied server definitions, not a new model
schema; the shell can invoke `coder mcp`. It does not limit Bash, change
native ACP or upgrade `acp --program`. Each agent chat checks its project,
session and published broker binding before tool dispatch. On reconnect the
new launch flags apply; history alone never grants access. Cancelling a
prompt drops its broker. The next prompt on the same chat gets a new socket
from the host for the same registrations, not the cancelled worker’s state.

## Configure the editor

Coder implements [Agent Client Protocol v1](https://agentclientprotocol.com/protocol/v1/overview)
over newline-delimited JSON-RPC on standard input and output. Sign in from
a terminal first. In your editor's custom ACP agent settings, use the absolute
path from `command -v coder` as the executable and `["acp"]` as its arguments.
For example, an editor that accepts a command and arguments can use

```json
{
  "command": "/Users/me/.cargo/bin/coder",
  "args": ["acp", "--allow-bash"]
}
```

Replace the example path. **Only use `--allow-bash` with a trusted editor,
project and MCP servers.** It permits unsandboxed commands without a
per-command prompt. Coder keeps this flag opt-in, including for ACP.
Omit it for conversation without tools. Run `coder acp --help` for provider,
endpoint, model and effort overrides.

## Start, cancel and reload sessions

The client initializes the connection and opens a session with an absolute
working directory and an `mcpServers` array (empty is fine). Coder supports
new and loaded sessions, history replay, text, inline images, embedded text
resources, links, streamed replies and tool updates, and cancellation.
Resource links stay as links. Each session runs one prompt at a time.
Separate projects can run concurrently. Frames are limited to 16 MiB and
prompts to eight images.

After cancellation the editor receives `stopReason: cancelled`. The
saved session returns to `idle` and keeps the interruption in its journal.
Google and Copilot clients stay with the open editor session across prompts.
Concurrent editor sessions use separate SDK clients.

On reload, Coder restores the messages, images, streamed summaries and
tool results that survived any rewinds. Every tool gets its own editor ID,
including calls imported from older journals. The editor receives command
output separately from the completion status. Long output keeps the first
and last 10,000 characters, independently of the model's output limit.
Full logs stay in the session. Unsupported binary resources are rejected
before Coder records the prompt.

An exact session ID wins over longer IDs with the same prefix. The saved
working directories must agree with the editor. If another client changes
the API endpoint, reload the session before sending the next prompt.

## Session locks and ownership

The editor holds the session's `.state/acp.lock` until disconnect, even
when it supplies no MCP servers. An editor can reopen a session after the
previous client disconnects. Coder and Freehand use the same lock when
pointed at the same home. The saved `max_turns` applies to each prompt,
with an explicit `coder --max-turns N acp` taking precedence. Reaching
that limit returns `max_turn_requests`. A new prompt gets a fresh budget.

## Use editor-supplied MCP tools

Editor-supplied stdio and Streamable HTTP MCP servers are scoped to their
session. The same connection serves successive prompts, so stateful tools
can retain their state. An ordinary JSON-RPC tool error preserves the
connection. If an HTTP session expires, the next explicit request opens
a fresh one. Coder never silently repeats the failed tool call. A busy server rejects overlapping requests while
other servers in the same session remain available. Both CLIs can use the
same active session broker. A second editor cannot take over a live binding.
The binding file must be a regular file unique to the session. Enabling
Bash when loading a chat adds project context on the next turn.
Cancellation closes the session broker before the cancellation reply.
A later prompt can reconnect. The client resupplies its configuration on load.
Coder passes connection details privately to a local broker and saves only
server names and a temporary socket address. A removed editor server keeps
its name reserved for that session. A global server with the same name
cannot take its place. If the socket marker is missing, reconnect the ACP
client to rebuild it from the saved session and the current server list.
Coder rejects malformed bindings. Tool results can contain sensitive data
and enter the transcript like Bash output.

---

[Run a coding agent with Bash](agents.md) · [Add skills and MCP servers](skills-mcp.md) · [Resume, fork and export conversations](sessions.md)
