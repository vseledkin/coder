# Add skills and MCP servers

[All guides](README.md)

Use `/skills` to inspect available instructions and `/mcp` to inspect tools. Review a server and its permissions before registering it.

## Discover personal and project skills

Use `/skills` in chat to list available skills. In a shell,
`coder skills` discovers `$CODER_HOME/skills/NAME/SKILL.md`. Trusted projects
also supply `.agents/skills` and `.coder/skills` at the repository root and
current directory. When the list is empty, `coder skills` shows where it
looked. Headless agent tasks also warn when an untrusted folder contains
only project skills. Project entries override personal ones even when only
the capitalization differs. YAML front matter
supports `name`, `description` and `disable-model-invocation: true`. Manual
skills stay out of the model's skill list even if the flag has an inline
YAML comment or follows a long description. Coder recognizes UTF-8 byte
order marks, legacy line endings and indented dividers in YAML descriptions.
Manual skills remain available by typing `/NAME arguments`. Use agent mode so the
model can read the file. For prompt templates, put a Markdown file in
`$CODER_HOME/commands` or a trusted `.coder/commands`. Its filename
becomes a lowercase slash command, and `$ARGUMENTS` expands to the user's text.
For example, `Fix-Issue.md` supplies `/fix-issue`. Use up to 40 ASCII
letters, digits, hyphens or underscores, starting with a letter or digit.
The menu shows the Markdown file's `description` or its first nonempty
line. Commands from files take precedence over skills of the same name.
Terminal commands such as `/quit` keep their usual meaning.

## Attach images to a command

In interactive chat you can drop a screenshot after a command such as
`/review` or a personal prompt command. Coder sends the bytes captured
at drop time. Only image references you entered can attach files.
Image names supplied by a template remain text. Arguments can begin on
the next line. An imported session with an explicit null project keeps
personal commands and skills across resume, `/fork` and `/new`.

## Register and call a server

Use `coder mcp list` to see configured servers. Listing servers is different
from calling a tool: review the server and its arguments before using it.

Register a trusted MCP program or HTTP endpoint. For example, replace the
executable, URL and tool names below with your own.

```sh
coder mcp add local --persistent -- /path/to/server --stdio
coder mcp add docs --url https://example.com/mcp --header 'Authorization=Bearer ${DOCS_TOKEN}'
coder mcp tools docs
coder mcp call docs search '{"query":"rust"}' --json
coder mcp remove docs
```

By default `coder mcp call` prints text and saves image and audio results
in a private `coder-mcp-*` directory under the system temporary directory.
The printed paths remain usable after exit. Remove the files when you
finish with them. Use `--json` to get the original result with inline
media and skip file creation. A valid `isError: true` result still prints
its diagnostic and exits with status 1. Coder rejects malformed results
before printing the payload or saving files. It accepts an empty content
array and results that provide only a `structuredContent` object.

## Manage server configuration and lifetime

`coder mcp` lists configured servers. Coder stores server definitions in
`config.json` under `mcp_servers`. Use literal `${VARIABLE}` references with
`--env NAME=VALUE` or `--header NAME=VALUE` to avoid storing credentials.
HTTP event streams accept LF, CRLF or CR separators and a leading UTF-8
byte order mark. Coder redacts configured credentials from JSON-RPC error
messages. Treat successful tool output as potentially sensitive.
By default each operation opens a fresh stdio or HTTP session. The optional
`--persistent` flag keeps a stdio program running behind a private Unix
socket until it is idle for five minutes or the server definition changes.
Stdio servers inherit the launching process's working directory unless the
server definition sets `cwd`. The `env` map overrides inherited variables.
Coder follows up to 50 pages of tools. Each page must include a `tools`
array. If a page is malformed, a cursor repeats, or page 50 still points
to another page, Coder reports an error and prints no partial list.
A persistent server can keep its state
across Coder and Freehand calls when both explicitly use the same home and
the socket fits under `mcp/` with a short, unambiguous server name.
Names that would collide after shortening, sanitizing or folding case use
separate sockets. When both a URL and a command are set, the URL wins.
For long paths Coder isolates sockets by home
in a private directory under `/tmp`. Coder reads a queued reply even if
the worker closes the connection immediately after answering.
Use `--timeout SECONDS` on `mcp tools` and `mcp call` to change the default
120-second response timeout. For stdio, sending the request and reading
the reply share that deadline. If a write times out, Coder retires the
worker to keep partial JSON out of the next call.
Pass `-` as the argument to `mcp call` to read
JSON from stdin. Agent mode advertises server names and uses the same CLI
through Bash.

---

[Run a coding agent with Bash](agents.md) · [Attach screenshots and paste text](images.md) · [Connect an editor with ACP](acp.md)
