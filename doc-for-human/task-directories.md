# Run a standalone task directory

[All guides](README.md)

Use `coder run-session` for a trusted task directory with its own configuration, prompt and transcript. Inspect these files before enabling Bash.

## Start a task

`coder run-session` runs a trusted Freehand container task directory in
place. It accepts the task files directly, without a Python runtime.

```sh
coder run-session --allow-bash --json /path/to/task
coder run-session --message "Summarize the result" /path/to/task
```

The directory supplies `config.json` and the initial `task.md`. Set
`workdir` in the config to an absolute path or a path relative to the task
directory. The container default is `/app`. With Bash enabled Coder reads
`prompt.md` if present and expands the image and transcript placeholders.
Review the task files and provider settings first. Bash executes directly
as the current user. Run untrusted tasks in an isolated environment.

## Select the reviewed Sigil controller

To run the same task host with the reviewed [Sigil Full graph](sigil.md#standalone-tasks),
put `--program` **after** `run-session`. These commands use the task's provider
settings and can incur charges. Inspect the task and destination first.

```sh
graph="$PWD/benchmarks/sigil/coder.sgl"
coder run-session /path/to/task --program "$graph" --json
coder run-session /path/to/task --program "$graph" --message 'Summarize the result'
```

Use Full context. The default protocol is `openai-responses`. For a task
already configured for a direct Chat or Messages route, explicitly name the
matching protocol **on each invocation**. For example:

```sh
coder run-session /path/to/chat-task --program "$graph" --program-provider openai-chat
coder run-session /path/to/messages-task --program "$graph" --program-provider anthropic
```

`--program-provider` checks the resolved protocol; it does not pick an
endpoint, change credentials or convert a transcript. It does **not** check
that a destination is trustworthy. Inspect `config.json`, including the API
base, before running. The two new profiles require direct routing and `auto`,
`api_key` or `none` authentication. No gateway or Google Cloud wrapper is
admitted by these profiles. A mismatch fails before input submission.

The reviewed task selector does not allow Bash,
even if a previous invocation did. It does **not** disable normal user hooks,
protect secrets in the transcript or isolate the process. Omit `--program`
on any invocation to use native Coder. To compare the two controllers from
the same starting point, use separate copies of a disposable task: running
both commands in the same directory continues the existing conversation.

## Resume and submit another turn

On the next invocation Coder resumes `transcript.json` without sending the
initial task again. Each invocation needs its own `--allow-bash` flag.
Use `--message` to append one user turn. A successful reply returns the task
to idle and leaves the last headless result in `log/result.md`. An explicit
message can start a session without a `task.md` file.
The task keeps its lock, metadata, logs and tool output beside the
transcript. Sign-in and user hooks still use the configured Coder home.
The runner records starts, retries and stops in `log/harness.log`. Bash
creates the configured work directory on first use. A configured
`on_session_start` or `post_turn` hook can also create it on demand.
Standalone runs send those events on both launch and resume. A directory error
goes back to the model as a tool result.
The task stays outside the normal session list. It stores its private
call trace beside the task directory. For example, `run-session batch`
uses `.batch.trace/`. Under a directory named `sessions`, it uses the
standard sibling `trace/ID` location. Inspect it with `coder trace --task batch`,
verify request hashes with `coder trace --task batch --verify`, or select a
request with `--request N`. The task can continue if its parent is read-only,
in which case Coder reports that tracing is unavailable.

## Interpret results and limits

Check `.state/meta.json` or the last JSON event for the stop reason.
Like the Freehand container runner, a turn or cost cap is a controlled
stop. A provider error or exhausted ChatGPT plan returns exit code 1.
If another process holds the task lock, Coder exits with code 2 and leaves
its state alone. If Coder owns the lock but cannot read malformed metadata,
it exits with code 1 and writes a diagnostic to `.state/last_error.txt`.
The transcript and metadata remain available for repair.
Once saved state loads, a setup failure such as an invalid `max_turns`
records one crash and an error status. If no initial turn was saved, fix
the input and rerun the task. Coder will still send the initial prompt.
Metadata records model latency separately from completed waits on HTTP
429 and server errors in `throttle_waits` and `throttle_wait_s`.

---

[Script a task and set limits](scripting.md) · [Inspect a run and edit its transcript](transcripts.md) · [Run a Harbor benchmark](harbor.md)
