# Coder changelog

## 0.1.2 (unreleased)

### Dictate with your voice

- `/voice` turns on local dictation with Whisper large-v3-turbo. Press Space
  twice to talk and twice again to send; Esc cancels. Text appears in the
  draft as you speak and a level meter follows the microphone. After asking
  first, Coder downloads the 574 MB model once. Recognition runs in the new
  `coder-voice` helper, which is not yet part of release archives. See
  [Voice input](doc-for-human/voice.md).

### See the current goal

- The goal has its own line above the input, even with the slash menu open.
  Narrow windows show less detail.
- Full-screen pause and clear no longer switch to a newer run between draw
  and Enter. If a different terminal completes the goal, check `/goal`
  before retrying an edit. Editing a completed goal can start paid work.
- The footer always says `bash on`, in the same green as `voice on`, or
  `bash off`. The cache label is now `cache: 93%` and hides when it does not fit.

### Read earlier messages while Coder works

- Scroll up with the mouse wheel or Page Up. The first visible line stays in
  place as the reply grows, notices arrive or the turn ends. This also works
  when older entries roll out of the display history, as long as the text
  you're reading is still there. Press End or scroll to the bottom to follow
  the reply again.
- Full-screen chat now uses the size of its output terminal, fixing clipped
  prompts when a parent terminal has different dimensions.
- Turn notices and reasoning summaries wrap with the correct indentation.
  Copying them leaves out the margin markers. Interrupting a turn no longer
  prints the same notice twice.

### Switch providers and control Bash access

- Use `/provider` in full-screen chat to select a saved connection, or `/login`
  to sign in. Choose **Switch and keep history** to move the conversation.
  Ordinary resume still uses the saved connection. `coder -c --switch-provider`
  switches to the current default **without another prompt**.
- **Future requests can send earlier messages, images and tool output to the
  new provider.** Use `/new` for a fresh conversation instead. When converting
  history, Coder keeps tool calls paired with results and omits provider-specific
  reasoning and identifiers. Past charges stay in the session; the destination's
  rates apply to new requests.
- Use `/tools` between turns to enable or disable Bash for the model and your
  own `!` and `!!` commands. A grant does not transfer to a new connection.
  `--no-bash` locks Bash off for the run. Bash runs as your user, without a
  sandbox.
- If a shell command outlasts a model reply, the editor no longer suggests
  typing a new message before the command finishes. Esc stops the command.

### Understand usage and charges

- When a failed HTTP model request reports usage, Coder records it against
  the session and active goal instead of retrying the request automatically.

- The footer and `/usage` show the share of input tokens read from cache,
  including summary calls. `≥` indicates a lower bound when some reads are
  missing. Narrow terminals give the cost priority.
- `/usage` separates compaction attempts, successful compactions and summary
  calls. **Compaction cost is already included in the session total.** Failed
  attempts can still incur charges. ChatGPT plan prices are API equivalents.
- If a summary may have run but its charge is unknown, Coder won't retry it
  automatically, even after restart or fork. A spending cap blocks further
  requests while the cost is unknown. Without a cap, retrying with `/compact`
  may incur another charge.
- `coder stats` counts a recovered charge once, on its original day, even if a
  session and its fork both recover it.

### Session fixes

- Coder now picks up edits to `prompt.md` on the next interactive turn even
  when an editor preserves the file size and modification time. Placeholders
  expand in the request without rewriting the template on disk.

### Upgrading

- If you selected a key with `--api-key-env`, it must be available on every
  attempt, including resume and retry. Use `--auth none` for intentionally
  anonymous access.
- Sessions from development builds with a valid version 1 usage ledger keep
  their recorded charges and cache counts. Coder writes version 2 the next
  time it saves session metadata. No manual conversion is needed. Savings
  estimates and next-step cost forecasts no longer appear in the footer,
  `/usage` or rendered compaction history.
- Missing cache prices are not zero prices. If you rely on an older synced
  catalog, refresh it. Without published rates or a usable provider quote,
  cache usage may be unpriced.
