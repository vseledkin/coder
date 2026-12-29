# Keyboard shortcuts and slash commands

[All guides](README.md)

Press `?` on an empty draft for the built-in key map. Use `/help` for commands. Shell commands require `--allow-bash`.

## Commands by task

| Goal | Commands at the prompt |
|---|---|
| Manage conversations | `/sessions`, `/resume ID`, `/new`, `/fork`, `/rewind NUMBER`, `/rename TITLE`, `/export FILE` |
| Enable or disable Bash for this chat | `/tools` |
| Switch connections or sign in | `/provider`, `/login`, `/logout` |
| [Pursue an objective](terminal.md#work-toward-a-goal) | `/goal OBJECTIVE`, `/goal`, `/goal pause`, `/goal edit` (restarts a completed goal and can cost money), `/goal resume`, `/goal clear` |
| Inspect or change a run | `/model NAME`, `/effort high`, `/status`, `/usage`, `/context`, `/compact` |
| Find tools and instructions | `/skills`, `/mcp [SERVER]`, `/init`, `/review` |
| Inspect files and Git | `/git`, `/git diff --staged`, `/worktree`, `/diff`, `/diff PATH`, `/diff all`, `/undo` |
| Dictate with the local Whisper model | `/voice`, `/voice off` ([guide](voice.md)) |
| Configure the screen | `/theme auto`, `/theme light`, `/theme dark`, `/thinking titles`, `/thinking full`, `/thinking off`, `/mouse off`, `/vim on` |
| Copy a reply or select a code block | `/copy`, `/copy 2`, `/copy code`, `/copy code 2` |

`/init` asks the model to create or improve project instructions. `/review`
asks it to review uncommitted changes. Both submit prompts, unlike `/help`.
Check what the model can access before sending either request.

## Copy replies and code

Reply numbers count back from the latest reply. If a reply contains several
fenced code blocks, use the arrows to choose one and press Enter to copy.
Esc cancels. Over SSH or if a local clipboard program is unavailable,
Coder sends the selection to the terminal using OSC 52. Your terminal
settings determine whether it accepts clipboard writes.

## Edit a draft

| Keys | Action |
|---|---|
| `/` or `@` | Suggest commands or fuzzy-match files and folders. Select with arrows, Tab to fill, Enter to accept |
| Enter, Alt+Enter or Ctrl+J | Send, or insert a newline with the latter two shortcuts |
| Up / Down | Move between draft lines. At the top or bottom, browse prior messages |
| Ctrl+R | Filter message history. Enter loads a draft and Esc returns to the original |
| Ctrl+G or Ctrl+X Ctrl+E | Edit the draft in `$VISUAL` or `$EDITOR`. Save and exit to review the text before sending |
| Alt+P | Choose a model while idle. The draft stays intact |
| Ctrl+O, PgUp / PgDn | Expand drafts and output, or scroll |
| Ctrl+F | Visit each match, including multiple matches on one line. Enter steps back, then `n` and `N` move between results. Esc restores the draft |
| Alt+Up / Alt+Down or Ctrl+Up / Ctrl+Down | Jump between your messages |
| Ctrl+A / Ctrl+E | Move to the beginning or end of the current line |
| Ctrl+Home / Ctrl+End | Move to the beginning or end of the draft |
| Ctrl+Left / Ctrl+Right, Alt+B / Alt+F | Move by word |
| Ctrl+B / Ctrl+T | Move back one character or swap adjacent characters. Folded pastes stay intact |
| Esc | Close the menu or interrupt a running turn |
| Esc twice while idle | Clear a draft (Up restores it), or show rewind points on an empty draft |
| Ctrl+C | Interrupt a turn, clear an idle draft, or press twice on empty input to quit |
| Ctrl+Z | Suspend Coder in a shell with job control. Run `fg` to resume |
| Ctrl+V | Paste a PNG image reference into the draft |
| Ctrl+W, Ctrl+U, Ctrl+K | Cut a word, cut to the start of this line, or cut to its end |
| Alt+Backspace / Alt+D or Ctrl+Delete | Cut to the previous or next word boundary |
| Ctrl+Y | Restore consecutive word cuts together, including folded pastes |
| Ctrl+_ or Ctrl+X Ctrl+U | Undo the last draft edit. Alt+_ redoes it |
| Ctrl+D | Delete the next character or folded block. On an empty draft, exit while idle or press twice within three seconds to stop work and quit |

## Use Vim motions

With `/vim` enabled, Esc leaves insert mode. Use `j` and `k` to move
between lines, `dd`, `cc` and `yy` to delete, change or copy a line, and
`p` or `P` to put it back. A folded paste or image is one editable unit.
For example, `"adw` cuts a folded paste into register `a` and `"ap`
inserts it after the cursor. Use `u` to undo and `i` to resume typing.

Counts multiply across a Vim operator. For example, `2d3w` deletes six
words. Coder caps the combined count at 999 and limits repeated puts to
4 MiB per operation. Use `ciw` to change a word, `daw` to delete one
with surrounding space, or `diW` to delete a whitespace-delimited word.
The `f`, `F`, `t` and `T` motions search the current line. Use `gg` or
`G` to jump to the first or last line and `J` to join lines.

## Recall history and pick a model

Up and Ctrl+R recall the current conversation, then earlier inputs from
this folder, then other folders. The history includes up to 1,000 messages
from other sessions.

Alt+P opens the [model picker](models.md#which-models-appear-in-the-picker)
without losing your draft. Type to filter models and connections. Use ↑/↓
and Enter to choose a row, or Esc to cancel. Results appear as services reply.
It picks up edits to a matching custom profile's saved list, including
the legacy `connections.current` profile when there is no active ID.
The picker and `coder models` use the gateway's shared `api_base` for discovery, even
when a Claude model uses a separate `anthropic_api_base` for inference.
Changing protocols on the same gateway reuses the list. If the service lists models and
a typed name is missing, Coder offers close matches. You can use the typed
name anyway or press Esc to keep your current model.

## Run a command yourself

Type `?` on an empty draft for shortcut help. In Bash mode, prefix a
command with `!` to run it yourself and add its output to the next model
request. Use `!!` to keep the command and output out of model context.
In the full-screen terminal, both forms run immediately during a model
turn. Esc or Ctrl+C stops the foreground command and leaves the model
running. A completed `!` command shares text and exit status at the next
step. If the model finishes first, the output waits for your next message.
Filenames in this output do not attach images automatically. Manual
commands use temporary output storage. The terminal, shell environment,
hooks and files created by the command can still contain local data.
A leading space sends a command as literal text. For example, ` !pwd`
goes to the model, while `!pwd` runs locally when Bash is enabled.
The standalone `/voice off` command stays local even with a leading space.

---

[Chat in the terminal](terminal.md) · [Attach screenshots and paste text](images.md) · [Run a coding agent with Bash](agents.md)
