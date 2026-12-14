# Freehand bug backlog

Keep reproducible reference defects separate from compatibility requirements.
Both entries below were reproduced on 2026-12-14 using a temporary copy of
`external/FreeHand-main/src`. No live clipboard or model was involved. They
are open upstream. This file tracks local findings only.

## FH-001 · Recall removes literal image markers

**Impact** · The editor can change the meaning of a prompt or corrupt a path.

`freehand/ui.py`, `Interactive.for_history`, removes all text matching the
image placeholder pattern after expanding file paths. An empty image table
is enough to reproduce the first case.

| Input | Freehand recall | Required behavior in Coder |
|---|---|---|
| `Explain [Image #1] notation` | `Explain notation` | Keep the literal text |
| Dropped file `/tmp/demo [Image #42].png` | `'/tmp/demo .png'` | Keep the complete path |

Coder removes only markers bound to a clipboard capture in the submitted
message. [Editor tests](src/terminal/tests/attachments.rs) check literal
markers, quoted paths, journal replay and cross-session recall.

## FH-002 · Later text can reuse a previous capture

**Impact** · A subsequent request can include image bytes the user did
not select for that request.

After `Interactive.add_image` returns `[Image #1]`, compose a message using
that token. Then compose `Explain [Image #1] notation` without another paste.
`Interactive.compose` selects the earlier capture again. The image table
survives until `forget_inputs` runs on a conversation change.

Coder moves the bytes out of the editor on submission. Literal text in
a later prompt or in a recalled row has no access to those bytes.
[Editor tests](src/terminal/tests/attachments.rs) exercise the same chat,
a new chat, identical history matches and returning to an unfinished draft.

## Reproduction

Run the following Python in a temporary copy of Freehand with its
`src` on `PYTHONPATH` and its terminal dependencies installed. It calls the
actual reference methods with an isolated editor state. A future fix should
preserve the first two strings and print an empty final list.

```python
from pathlib import Path
from types import SimpleNamespace
from freehand.ui import Interactive

ui = Interactive.__new__(Interactive)
ui.pastes, ui.images, ui.image_paths = {}, {}, {}
ui.agent = SimpleNamespace(cfg={})
ui.cwd = Path.cwd()
literal = "Explain [Image #1] notation"
print(ui.for_history(literal))
ui.image_paths[1] = "/tmp/demo [Image #42].png"
print(ui.for_history("[Image #1]"))
ui.image_paths.clear()
token = ui.add_image(b"\x89PNG\r\n\x1a\nfixture", "clipboard")
ui.compose(token)
print(ui.compose(literal)[1])
```
