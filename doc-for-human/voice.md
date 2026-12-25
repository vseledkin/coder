# Voice input

[All guides](README.md)

Dictate a message instead of typing it. Coder recognizes speech on your
own computer with OpenAI's Whisper large-v3-turbo model. Audio never leaves
the machine and no account is needed.

## Turn voice mode on

Type `/voice` in the full-screen terminal. The first time, Coder explains
what it needs and asks before downloading anything:

```text
Download the 574 MB speech model now? y/enter yes · n/esc no
```

Press `y` to download `ggml-large-v3-turbo-q5_0.bin` to
`~/.coder/models/` (or `$CODER_HOME/models/`). The footer shows progress and
Esc stops the download. Run `/voice` again to resume it. Coder checks the
file's SHA-1 against the value whisper.cpp publishes before using it.

Once the model loads, the footer shows `voice · double space to talk`.
Voice mode stays on in later sessions until you run `/voice off`.

## Dictate

| Keys | Action |
|---|---|
| Space, Space (within 0.3 s) | Start recording. The first space is removed from the draft |
| Space, Space again | Stop and send the message |
| Enter | Stop and send the message |
| Esc or Ctrl+C | Cancel. The draft stays as it was |

A single space still types a space, so you can keep typing in voice mode.
While you record, the footer shows a blinking `● REC`, a level meter that
follows your microphone and the elapsed time. Recognized text appears in
the draft as you speak: phrases already closed by a pause in the normal
accent colour, the phrase still being recognized dimmed.

You can also end a dictation by voice. Say **готово**, **отправь** or
**send it** at the end of a phrase and pause; the word is removed and the
message is sent.

Whisper decodes whole windows rather than a live stream. Coder re-reads the
phrase you are saying about every two seconds and fixes it when you pause,
so the provisional words can change once before they settle. On a slow
CPU, the text can trail your speech; the final text is still complete.

## Settings

Add a `voice` object to `~/.coder/config.json`. Every field is optional.

```json
{
  "voice": {
    "language": "ru",
    "submit": true,
    "trigger": "double-space",
    "double_tap_ms": 300,
    "stop_words": ["готово", "отправь", "send it"],
    "silence_stop_ms": 0,
    "partial_ms": 2000,
    "pause_ms": 700
  }
}
```

| Field | Meaning |
|---|---|
| `language` | ISO code such as `ru` or `en`, or `auto` (default) to detect each phrase |
| `submit` | `false` inserts the text into the draft for editing instead of sending it |
| `trigger` | `double-space` (default) or `ctrl+space`, which starts and stops with one press |
| `double_tap_ms` | Longest gap between the two spaces, 100 to 1000 ms |
| `stop_words` | Words that end and send the dictation. `[]` turns them off |
| `silence_stop_ms` | End the dictation after this much silence, in ms. `0` (default) waits for a key |
| `partial_ms` | How often provisional text is refreshed. `0` shows text only after pauses |
| `pause_ms` | Silence that closes a phrase |
| `model_path` | Use another ggml Whisper model file |
| `model_url` | Download from these addresses (a string or a list) instead of the defaults |
| `helper` | Path to the `coder-voice` program |

## Requirements and troubleshooting

- Voice input needs the `coder-voice` helper next to `coder` or on your
  `PATH`. Build it with `cargo build --release -p coder-voice` (add
  `--features metal` on a Mac). Linux builds need `libasound2-dev`
  (`alsa-lib-devel` on Fedora) and CMake.
- On macOS the permission prompt comes from your terminal app, not from
  Coder. If you denied it, run `tccutil reset Microphone com.apple.Terminal`
  (or your terminal's bundle ID), quit the terminal with Cmd+Q and try again.
- There is no microphone over SSH or in containers. `/voice` reports that
  no input device was found.
- `CODER_VOICE_LOG=/tmp/voice.log` keeps the helper's diagnostics.

To check recognition without the terminal UI:

```sh
coder-voice transcribe --model ~/.coder/models/ggml-large-v3-turbo-q5_0.bin --language ru note.wav
```
