# Voice input

[All guides](README.md)

Dictate and type in the same message. Coder recognizes speech on your
own computer with OpenAI's Whisper large-v3-turbo model. Audio never leaves
the machine and no account is needed.

## Turn voice mode on

Type `/voice` in the full-screen terminal. If a required model is missing,
Coder opens a dialog showing its size, where it will be saved and
how audio is handled. Nothing downloads until you confirm.

- Click **Yes, download**, press `Y`, or press Enter on the selected button.
  Use Tab or ←/→ to switch buttons. Choose **Not now**, `N` or Esc to dismiss.
- The dialog shows a progress bar, percentage and MB downloaded. Click
  **Cancel** or press Esc to stop. Run `/voice` again to resume.

The two downloads require separate approval. Whisper large-v3-turbo is
574 MB. Inworld Voice Isolator v1 realtime is 233 MB. Coder checks the
Whisper file against the SHA-1 published by whisper.cpp before
loading it. By default, the file is `ggml-large-v3-turbo-q5_0.bin` in
`~/.coder/models/` (or `$CODER_HOME/models/`).

Coder checks the default model when it loads the weights for dictation.
If the file is missing, run `/voice` to download it. If the checksum is wrong,
choose **Repair model** to download a replacement. The existing file stays
in place until the replacement passes verification. **Not now** or Esc
leaves the file untouched. Custom `voice.model_path` files are not checked
against the default checksum or offered automatic repair.

Type `/voice` followed by a space to see `/voice [on, off, mute, unmute]`.
The dimmed list, including its brackets, is a hint only. Start typing an
option to narrow the completions.

- `/voice on` and `/voice off` change the saved preference. You can also
  configure `disable_voice_mode` to turn voice mode off by voice.
- `/voice mute` blocks shortcuts in this terminal. The idle timer still runs.
  `/voice unmute` restores the shortcuts without starting a recording.
  Neither command changes your saved preference.

### Sharing voice across terminals

Terminals using the same account on this computer and the same Coder home
share one local speech helper. Enabling voice checks for the model files.
The first recording shortcut starts the helper. Wait for **REC** before
speaking. While the model loads, Esc, Ctrl+C, Enter or the shortcut again
cancels the request and leaves the draft unsent.

For example, two terminals can show these messages at the same time:

```text
Terminal A    ⠋ Loading voice model…  esc cancels
Terminal B    Voice in use by another Coder session · try again
```

Only one terminal can dictate at a time. If you see **Voice in use**, wait
until the other terminal has finished transcribing, then press the shortcut
again. Nothing is queued. Only the terminal that started the recording sees
its audio levels and text. Closing it cancels that recording. Muting or
turning voice off leaves other running terminals alone. On and off still
change the saved default for future sessions.

After five minutes without dictation the helper exits, even with terminals
open. The next recording starts it again. Switching model files also causes
a fresh load. Each recording uses the requesting terminal’s language and
spoken commands. If the helper stops unexpectedly, check your visible draft
and press the shortcut again. Coder never retries a recording automatically.
After an upgrade, restart older Coder terminals to retire their private helpers.

## Dictate

The footer shows `voice off`, `voice on`, or `voice muted` just before the
Bash indicator, even when the shortcut hint does not fit. `voice on` means
ready, not recording. Look for `REC` during capture. On very narrow screens,
the model, Bash permission and cost take priority over the voice label.

Tap **Space twice** to start or stop dictation. Tap **Space three times** to
mute or unmute. Coder waits briefly after the second tap so a triple tap
never starts or sends a dictation. The default gap is 0.3 seconds between
successive taps. Muting keeps the visible draft unsent. Unmuting leaves
the microphone idle.

| Keys or speech | Action |
|---|---|
| Space, Space | Start recording |
| Space, Space, Space | Mute or unmute without sending |
| Say **Go go go** (if configured) | Send the message up to the command, even in review mode |
| Same shortcut again | Stop and send, or keep the draft if `submit` is `false` |
| Enter | Stop and send the message |
| Shift+Enter or Ctrl+J | Insert a newline without stopping |
| Esc or Ctrl+C | Cancel dictation and keep manual edits |

The transcript is editable while you record and while the footer says
`transcribing`. Move the cursor, correct words, paste, undo, or type normally.
A single space appears immediately. Double and triple Space shortcuts leave
no spaces in the draft or its undo history. Spaces you typed before the
shortcut stay in place. New recognition results update the
unmodified part of the transcript without replacing your corrections.
Opening search, history, or the external editor ends dictation and keeps
what is visible, without sending it. To review after stopping, set
`"submit": false` and press Enter when you’re ready to send. A configured
`submit_voice_input` command still sends immediately.

While you dictate, a blinking 🎤 replaces the normal cursor. A spinner
appears while Coder finishes transcribing. Typing, moving the cursor or
pasting brings the normal cursor back without interrupting dictation.
The cursor blinks every half second even while the meter is moving.
Neither indicator is part of the message. If the microphone appears as a
box or disrupts spacing, set `"emoji_cursor": false` in `voice` for a
blinking ◉ instead.

The `● REC` footer shows elapsed time and eight volume readings per second
of audio. The current phrase is dimmed until a pause confirms it.

### Spoken commands

When Coder creates `~/.coder/config.json` (or `$CODER_HOME/config.json`), it
includes just one binding: `"go go go": "submit_voice_input"`. For example,
“Review the parser. Go, go, go! Ignore this part” sends **Review the parser.**

**Existing files are not upgraded.** To enable spoken commands, edit
`voice.commands` in your file. Choose phrases in any language. You can
rename, remove or reassign any phrase, including “go go go”. For example:

```json
{
  "voice": {
    "commands": {
      "go go go": "submit_voice_input",
      "отправляй": "submit_voice_input",
      "let me review": "stop_voice_input",
      "never mind": "cancel_voice_input",
      "stop listening": "disable_voice_mode",
      "oops": "delete_1_words",
      "scratch that": "delete_10_words",
      "big mistake": "delete_56_words"
    }
  }
}
```

| Action | What happens |
|---|---|
| `submit_voice_input` | Send the edited message once, even if `submit` is false. If no dictated words remain, keep the typed draft unsent. |
| `stop_voice_input` | Stop recording and keep the edited draft without sending. |
| `cancel_voice_input` | Discard this dictation and keep manual edits. |
| `disable_voice_mode` | Keep the draft unsent and turn voice mode off until `/voice on`. |
| `delete_N_words` | Delete up to N preceding words from this recording and continue listening. Typed and pasted text is protected. |

The count belongs in the action, not the speech. Use a positive decimal
integer, such as `delete_2_words`. With the example above, “Review the old,
oops, new tests” becomes **Review the new tests**. No English phrases or
number words have special meaning.

Only live recognized speech counts, never typing, pasting or file transcription.
Coder matches whole words, ignoring case and punctuation between words. A
phrase can span pauses. A partial match may stay hidden until you continue or
stop. If two phrases start alike, the longest complete match wins; a pause can
confirm the shorter one. The first command that ends recording discards its
trigger and everything after it. Choose distinctive phrases to avoid accidental
sends.

Restart voice mode with `/voice off` and `/voice on` after editing. Missing
`commands` or `"commands": {}` means no bindings. Older files without
`commands` can still specify `voice.stop_words`: these match only at phrase
endings and follow `submit`. Use `{}` to disable those too. Unknown actions,
invalid counts, empty phrases and duplicate normalized phrases prevent voice
startup until corrected.

Whisper decodes whole windows rather than a live stream. Coder re-reads the
phrase you are saying about every two seconds and fixes it when you pause,
so the provisional words can change once before they settle. On a slow
CPU, the text can trail your speech; the final text is still complete.

## Offline noise suppression

Voice input always isolates foreground speech **before** detecting speech
and running Whisper. The [Inworld v1 realtime checkpoint](https://huggingface.co/inworld/voice-isolator)
is stored in `~/.coder/models/denoiser_realtime.safetensors` (or under
`$CODER_HOME/models`). Coder checks its SHA-256 before use and offers repair
on a checksum mismatch. A missing or unusable isolator stops voice input;
there is no bypass, including when you select a custom Whisper model.

After installing the helper, restart Coder, run `/voice` and approve any
missing model downloads. Both models run locally after setup. When you submit
a message, its text goes to your provider.

Noise suppression can remove quiet speech. If Whisper frequently guesses
the wrong language, set `language` to its ISO code instead of `auto`.

## Settings

Add a `voice` object to `~/.coder/config.json`. Every field is optional.

```json
{
  "voice": {
    "language": "auto",
    "emoji_cursor": true,
    "submit": true,
    "double_tap_ms": 300,
    "commands": { "go go go": "submit_voice_input" },
    "silence_stop_ms": 0,
    "partial_ms": 2000,
    "pause_ms": 700
  }
}
```

| Field | Meaning |
|---|---|
| `language` | ISO code such as `ru` or `en`, or `auto` (default) to detect each phrase |
| `emoji_cursor` | Use 🎤 instead of ◉. Defaults to `true` except when `TERM` is `linux` or `dumb` |
| `submit` | `false` keeps ordinary stops in the editor. `submit_voice_input` still sends |
| `trigger` | `double-space` (default) or `ctrl+space` for start/stop. Triple Space toggles mute with either setting |
| `double_tap_ms` | Longest gap between successive taps, 100 to 1000 ms |
| `commands` | [Spoken phrases and actions](#spoken-commands). `{}` disables all spoken controls |
| `silence_stop_ms` | End the dictation after this much silence, in ms. `0` (default) waits for a key |
| `partial_ms` | How often provisional text is refreshed. `0` shows text only after pauses |
| `pause_ms` | Silence that closes a phrase |
| `model_path` | Use another ggml Whisper model file |
| `model_url` | Download from these addresses (a string or a list) instead of the defaults |
| `helper` | Path to the `coder-voice` program |

## Requirements and troubleshooting

- Voice input needs the `coder-voice` helper next to `coder` or on your
  `PATH`. From a checkout, `make install` includes the voice helper. To add
  just the helper, run `make install-voice`. Both enable Metal on macOS.
  For the 0.1.3 Homebrew package, upgrade the full formula and check
  `coder-voice --version`. Linux requires the ALSA runtime. On macOS,
  allow microphone access for the terminal when prompted.
  Install matching versions of both programs for shared voice.
  Building needs CMake, plus pkg-config and `libasound2-dev` on Linux
  (`alsa-lib-devel` on Fedora). Check `~/.cargo/bin/coder-voice --version`.
- On macOS the permission prompt comes from your terminal app, not from
  Coder. If you denied it, run `tccutil reset Microphone com.apple.Terminal`
  (or your terminal's bundle ID), quit the terminal with Cmd+Q and try again.
- There is no microphone over SSH or in containers. `/voice` reports that
  no input device was found.
- `CODER_VOICE_LOG=/tmp/voice.log` keeps the helper's diagnostics.

To check recognition without the terminal UI:

```sh
coder-voice transcribe --model ~/.coder/models/ggml-large-v3-turbo-q5_0.bin --language auto note.wav
```
