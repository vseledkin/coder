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

Coder checks the default model again before loading it, including at startup.
If the file is missing, run `/voice` to download it. If the checksum is wrong,
choose **Repair model** to download a replacement. The existing file stays
in place until the replacement passes verification. **Not now** or Esc
leaves the file untouched. Custom `voice.model_path` files are not checked
against the default checksum or offered automatic repair.

Once the model loads, the footer shows `voice · double space to talk`.
Voice mode stays on in later sessions until you turn it off. Type `/voice off`
(even with a stray leading space) or say **Turn voice mode off** during
dictation. Neither command sends or queues a message.

## Dictate

| Keys or speech | Action |
|---|---|
| Space, Space (within 0.3 s) | Start recording. The first space is removed from the draft |
| Say **Go go go** | Send the message up to the command, even in review mode |
| Say **Delete the last two words** | Remove two dictated words and keep recording |
| Say **Turn voice mode off** | Keep the draft without sending and disable voice mode |
| Space, Space again | Stop and send the message |
| Enter | Stop and send the message |
| Shift+Enter or Ctrl+J | Insert a newline without stopping |
| Esc or Ctrl+C | Cancel dictation and keep manual edits |

The transcript is editable while you record and while the footer says
`transcribing`. Move the cursor, correct words, paste, undo, or type normally.
A single space still types a space. New recognition results update the
unmodified part of the transcript without replacing your corrections.
Opening search, history, or the external editor ends dictation and keeps
what is visible, without sending it. To review after stopping, set
`"submit": false` and press Enter when you’re ready to send. The spoken
**Go go go** command still sends immediately.

While you dictate, a blinking 🎤 replaces the normal cursor. A spinner
appears while Coder finishes transcribing. Typing, moving the cursor or
pasting brings the normal cursor back without interrupting dictation.
The cursor blinks every half second even while the meter is moving.
Neither indicator is part of the message. If the microphone appears as a
box or disrupts spacing, set `"emoji_cursor": false` in `voice` for a
blinking ◉ instead.

The `● REC` footer shows elapsed time and eight volume readings per second
of audio. The current phrase is dimmed until a pause confirms it.

### Send by voice

Say **Go go go** while recording. For example, “Please review the parser.
Go, go, go! Ignore this part” sends **Please review the parser.** Coder
stops on the first recognized match, removes the command and all later
speech, and submits the edited draft once. No extra key or pause is needed
if a live recognition update catches the command.

- Capitalization and punctuation between words don’t matter. The three
  words can span pauses. “Cargo”, “going” and “go go” don’t trigger it.
- A trailing “go” or “go go” may stay hidden until you say another word or
  stop recording. If you only say the command, nothing is sent and your
  typed draft stays in place.
- Only recognized speech counts. Type or paste the phrase to include it
  literally. File transcription does not execute the command.

### Delete words or turn voice mode off

Say **delete the last word** or **remove last two words**. With either
verb, **the** is optional. Use English numbers from one through ninety-nine
or a positive number in digits (for example, **delete last 3 words**).
To remove one word, say **delete last word**.

Recording continues, so you can correct yourself mid-sentence. Say
“Review the old draft, delete last two words, new tests” to get
**Review the new tests**. You can also chain several edits before sending.

Only words from this recording are removed. Asking for more than you
dictated won’t touch earlier, typed or pasted text.

To keep your edited draft unsent, say:

- **Turn voice mode off** or **turn off voice mode**
- **Switch voice mode off** or **switch off voice mode**
- **Disable voice mode** or **voice mode off**

Short forms such as **turn voice off**, **turn off voice**, **switch voice off**,
**switch off voice** and **disable voice** also work.

The first **Go go go** or voice-off command wins. Later speech is ignored.
Only live speech triggers commands, never typing, pasting or file transcription.

Voice mode stays off until you run `/voice on`. Double-tap Space to resume
dictation.

Whisper still detects the language for each phrase without translating.
To add other stop phrases, set `voice.stop_words`, for example `["send it"]`.
Unlike **Go go go**, these must come at the end of a phrase and follow
`submit` rather than forcing a send.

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

`make install` builds the Rust implementation into `coder-voice`. Restart
Coder, run `/voice`, and approve any missing weights. Both networks run
locally after setup. Sending a message still sends its text to your provider.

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
    "trigger": "double-space",
    "double_tap_ms": 300,
    "stop_words": [],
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
| `submit` | `false` keeps ordinary stops in the editor. **Go go go** still sends |
| `trigger` | `double-space` (default) or `ctrl+space`, which starts and stops with one press |
| `double_tap_ms` | Longest gap between the two spaces, 100 to 1000 ms |
| `stop_words` | Additional stop phrases. `[]` (default) leaves the built-in commands active |
| `silence_stop_ms` | End the dictation after this much silence, in ms. `0` (default) waits for a key |
| `partial_ms` | How often provisional text is refreshed. `0` shows text only after pauses |
| `pause_ms` | Silence that closes a phrase |
| `model_path` | Use another ggml Whisper model file |
| `model_url` | Download from these addresses (a string or a list) instead of the defaults |
| `helper` | Path to the `coder-voice` program |

## Requirements and troubleshooting

- Voice input needs the `coder-voice` helper next to `coder` or on your
  `PATH`. From a checkout, `make install` installs both with Cargo. To add
  just the helper, run `make install-voice`. Both enable Metal on macOS.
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
