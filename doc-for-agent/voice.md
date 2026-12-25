# Voice input internals

User guide: [doc-for-human/voice.md](../doc-for-human/voice.md).

## Layout

| Part | Where | Role |
|---|---|---|
| Composer integration | `src/terminal/voice.rs` | `/voice`, double-tap trigger, footer meter, provisional text, submit |
| Setup dialog | `src/terminal/voice/setup.rs` | Consent, clickable buttons, download progress and cancellation |
| Rendering hooks | `src/terminal/view.rs` (`composer`, `footer`), `src/terminal/activity.rs` | Splice the partial at the cursor; redraw every 80 ms while animating |
| Helper binary | `voice/` (workspace member `coder-voice`) | Microphone, resampling, VAD, Whisper, model download |
| Model | `verification/Coder/Voice.lean` | Trigger and draft invariants, audited in `Audit.lean` |

The helper is a separate process so that ALSA/CoreAudio, ggml and
GPU libraries stay out of `coder`, the 0.6–1 GB model is released when voice
mode ends, and a native crash cannot end the session. `coder` finds it via
`voice.helper`, `CODER_VOICE_HELPER`, the directory of the running
executable, then `PATH`.

## Helper protocol

`coder-voice serve --model PATH [--sha1 HEX] [--language L] [--partial-ms N] [--pause-ms N]
[--silence-stop-ms N] [--stop-word W]... [--input-wav FILE] [--cpu]`

One JSON object per line. Nothing else is written to stdout; whisper.cpp logs
go to stderr, which `coder` discards unless `CODER_VOICE_LOG` names a file.

| stdin | Effect |
|---|---|
| `{"type":"start","prompt":"…"}` | Open the input and begin a dictation. `prompt` biases spelling |
| `{"type":"stop"}` | Close the input, decode what is left, emit `final` |
| `{"type":"cancel"}` | Close the input, discard, emit `cancelled` |
| `{"type":"quit"}` or EOF | Exit |

| stdout | Meaning |
|---|---|
| `ready` | Model loaded |
| `model_damaged` | Managed file failed the checksum before Whisper loaded. Close this helper and offer repair. |
| `recording` | Input open |
| `level {rms, voice}` | About 20 per second, from the ingest thread, so the meter moves while Whisper is busy |
| `partial {text, stable}` | Dictation so far; `text[..stable]` is committed and never changes |
| `final {text, reason}` | `stop`, `stop_word`, `silence`, `no_speech` or `limit` |
| `error {message, fatal}` | `fatal` means the helper exits |
| `progress {done, total}`, `downloaded` | From `coder-voice download` |

The terminal passes `--sha1` to `serve` for the managed model only. Custom
`voice.model_path` files are not compared against the managed checksum.
An I/O error or a decoder failure alone does not trigger repair. After
consent, repair uses the ordinary verified download and replacement path.

`coder-voice download --dest PATH --sha1 HEX URL...` tries each URL, resumes
`PATH.bin.part` with a Range request and renames only after the SHA-1
matches. `coder-voice transcribe --model PATH FILE.wav` decodes a file once.

## Pseudo-streaming

`voice/src/dictation.rs` is pure and counts time in samples, so its tests use a
fake engine and scripted VAD decisions. Earshot (pure Rust, 16 ms frames)
marks voiced frames. A phrase closes after `pause_ms` of silence and is
decoded once more with temperature fallback; its text is committed. While a
phrase is open it is re-decoded every `partial_ms` without fallback, and
only when no captured audio is waiting, so a slow CPU spends its time on
committed phrases. Phrases with less than 160 ms of speech are never sent
to Whisper, which hallucinates on silence; `text::clean` also drops known
silence hallucinations and bracketed markers. Stop words are matched as
whole trailing words after normalization (case, punctuation, ё→е).

Threads: stdin reader → main (owns the cpal stream) → ingest (convert, VAD,
levels) → dictation (Whisper). Control messages travel through the ingest
channel so `stop` always follows the last captured chunk.

## Composer rules

Checked in `Voice.lean` and the `terminal::voice::tests` Rust tests:

- During setup the modal consumes keyboard, mouse and paste events. Only
  approval starts a download. The pinned model size (574,041,195 bytes)
  supplies the total before the first event and when a mirror omits it.
  At 100% the helper still needs to verify the file.
- In `Ready`, a space types normally and remembers `(time, cursor after it)`.
  A second space within `double_tap_ms` at that cursor removes the first
  and starts recording. Any other key clears the pending tap.
- While `Recording` or `Finishing`, keys never edit the draft. A double
  space or Enter stops; Esc or Ctrl+C cancels and restores phase `Ready`.
- A `final` is applied only while a dictation is open, so a result that
  crosses a cancel is dropped. Text is joined to the draft with one space;
  with `submit` the composer's own Enter path sends it.
- Voice keys are skipped in vi normal mode, in prompts (history, search)
  and while a foreground shell runs.

## Model hosting and release

The default sources are the `models-v1` release asset of this repository,
then Hugging Face (`MODEL_URLS`). `scripts/publish-voice-model.sh` downloads
the file, checks the whisper.cpp SHA-1 and, with `--publish`, creates the
release. Publishing needs maintainer approval (see `AGENTS.md`). Git itself
cannot hold the file (GitHub rejects files over 100 MB); release assets may
be up to 2 GiB.

## Not done yet

- Release packaging of `coder-voice`: `scripts/dist.py`, the release
  workflow, the Homebrew formula and license notices for whisper.cpp, cpal
  and earshot. macOS signing may need the
  `com.apple.security.device.audio-input` entitlement under the hardened
  runtime; confirm on a signed build.
- CI does not build `voice/` yet (it needs ALSA headers and CMake).
- True hold-to-talk needs key release events (kitty keyboard protocol),
  which Coder does not request.
- No pinned SHA-256: whisper.cpp publishes SHA-1 only. Record the SHA-256
  printed by the publish script when the release exists.
- Recognition quality and latency of q5_0 on CPU-only Linux and on M-series
  Macs are not measured.
