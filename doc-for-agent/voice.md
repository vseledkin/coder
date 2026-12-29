# Voice input internals

[Agent guides](README.md)

User guide: [doc-for-human/voice.md](../doc-for-human/voice.md).
See the [inference measurements and experiments](voice-performance.md).

## Layout

| Part | Where | Role |
|---|---|---|
| Composer integration | `src/terminal/voice.rs` | `/voice`, recording controls, footer meter, provisional text, submit |
| Setup dialog | `src/terminal/voice/setup.rs` | Consent, clickable buttons, download progress and cancellation |
| Rendering hooks | `src/terminal/view.rs` (`composer`, `footer`), `src/terminal/activity.rs` | Highlight the live editor span; refresh at blink boundaries, 125 ms for recording and 80 ms for spinners |
| Helper binary | `voice/` (workspace member `coder-voice`) | Microphone, resampling, VAD, Whisper, model download |
| Model | `verification/Coder/Voice.lean` | Trigger and draft invariants, audited in `Audit.lean` |

The helper is a separate process so that ALSA/CoreAudio, ggml and
GPU libraries stay out of `coder`, model memory is released on idle
shutdown, and a native crash cannot end the session. `coder` finds it via
`voice.helper`, `CODER_VOICE_HELPER`, the directory of the running
executable, then `PATH`.

## Shared helper

[SharedVoice.lean](../verification/Coder/SharedVoice.lean) models one service
per effective user and canonical trusted Coder home on macOS and Linux.
Restore, enable and download completion check local prerequisites without
starting recognition. The first recording request takes `voice.lock` with
a nonblocking exclusive file lock. The client starts `coder-voice daemon HOME`
in its own process group with that descriptor on stdin and the first
Unix stream on stdout. The parent reaps the process without owning its
lifetime. The daemon checks the lock inode before binding a private socket
at `voice/service.sock` (short, home-specific private directory under
`/tmp` for long paths). Only the lock holder can replace a stale socket.

Each subsequent connection checks peer UID on both sides. The service
offers a versioned JSON-lines hello with a fresh boot and sequence ticket.
A null ticket means busy. The accepted client echoes the ticket in a
request with absolute model and input paths, managed checksum if applicable,
timing, language and only its configured bindings. Each event and Stop
uses that ticket. A connection lasts one dictation. Closing it cancels.
Do not send session data, other settings or a spelling prompt. The separate
acceptor refuses competing starts while the worker loads, records, decodes
or resets. There is no wait list or private recognition fallback.

The daemon retains one pair of weights. A changed file identity or checksum
policy drops the old pair before loading the next. Per-request channels
separate late audio. Close capture, reset isolation, join the workers and
discard decoder state before publishing a final. An error during cleanup
retires the service. The idle clock uses monotonic time and expires strictly
after 300,000 ms without an owner. Open terminals do not extend it.

`voiceShared` runs a 20-client launch race and handoff against the actual
socket service with scripted model events and a shortened timeout. It checks
process count, refused requests, cancellation drain, language-specific draft
and exit. The OS lock and device behavior remain implementation assumptions
of the proof. Exercise native inference separately using a synthetic
`CODER_VOICE_INPUT_WAV` and a disposable home with both weights.

## Standalone helper protocol

`coder-voice serve --model PATH [--sha1 HEX] [--language L] [--partial-ms N] [--pause-ms N]
[--silence-stop-ms N] [--commands-stdin] [--stop-word W]... [--input-wav FILE] [--isolate FILE] [--cpu]`

One JSON object per line. Nothing else is written to stdout; whisper.cpp logs
go to stderr, which `coder` discards unless `CODER_VOICE_LOG` names a file.

With `--commands-stdin`, read one configuration line **before** loading either
model. The caller writes only `{"commands":{"phrase":"stop_voice_input"}}` or,
when the property is absent, `{"stop_words":[]}` with any legacy suffixes.
Never send unrelated settings, or put the map in process arguments. Invalid
configuration emits a fatal error instead of starting with partial bindings.
Direct `serve` without this flag has no command bindings and still supports
`--stop-word`. The normal command stream follows:

| stdin | Effect |
|---|---|
| `{"type":"start"}` | Open the input and begin dictation. An explicit `prompt` is still accepted, but the composer never supplies one |
| `{"type":"stop"}` | Close the input, decode what is left, emit `final` |
| `{"type":"cancel"}` | Close the input, discard, emit `cancelled` |
| `{"type":"quit"}` or EOF | Exit |

| stdout | Meaning |
|---|---|
| `ready` | Model loaded |
| `isolation_damaged` | Inworld failed SHA-256. Offer repair for the isolator only. |
| `model_damaged` | Managed file failed the checksum before Whisper loaded. Close this helper and offer repair. |
| `recording` | Input open |
| `level {rms, voice}` | Eight per second of isolated audio, from the ingest thread, so the meter moves while Whisper is busy |
| `partial {text, stable}` | Replacement transcript and confirmed UTF-8 byte count after edits |
| `rewind {keep}` | Before a confirmed edit, retain at most `keep` locked dictated words (a word count, not a byte offset) |
| `final {text, reason}` | `stop`, `submit`, `review`, `cancel`, `voice_off`, `stop_word`, `silence`, `no_speech` or `limit` |
| `error {message, fatal}` | `fatal` means the helper exits |
| `progress {done, total}`, `downloaded` | From `coder-voice download` |

The terminal includes a managed checksum only for the default model. Custom
`voice.model_path` files are not compared against the managed checksum.
An I/O error or a decoder failure alone does not trigger repair. After
consent, repair uses the ordinary verified download and replacement path.

`coder-voice download --dest PATH --sha1 HEX URL...` tries each URL, resumes
`PATH.bin.part` with a Range request and renames only after the SHA-1
matches. `coder-voice transcribe --model PATH FILE.wav` checks the same minimum
amount of detected speech before decoding a file once.

## Required local isolation

`make install` includes `coder-voice` alongside `coder` and `coder-scope`. The helper implements
[Inworld Voice Isolator v1 realtime](https://github.com/inworld-ai/voice-isolator)
in Rust. It shares the GGML primitives provided by `whisper-rs` with Whisper.
There is no separate inference service or worker executable.

`coder-voice download-isolator --dest PATH` fetches the pinned official
`denoiser_realtime.safetensors` with resume and SHA-256 verification. Both
`serve` and `transcribe` take `--isolate FILE`, defaulting to that filename
beside the Whisper model. The composer always passes the managed path. It
asks separately for each missing file, never downloads on startup, and
never sends unisolated audio to Whisper.

`voice/src/isolation.rs` converts to mono 48 kHz and uses a 2048-point Hann
STFT with a 480-sample hop. `isolation/graph.rs` builds seven alternating
transformer and Mamba blocks over time and 46 frequency bands. Each batch
contains 16 frames, with two frames of look-ahead. Temporal attention uses
a 1200-frame causal window. Rust applies the mask and bounded complex
correction and reconstructs audio with normalized overlap-add. A low-pass
filter decimates the isolated stream to 16 kHz before Earshot. Stop flushes
the last samples; cancel discards them. Neither carries over model state.

To exercise a local checkpoint without microphone or network access:

```sh
CODER_TEST_ISOLATOR="${CODER_HOME:-$HOME/.coder}/models/denoiser_realtime.safetensors" \
  mise exec -- ./scripts/mbx-cargo test --locked -p coder-voice streaming_rates_cancel_and_flush -- --ignored
```

`matches_inworld_realtime_reference` additionally takes `CODER_TEST_MIX`
and `CODER_TEST_REFERENCE`, WAV files containing input and the independently
computed 48 kHz mono output with the default two-frame look-ahead.

## Encoder reuse

Build from the repository with CMake ≥3.19. `.cargo/config.toml` supplies
`CMAKE_PROJECT_whisper.cpp_INCLUDE` only for the whisper.cpp CMake project.
`voice/native/whisper.cmake` verifies both upstream translation units by
SHA-256 (the Metal unit only on Metal builds) and compiles private copies.
It does not change the Cargo registry. Review the corresponding upstream
code and run the comparison again when changing either pin. `make install-voice`
keys its target directory on this include, because Cargo does not track the
file as a `whisper-rs-sys` build input. For direct Cargo development after
changing the include, use fresh target and build directories.

Automatic detection computes the encoder and cross-attention K/V for audio
window zero. The hook reuses those tensors for the first decode only, when
both contexts are default, offset is zero and no encoder, progress or abort
callback can intervene. Explicit languages, subsequent windows and a new
`full()` call always run their own encoder. It does not cache padding or
assume a language on the next phrase. The second hook changes only the
Metal compiler's capability test, preserving its unsupported-device fallback.

Compare detected language, token IDs and timestamps against the original
path by registering a harmless progress callback on a second Whisper state.
Use a WAV of speech longer than one second. Both states receive exactly the
same isolated PCM. No microphone is used. Do not assert timing in CI.

```sh
models="${CODER_HOME:-$HOME/.coder}/models"
CODER_TEST_WHISPER="$models/ggml-large-v3-turbo-q5_0.bin" \
CODER_TEST_ISOLATOR="$models/denoiser_realtime.safetensors" \
CODER_TEST_MIX=/path/to/speech.wav \
  mise exec -- ./scripts/mbx-cargo test --locked -p coder-voice --features metal \
    automatic_decode_matches_two_pass_baseline -- --ignored --nocapture
```

Omit `--features metal` to test a CPU build. For a comparison with the
unmodified dependency, build `6692784` separately and compare the same WAVs
with the same models. See [the measurements](voice-performance.md).

## Pseudo-streaming

`voice/src/dictation.rs` is pure and counts time in samples, so its tests use a
fake engine and scripted VAD decisions. Earshot (pure Rust, 16 ms frames)
marks voiced frames. A phrase closes after `pause_ms` of silence and is
decoded once more with temperature fallback; its text is committed. While a
phrase is open it is re-decoded every `partial_ms` without fallback, and
only when no captured audio is waiting, so a slow CPU spends its time on
committed phrases. Phrases with less than 160 ms of speech are never sent
to Whisper, which hallucinates on silence; `text::clean` also drops
bracketed markers and long, punctuated short-word loops without a phrase blacklist.
The composer does not inject folder names or coding vocabulary. Neither
partials nor committed phrases feed back into decoding after a pause, to
limit [repetition loops](https://github.com/openai/whisper/blob/main/whisper/transcribe.py).
Whisper detects each phrase by default and never translates. Additional
`stop_words` are opt-in suffixes. They use Unicode word boundaries, lowercase
and NFC without stripping accents. `voice/src/spacing.rs` applies the same Unicode
line-break classes to both phrase joins and insertions into the draft.

Standalone threads: stdin reader → main (owns the cpal stream) → ingest (convert, VAD,
levels) → dictation (Whisper). Control messages travel through the ingest
channel so `stop` always follows the last captured chunk. The meter groups
2,000 samples at 16 kHz (125 ms) and carries any remainder into the next
reading. Speech detection and dictation still receive every 256-sample
frame. Isolation is batched, so consecutive readings may arrive together.

## Spoken commands

`src/default-config.json` is a first-write template, not a runtime default.
All user settings writers call `settings_for_update` under `config.lock`.
Explicit voice startup materializes the template if the file is absent, so
recognition reads exactly what the user can edit. Do not merge the template
into existing files or silently migrate old English commands. An explicit
empty map suppresses legacy suffixes as well.

`voice/src/commands.rs` compiles [the configured actions](../doc-for-human/voice.md#spoken-commands)
into a Unicode word trie per recording request or standalone serve process. Normalize both sides with lowercase
and NFC. Reject normalized collisions, empty keys, unknown values, and counts
other than positive decimal `usize` values. Counts come only from action
strings; there is no spoken-number parser, arbitrary code or second model.

Replay raw committed phrases plus the current decode, never the rendered
preview. This avoids double deletions and synthesized commands. Match left to
right, longest complete phrase first. Defer ambiguous suffixes on previews;
a pause can confirm a shorter complete binding. Restore unfinished phrases
on ordinary Stop. Standalone `transcribe` never runs the scanner.

- `delete_N_words` saturates at the available dictated words and continues.
  Use original word offsets to preserve spelling and punctuation.
- First terminal match ends the decode, even on a partial. Drop it and all
  subsequent speech. `submit` explicitly sends; `review` overrides automatic
  submission once; `cancel` discards owned speech without sending a second
  cancel request; `voice_off` keeps the draft and uses local `/voice off`.
- `rewind` precedes a confirmed partial or final only for newly completed
  deletions. It shortens the locked prefix if necessary, leaving typed and
  pasted bytes alone. Provisional revisions do not move that anchor. Cancelled
  and stale recordings cannot apply a rewind. The following snapshot replaces
  the live tail; `keep` is not an instruction to delete again.

`Voice.Edit` proves the word-level rules. `voiceBindings` compares config creation,
removal, reassignment, review and cancellation. `voiceCommands` compares the real
scanner and composer against Lean for deletion, command order, aliases and
near misses. Helper tests separately cover VAD pauses, partial revisions,
Unicode byte boundaries, and manual Stop.

## Composer rules

Checked in `Voice.lean` and the `terminal::voice::tests` Rust tests:

- `voice_status` reflects the live session, not the saved startup preference.
  Show `voice off` (dim), `voice on` (ok), or `voice muted` (warning) before
  Bash in the ordinary footer. Keep this separate from the optional key hint.
  `voiceStatus` checks the rendered label and theme ink; `sessionEconomics`
  checks the complete row including cost, cache ratio and permissions.
- `view::composer` renders `[on, off, mute, unmute]` in the theme’s dim color
  after an exact `/voice `, without editing the draft or moving the cursor.
  `voiceOptions` checks the rendered cells. Only show argument completions
  after a prefix, so the hint is not an implicit selection.
- `/voice mute` cancels this terminal’s request and blocks recording triggers.
  `/voice unmute` returns to `Ready`, not `Recording`. Neither writes
  `voice.enabled`. Detach visible text before muting or disabling voice and
  ignore stale finals. `voiceControls` and `voiceMute` check these transitions
  against `Voice.Control`.
- During setup the modal consumes keyboard, mouse and paste events. Only
  approval starts a download. The pinned model size (574,041,195 bytes)
  supplies the total before the first event and when a mirror omits it.
  At 100% the helper still needs to verify the file.
- `display_draft` previews pending spaces at the cursor without modifying
  the draft, speech ranges or undo history. `voiceSpaceDraft` checks Undo
  after a partial between taps. Commit ordinary spaces before the next edit
  or on timeout. With the default trigger a second tap removes the preview
  but does not start or stop the helper
  until the next non-space key or the `double_tap_ms` deadline passes. A third
  tap within that window toggles mute without starting or sending. While
  muted, finishing, or using `ctrl+space`, the first two spaces become literal
  unless a third arrives. Hold racing finals until the gesture resolves;
  discard them on mute. Esc, paste and changing drafts clear pending gestures.
  `voiceSpaces` compares the state and visible draft after each step with Lean.
- During recording, the active shortcut or plain Enter stops dictation.
  Repeated Enter during final decoding cannot send early. The other editor
  keys, modified Enter and paste take their usual paths in both phases.
- `Voice::cursor` uses the existing animation refresh and the recording start
  time. `view::composer` reserves two cells for 🎤 (or ◉) during both halves
  of the 500 ms blink. Ratatui hides the native cursor when no frame cursor
  is set, including the blank half. The cursor is a separate display span,
  never an edit. A key routed to the editor or a paste restores the native
  cursor immediately. While recording or finishing, alternate its visibility
  every 500 ms from the last edit, independently of meter redraws. The hidden
  frame adds no cells. Other phases leave blinking to the terminal.
  `voiceCursor` records the glyph and visibility at the blink boundaries.
- `src/terminal/voice/live.rs` tracks speech-owned byte ranges in the draft
  and undo snapshots. Edits through the live span lock the visible wording.
  Revisions resume after that prefix or its Unicode word count if the decoder
  rewrote it. Esc or Ctrl+C removes only speech-owned bytes. Switching drafts
  detaches without submitting the visible text or targeting a new prompt.
- A `final` applies only to an open recording, after any pending `cancelled`
  acknowledgments. A nonempty `submit` final uses the ordinary Enter path
  even if `voice.submit` is false, without changing the setting. Ordinary
  stops honor the setting. An empty spoken prefix never sends an existing draft.
  `voiceSubmit` compares the scanner and terminal send buffer with Lean, including
  duplicate and stale finals. `voiceEdits` checks live edits as code points.

## Model hosting and release

The default sources are the `models-v1` release asset of this repository,
then Hugging Face (`MODEL_URLS`). `scripts/publish-voice-model.sh` downloads
the file, checks the whisper.cpp SHA-1 and, with `--publish`, creates the
release. Publishing needs maintainer approval (see `AGENTS.md`). Git itself
cannot hold the file (GitHub rejects files over 100 MB); release assets may
be up to 2 GiB.

## Release packaging

`make dist` builds the CLI and helper together for Apple Silicon (Metal)
and GNU Linux ARM64 or x86-64 (CPU). Neither speech model ships in the
archive. Linux builds need ALSA headers, CMake and libclang. Follow the
[signing and microphone checks](release.md#3-prepare-the-three-native-archives)
before publishing. File transcription cannot verify microphone permission.

## Not done yet

- True hold-to-talk needs key release events (kitty keyboard protocol),
  which Coder does not request.
- No pinned SHA-256: whisper.cpp publishes SHA-1 only. Record the SHA-256
  printed by the publish script when the release exists.
- Broad recognition quality and latency testing on CPU-only Linux and
  across different Apple Silicon generations.
