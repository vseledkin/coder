# Local voice inference: 2× speed investigation

[Agent guides](README.md)

The target is **half the inference time for each model**, at unchanged
recognition quality and without increasing the delay before editable text
appears. Whisper meets the throughput target on the tested M5 Pro with
language detection enabled. Isolation is faster but still short of 2×.

## Full-context implementation vs. `6692784`

The current helper keeps the full 30 s context, detects each phrase's
language and reuses only the **same call's** first encoding. No silence
prefix, detected language, encoder output or transcript is cached across
recordings. The Metal probe uses 16×16. Shared isolation projections fold
contiguous positions into one matrix product without changing the 16-frame
batch, F32 weights, attention history or look-ahead. See the
[backend build and regression test](voice.md#encoder-reuse).

Release builds on the same Apple M5 Pro with the same weights, Rust 1.100.1,
20 ms input chunks and models already loaded. For each clip, discard the
first of four calls, take the median of the next three and sum those medians.
The speaker fixtures are synthetic, not live microphone recordings.

| Stage | Paired input | Baseline | Optimized | Ratio |
|---|---|---:|---:|---:|
| Whisper only, automatic language, identical saved PCM | 9 clips | 8,175 ms | 2,533 ms | 3.23× |
| Whisper after each build's isolation | 9 clips | 8,175 ms | 2,351 ms | 3.48× |
| Inworld + spectral processing + conversion | Clean and noisy Russian | 2,483 ms | 1,809 ms | 1.37× |

As a control, we alternated baseline → optimized → optimized → baseline
on clean and noisy versions of the same 4.35 s phrase. Discarding each
process's first run per clip left eight samples per clip per build. The
sum of the two medians improved **3.35×** for Whisper and **1.30×** for
isolation. All texts, language IDs and segment timestamps still matched.

| Noisy clip, warmed | Baseline | Optimized |
|---|---:|---:|
| Isolation + resampling | 1,186 ms | 916 ms |
| Automatic Whisper decoding | 879 ms | 263 ms |

These are **stage** times, not an end-to-end latency claim. The fixed-PCM
run isolates Whisper changes from differences in GGML arithmetic. For the
second run the entire pipeline, including the flattened Rust projections,
was active. The isolation stage was timed repeatedly only on the two Russian
clips. The noisy fixture's relative waveform error against the independent
reference was 0.4723% (below the existing 2% limit).

- All nine clips matched baseline text, language IDs and segment times on
  every run: Russian, French, Japanese, German, Mandarin, a short greeting,
  a longer sentence and two noisy variants. This includes the baseline's
  mistakes. Silence produced no text.
- Three provisional decodes and two explicit-language decodes matched. An
  explicit language already skips detection, so does not benefit from reuse.
- A separate 35.9 s recording matched all eight segments across the window
  boundary. A CPU-only control on clean Russian also matched. Single runs
  on these edge cases are correctness checks, not throughput estimates.
- A diagnostic build recorded successful `whisper_encode_internal` offsets
  in 10 ms units: `[0]` for both automatic and explicit short-form recognition,
  `[0, 2698]` for the long clip. These matched `Coder.Voice.encoderPasses`
  using the stock window boundary. The counter was not in the timed builds.
- A temporary `make install-voice` installation matched the stock texts on
  clean and noisy Russian, Japanese, the multi-window recording and silence.

## Earlier exploratory measurements

The following experiments preceded implementation. In particular, short
contexts, altered timestamps, F16 weight conversion, larger batches and
unsafe layout changes are **not enabled**.

Apple M5 Pro, release builds, Metal, Rust 1.100.1, `whisper-rs` 0.16.0
and `whisper-rs-sys` 0.15.0. Both models stay resident. No microphone or
network access. Times are wall-clock medians after excluding the first run
of each fixture. There were 2–4 timed repeats per variant, so treat these
as screening measurements, not a latency guarantee.

The baseline used the pinned Inworld F32 weights, a 16-frame block and
multilingual Whisper large-v3-turbo Q5_0 with automatic language detection.
For the 4.35 s noisy speech sample, 69,604 samples reached the recognizer.
The baseline and 2× thresholds were:

| Stage | Baseline | Target |
|---|---:|---:|
| Isolation, spectral processing, resampling and flush | 1,182 ms | ≤591 ms |
| Whisper, including language detection | 862 ms | ≤431 ms |

These stages overlap in live use. Adding the two measurements does not
predict stop-to-text latency. Model load, download, microphone pacing,
VAD and the pause timer are not included.

## Isolation

| Experiment | Warm time | Speedup | Relative RMS error vs. reference |
|---|---:|---:|---:|
| Existing graph | 1,182 ms | 1.00× | 0.4724% |
| F16 matrix weights only | 1,140 ms | 1.04× | 0.4726% |
| Flatten shared linear projections only | 1,035 ms | 1.14× | 0.4724% |
| Both, 16 frames | 1,007 ms | 1.17× | 0.4726% |
| Both, 32 frames | 889 ms | 1.33× | 0.4724% |
| Both, 64 frames | 890 ms | 1.33× | 0.4724% |
| Both, 32 frames, explicit F16 activation casts | 1,046 ms | 1.13× | 0.4723% |

In `voice/src/isolation/graph.rs`, reshape each contiguous shared projection
input from `[width, length, batch]` to `[width, length × batch]` before
`ggml_mul_mat` and reshape back before bias. Do **not** flatten the
independently trained band heads. The half-weight experiment converted only
matrix tensors with both leading dimensions ≥32 at upload. It retained the
original checkpoint, temporal state, attention window and output format.
Moving to 32 frames costs up to another 160 ms of input buffering; 64 frames
costs another 480 ms over baseline without a throughput gain.

To estimate costs, the diagnostic graph executed one operator class five
times in place of once with the same inputs, preserving the other nodes.
Divide excess time over the 889 ms control by four. These are marginal
estimates, not additive GPU counters: cache reuse, fusion and scheduling
can change. All outputs passed the same independent waveform check.

| Class | Approximate cost per clip |
|---|---:|
| 74 shared matrix products | 407 ms |
| 116 contiguous copies | 165 ms |
| 9 Mamba scans | 153 ms |
| 8 flash attention operations | 18 ms |
| 3 band-specific products | 7 ms |

The next targets are matrix throughput and layout. Keep views strided where
GGML supports them and fuse the remaining transpose/pack operations with
their producers. Shortening the causal attention window is a poor trade:
even eliminating the measured attention cost cannot close the gap.

## Recognition

Whisper's `whisper_full_with_state` calls language auto-detection **before**
applying `params.audio_ctx`. `whisper_lang_auto_detect_with_state` runs the
encoder, then normal decoding runs it again. Thus a reduced window affects
the first and later calls differently. Test fresh state separately, including
short-to-long and long-to-short transitions. Do not cache a guessed language
across phrases to make a benchmark faster.

- `audio_ctx = 384`: invalid output and language switches on clean speech.
- `512` alone: repeated the clean Russian and Japanese sentences twice.
- `768` alone: about 419 ms on clean Russian versus 856 ms with the full
  window. `1024` took about 554 ms.
- `512` with `single_segment = true` and `no_timestamps = true`: 278 ms
  warm on clean Russian (3.08×); 610 ms on the first call (1.43×). Matched
  the clean synthetic Russian, Japanese, Mandarin, German and French
  transcripts. Also matched a 1.03 s greeting and an 8.97 s French clip.
  **The noisy transcript changed and remained incorrect.** The baseline
  was not ground truth for that clip. The 768-frame single-segment trial
  had the same problem. These tests do not establish equivalent quality.

512 encoder positions represent about 10.24 s, not 30 s. Never apply that
limit blindly to a longer utterance. Investigate a bounded fast path for
provisional text first. For final results, reuse a single encoding for
language detection and decoding if the backend exposes that operation;
retain full context until an accuracy gate passes.

## M5 Metal capability check

The stock build logged `has tensor = false` despite running on Metal.
Replaying GGML's capability probe with verbose compiler diagnostics gave
`At least one of M or N must be a multiple of 16`. In the bundled
`whisper.cpp/ggml/src/ggml-metal/ggml-metal-device.m`, the F16 and BF16
probes use `matmul2d_descriptor(8, 8, dynamic_extent)` and a 4×4 destination.
The initial experiment with a 16×16 probe and matching destination passed the
check (`has tensor = true`). This changed the capability test, not the
model architecture. The current build applies that correction to a private
build-tree copy. The Cargo registry stays untouched. Prefer a pinned
upstream fix when available.

The same research binary was run with and without
`GGML_METAL_TENSOR_DISABLE=1`, holding 32-frame batching, F16 weights,
flattened products, full Whisper context and the noisy WAV fixed:

| Backend | Isolation | Whisper | Waveform error |
|---|---:|---:|---:|
| Tensor API off | 900 ms | 846 ms | 0.4724% |
| Tensor API on | 756 ms | 500 ms | 0.4724% |

Both emitted the same transcript, including the baseline's errors. A
separate run with tensors enabled measured 741 and 483 ms respectively.
With the tensor API and the 512-position single-segment experiment,
Whisper reached **150 ms** on the noisy sample but changed the words.
Even the less aggressive 1024- and 1280-position trials (357 and 384 ms)
changed the noisy transcript. Do not describe these as quality-neutral wins.

## Layout experiment and decision

With the 16×16 probe, 32-frame batches and half weights, keeping strided
views for Q/K/V head permutations and parts of the Mamba input reduced the
warm isolation median to **736 ms (1.61×)**. Relative waveform error stayed
at 0.4724%. Without the tensor API this same layout took 846 ms. The 736 ms
result varied from 659 to 742 ms across four timed runs, so the difference
from 756 ms is not conclusive. A follow-up removing additional copies
at transpose and concatenation boundaries hit a GGML contiguity assertion.
Reject it. Use the backend's actual stride requirements, not just compatible
shapes. A final stock baseline rerun measured 1,162 ms.

**No exploratory configuration passed both 2× targets at unchanged quality.**
Prioritize an upstream-compatible Metal probe fix, then optimize the shared
projections at the existing 16-frame latency. Another 145 ms per clip would
have to come off even the fastest measured isolation median. Profile the
remaining copies and selective scans with GPU counters before rewriting
kernels. Keep the context and batch experiments out of production.

## Reproduction and acceptance

1. Use a separate checkout and build directories. Build `coder-voice` with
   the pinned toolchain and locked dependencies, `--release --features metal`.
   Keep the stock run as a control. Log the Metal device, `has tensor`,
   clock conditions if available and the actual weights. Do not compare
   a debug baseline against a release candidate.
2. A timing harness should load `Frontend::open` and `Whisper::load` once,
   read a WAV with `audio::read_wav`, and feed 20 ms `Chunk`s without
   sleeping. Time `Frontend::push` through `end(true)` including stream reset.
   Feed that exact mono 16 kHz PCM to `Whisper::transcribe(&pcm, "", false)`
   in a separate timing loop, with language unset. Capture text outside the
   timer. The ordinary CLI reports only the decode interval, not isolation.
3. Compare output samples to an independently rendered waveform using
   `matches_inworld_realtime_reference` as described in [voice.md](voice.md).
   The independent reference comparison here covers one short recording;
   also test past the 12 s attention window, ring wrap, silence, cancellation,
   device changes, and multiple simultaneous recording/decoding cycles.
4. Require ≥2× **per stage** on a larger paired test set. Measure cold and
   warm distributions, first editable partial, and stop-to-text p50/p95.
   Compare WER or character error as appropriate, language switches, exact
   identifiers, repetitions and false speech. Do not trade a slower UI,
   missing words, or a disabled isolator for a lower benchmark number.

## Sharing one helper across terminals

A local Apple Silicon run used the same Rust 1.100.1 release build with
Metal for both modes. Each request used the managed Whisper checksum,
Inworld weights, automatic language selection and a synthetic silent
16 kHz mono WAV. Start each of three `serve` processes in turn, wait for
`ready`, send Start, wait for `recording`, then stop after 700 ms and wait
for the final. Leave each process resident. Repeat with three connections
to one `daemon`, starting it for the first request only.

| Observation | Three dedicated helpers | One shared helper |
|---|---|---|
| Launch or connect to confirmed capture | 622, 625, 632 ms | 656 ms, then under 1 ms twice |
| Idle physical footprint reported by macOS `vmmap -summary` | 1.8G each | 1.9G for the process |

These are single-run measurements with local caches already populated.
The timer includes the handshake and any model loading. It excludes the
terminal's keyboard and rendering delays. Memory is per process, as rounded
by the OS. The figures do not establish a system-wide change in free RAM.
A separate run in three full-screen terminals saw the two warm recording
indicators appear in 23 ms and 22 ms with synthetic speech. Startup varies
with cache state. Avoid using these timings as assertions.

To replay the native handoff and damage tests without a microphone, use
installed weights from a trusted checkout. Omit the Metal feature on Linux.

```sh
models="${CODER_HOME:-$HOME/.coder}/models"
CODER_TEST_WHISPER="$models/ggml-large-v3-turbo-q5_0.bin" \
CODER_TEST_ISOLATOR="$models/denoiser_realtime.safetensors" \
  ./scripts/mbx-cargo test --release --locked -p coder-voice --features metal \
    --test shutdown -- --include-ignored
```

The test disconnects the first owner, checks rejection while busy, sends
a stale Stop during the next capture, waits for levels, then switches to
a deliberately damaged model. The shared service must check the new file.
