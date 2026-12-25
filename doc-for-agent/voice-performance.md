# Local voice inference: 2× speed investigation

The target is **half the inference time for each model**, at unchanged
recognition quality and without increasing the delay before editable text
appears. This is an experiment, not a change to the shipping model settings.

## Measurements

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
An isolated copy with a 16×16 probe and matching destination passed the
check (`has tensor = true`). This changed the capability test, not the
model architecture. Neither the registry source nor the shipping dependency
was patched. Prefer a pinned upstream fix over modifying a local Cargo cache.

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

**No tested configuration passed both 2× targets at unchanged quality.**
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
