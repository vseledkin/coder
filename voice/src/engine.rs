//! Whisper through whisper-rs (a static build of whisper.cpp).

use crate::dictation::Engine;
use anyhow::{Context, Result};
use whisper_rs::{
    FullParams, SamplingStrategy, WhisperContext, WhisperContextParameters, WhisperState,
};

/// A loaded Whisper model with one decoding state.
pub struct Whisper {
    // The state borrows nothing, but it must not outlive the context.
    state: WhisperState,
    context: WhisperContext,
    language: Option<String>,
    threads: i32,
}

impl Whisper {
    /// Keep weights and discard all decoder state before handing off.
    pub fn reset(&mut self) -> Result<()> {
        self.state = self
            .context
            .create_state()
            .context("Cannot reset Whisper")?;
        self.language = None;
        Ok(())
    }

    pub fn set_language(&mut self, language: Option<String>) {
        self.language = language;
    }

    /// Load a ggml model file. `language` is an ISO code such as `ru`, or
    /// `None` for automatic detection on every phrase.
    pub fn load(path: &str, language: Option<String>, threads: usize, gpu: bool) -> Result<Self> {
        let mut params = WhisperContextParameters::default();
        params.use_gpu(gpu);
        params.flash_attn = gpu;
        let context = WhisperContext::new_with_params(path, params)
            .with_context(|| format!("Could not load the Whisper model {path}"))?;
        let state = context
            .create_state()
            .context("Could not create a Whisper decoding state")?;
        Ok(Self {
            state,
            context,
            language,
            threads: i32::try_from(threads.clamp(1, 64)).unwrap_or(4),
        })
    }
}

// Keep the full context: the backend reuses language detection's first
// encoding inside a single full() call, never between partials or phrases.
fn parameters<'a>(
    language: Option<&'a str>,
    threads: i32,
    prompt: &str,
    quick: bool,
) -> FullParams<'a, 'static> {
    let mut params = FullParams::new(SamplingStrategy::Greedy { best_of: 1 });
    params.set_n_threads(threads);
    params.set_language(Some(language.unwrap_or("auto")));
    params.set_translate(false);
    params.set_no_context(true);
    params.set_suppress_blank(true);
    params.set_suppress_nst(true);
    params.set_temperature(0.);
    if quick {
        // A provisional result is replaced soon; never retry it.
        params.set_temperature_inc(0.);
    }
    params.set_no_speech_thold(0.6);
    params.set_print_special(false);
    params.set_print_progress(false);
    params.set_print_realtime(false);
    params.set_print_timestamps(false);
    if !prompt.is_empty() {
        params.set_initial_prompt(prompt);
    }
    params
}

impl Engine for Whisper {
    fn transcribe(&mut self, audio: &[f32], prompt: &str, quick: bool) -> Result<String> {
        // Whisper pads every window to 30 s. Pad short phrases to one
        // second so very short audio still decodes reliably.
        let mut padded;
        let audio = if audio.len() < crate::dictation::RATE {
            padded = audio.to_vec();
            padded.resize(crate::dictation::RATE + crate::dictation::RATE / 10, 0.);
            &padded[..]
        } else {
            audio
        };
        let params = parameters(self.language.as_deref(), self.threads, prompt, quick);
        self.state
            .full(params, audio)
            .context("Whisper could not decode the audio")?;
        let mut text = String::new();
        for segment in self.state.as_iter() {
            let piece = segment
                .to_str_lossy()
                .context("Whisper returned an unreadable segment")?;
            text.push_str(&piece);
        }
        Ok(text.trim().to_owned())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{audio, isolation::Frontend};
    use std::{path::Path, time::Instant};

    fn segments(state: &WhisperState) -> Vec<(i64, i64, Vec<i32>)> {
        state
            .as_iter()
            .map(|segment| {
                let tokens = (0..segment.n_tokens())
                    .map(|i| segment.get_token(i).unwrap().token_id())
                    .collect();
                (segment.start_timestamp(), segment.end_timestamp(), tokens)
            })
            .collect()
    }

    #[test]
    #[ignore = "requires CODER_TEST_WHISPER, CODER_TEST_ISOLATOR and CODER_TEST_MIX"]
    fn automatic_decode_matches_two_pass_baseline() -> Result<()> {
        let wav = audio::read_wav(&std::env::var("CODER_TEST_MIX")?)?;
        let checkpoint = std::env::var("CODER_TEST_ISOLATOR")?;
        let mut frontend =
            Frontend::open(Path::new(&checkpoint), false)?.context("invalid checkpoint")?;
        let mut pcm = frontend.push(&wav)?;
        pcm.extend(frontend.end(true)?);
        assert!(pcm.len() >= crate::dictation::RATE);
        let mut model = Whisper::load(&std::env::var("CODER_TEST_WHISPER")?, None, 4, true)?;
        let mut baseline = model.context.create_state()?;
        for quick in [true, false] {
            let mut params = parameters(None, model.threads, "", quick);
            // Progress callbacks can touch native state between detection and
            // decoding, so registering one forces the original two passes.
            params.set_progress_callback_safe(|_| {});
            let start = Instant::now();
            baseline.full(params, &pcm)?;
            let original = start.elapsed();
            let start = Instant::now();
            model.transcribe(&pcm, "", quick)?;
            eprintln!(
                "Whisper quick={quick}: two passes {original:?}, reuse {:?}",
                start.elapsed()
            );
            assert!(baseline.full_n_segments() > 0);
            assert_eq!(
                model.state.full_lang_id_from_state(),
                baseline.full_lang_id_from_state()
            );
            assert_eq!(segments(&model.state), segments(&baseline));
        }
        Ok(())
    }
}
