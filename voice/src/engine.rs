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
    _context: WhisperContext,
    language: Option<String>,
    threads: i32,
}

impl Whisper {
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
            _context: context,
            language,
            threads: i32::try_from(threads.clamp(1, 64)).unwrap_or(4),
        })
    }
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
        let mut params = FullParams::new(SamplingStrategy::Greedy { best_of: 1 });
        params.set_n_threads(self.threads);
        params.set_language(Some(self.language.as_deref().unwrap_or("auto")));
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
