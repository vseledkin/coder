//! Local Inworld Voice Isolator v1 realtime. Rust owns the spectral pipeline,
//! network graph and per-recording state; GGML executes tensor operations.

// Rust guideline compliant 2026-08-12

mod graph;
mod weights;

use crate::audio::{Chunk, Converter};
use anyhow::{Result, ensure};
use graph::{INPUT, Network, OUTPUT};
use rustfft::{Fft, FftPlanner, num_complex::Complex32};
use sha2::{Digest, Sha256};
use std::collections::VecDeque;
use std::path::Path;
use std::sync::Arc;

pub const FILE: &str = "denoiser_realtime.safetensors";
pub const URL: &str = "https://huggingface.co/inworld/voice-isolator/resolve/9b0285b3fe8403aa8e2f1dbb2165a80a4294c970/denoiser_realtime.safetensors";
pub const SHA256: &str = "76598f05523c0669e76562a8b2f31c9d395fca316e80c907ee11775e7497ae0f";
const RATE: usize = 48_000;
const FFT: usize = 2048;
const HOP: usize = 480;
const BLOCK: usize = 16;
const DELAY: usize = 2;
const BANDS: usize = 46;
// The checkpoint's band plan, in consecutive nonnegative FFT bins.
const BINS: [usize; BANDS] = [
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 7, 21, 21, 21, 21,
    21, 21, 21, 21, 2, 43, 43, 43, 43, 43, 43, 43, 41, 85, 85, 85, 85, 1, 1,
];

/// Resample the source clock to 48 kHz without rounding each callback.
#[derive(Default)]
struct Capture {
    rate: u32,
    phase: usize,
    previous: Option<f32>,
}

impl Capture {
    fn push(&mut self, chunk: &Chunk, out: &mut Vec<f32>) -> Result<()> {
        ensure!(
            (8000..=384000).contains(&chunk.rate) && chunk.channels > 0,
            "Invalid input format"
        );
        ensure!(
            self.rate == 0 || self.rate == chunk.rate,
            "Input sample rate changed"
        );
        self.rate = chunk.rate;
        let channels = usize::from(chunk.channels);
        for frame in chunk.samples.chunks_exact(channels) {
            let v = frame.iter().sum::<f32>() / channels as f32;
            ensure!(v.is_finite(), "Invalid microphone sample");
            if self.rate as usize == RATE {
                out.push(v);
            } else if let Some(previous) = self.previous.replace(v) {
                self.interval(previous, v, out);
            }
        }
        Ok(())
    }

    fn interval(&mut self, a: f32, b: f32, out: &mut Vec<f32>) {
        while self.phase < RATE {
            out.push(a + (b - a) * self.phase as f32 / RATE as f32);
            self.phase += self.rate as usize;
        }
        self.phase -= RATE;
    }
}

/// Only isolated audio can reach the VAD or Whisper.
pub struct Frontend {
    network: Network,
    forward: Arc<dyn Fft<f32>>,
    inverse: Arc<dyn Fft<f32>>,
    window: Vec<f32>,
    stream: Stream,
}

struct Stream {
    capture: Capture,
    audio: Vec<f32>,
    spectra: VecDeque<Vec<Complex32>>,
    overlap: Vec<f32>,
    envelope: Vec<f32>,
    skip: usize,
    converter: Converter,
}

impl Default for Stream {
    fn default() -> Self {
        Self {
            capture: Capture::default(),
            audio: vec![0.; FFT / 2],
            spectra: VecDeque::new(),
            overlap: vec![0.; FFT],
            envelope: vec![0.; FFT],
            skip: FFT / 2,
            converter: Converter::default(),
        }
    }
}

impl Frontend {
    /// Only a checksum mismatch returns `None`; I/O and backend errors stay distinct.
    pub fn open(path: &Path, cpu: bool) -> Result<Option<Self>> {
        let file = std::fs::File::open(path)?;
        let mut bytes = Vec::new();
        // Bound reads even if the checkpoint has been replaced by a larger file.
        use std::io::Read;
        file.take(232_780_800 + 1).read_to_end(&mut bytes)?;
        let digest: String = Sha256::digest(&bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        if digest != SHA256 {
            return Ok(None);
        }
        let network = Network::new(&bytes, cpu)?;
        let mut planner = FftPlanner::new();
        let window = (0..FFT)
            .map(|n| 0.5 - 0.5 * (std::f32::consts::TAU * n as f32 / FFT as f32).cos())
            .collect();
        Ok(Some(Self {
            network,
            forward: planner.plan_fft_forward(FFT),
            inverse: planner.plan_fft_inverse(FFT),
            window,
            stream: Stream::default(),
        }))
    }

    pub fn push(&mut self, chunk: &Chunk) -> Result<Vec<f32>> {
        self.stream.capture.push(chunk, &mut self.stream.audio)?;
        self.process(false)
    }

    pub fn end(&mut self, flush: bool) -> Result<Vec<f32>> {
        let out = if flush && self.stream.capture.rate != 0 {
            if let Some(x) = self.stream.capture.previous.take() {
                self.stream.capture.interval(x, x, &mut self.stream.audio);
            }
            self.process(true)?
        } else {
            Vec::new()
        };
        self.stream = Stream::default();
        self.network.reset();
        Ok(out)
    }

    fn process(&mut self, last: bool) -> Result<Vec<f32>> {
        let s = &mut self.stream;
        let mut clean = Vec::new();
        let needed = if last { FFT / 2 } else { FFT };
        while let Some(available) = s.audio.len().checked_sub(needed + s.spectra.len() * HOP) {
            let frames = (available / HOP + 1).min(BLOCK);
            if frames < BLOCK && !last {
                break;
            }
            let mut packed = vec![0.; BANDS * BLOCK * INPUT];
            for t in 0..frames {
                let offset = s.spectra.len() * HOP;
                let mut spectrum = vec![Complex32::default(); FFT];
                for ((bin, &sample), &window) in spectrum
                    .iter_mut()
                    .zip(&s.audio[offset..])
                    .zip(&self.window)
                {
                    bin.re = sample * window;
                }
                self.forward.process(&mut spectrum);
                pack(&spectrum, t, &mut packed);
                s.spectra.push_back(spectrum);
            }
            // Padding the last block cannot affect earlier causal outputs.
            let raw = self.network.run(&packed)?;
            for t in 0..frames {
                if s.spectra.len() <= DELAY + frames - 1 - t {
                    continue;
                }
                s.synthesize(&raw, t, &self.window, &*self.inverse, &mut clean);
            }
            if last && available / HOP + 1 == frames {
                // Look-ahead at EOF is clamped to the final computed frame.
                while !s.spectra.is_empty() {
                    s.synthesize(&raw, frames - 1, &self.window, &*self.inverse, &mut clean);
                }
                s.release(s.audio.len(), &mut clean);
                break;
            }
        }
        Ok(s.converter.convert(&clean, last))
    }
}

fn pack(spectrum: &[Complex32], t: usize, packed: &mut [f32]) {
    let mut first = 0;
    for (band, n) in BINS.into_iter().enumerate() {
        let offset = (band * BLOCK + t) * INPUT;
        let row = &mut packed[offset..offset + 2 * n];
        for (pair, z) in row
            .as_chunks_mut::<2>()
            .0
            .iter_mut()
            .zip(&spectrum[first..])
        {
            *pair = [z.re, z.im];
        }
        first += n;
        let mean = row.iter().sum::<f32>() / row.len() as f32;
        let variance = row.iter().map(|v| (v - mean).powi(2)).sum::<f32>() / row.len() as f32;
        let inv = (variance + 1e-5).sqrt().recip();
        for x in row {
            *x = (*x - mean) * inv;
        }
    }
}

impl Stream {
    fn synthesize(
        &mut self,
        raw: &[f32],
        t: usize,
        window: &[f32],
        inverse: &dyn Fft<f32>,
        clean: &mut Vec<f32>,
    ) {
        let mut bins = self.spectra.pop_front().expect("analyzed spectrum");
        let mut i = 0;
        for (band, n) in BINS.into_iter().enumerate() {
            let start = (band * BLOCK + t) * OUTPUT;
            for r in raw[start..start + 4 * n].as_chunks::<4>().0 {
                let mask = Complex32::new(r[0].tanh(), r[1].tanh()) * 2.;
                let residual = Complex32::new(r[2].tanh(), r[3].tanh());
                let z = bins[i];
                bins[i] = z * mask + residual * (0.5 * z.norm() / residual.norm().max(1.));
                i += 1;
            }
        }
        for i in 1..FFT / 2 {
            bins[FFT - i] = bins[i].conj();
        }
        inverse.process(&mut bins);
        for (i, bin) in bins.iter().enumerate() {
            self.overlap[i] += bin.re * window[i] / FFT as f32;
            self.envelope[i] += window[i] * window[i];
        }
        self.release(HOP, clean);
    }

    fn release(&mut self, count: usize, clean: &mut Vec<f32>) {
        for i in self.skip.min(count)..count {
            clean.push(self.audio[i] + self.overlap[i] / self.envelope[i].max(1e-11));
        }
        self.skip = self.skip.saturating_sub(count);
        self.audio.drain(..count);
        for buffer in [&mut self.overlap, &mut self.envelope] {
            buffer.copy_within(count.., 0);
            buffer[FFT - count..].fill(0.);
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn isolation_is_required_even_without_a_path_override() {
        let mut o = crate::Options {
            model: Some("models/whisper.bin".into()),
            ..Default::default()
        };
        assert_eq!(o.isolator().unwrap(), Path::new("models").join(FILE));
        o.isolate = Some("other.safetensors".into());
        assert_eq!(o.isolator().unwrap(), Path::new("other.safetensors"));
    }

    #[test]
    fn reject_damaged_before_parsing_and_distinguish_missing() {
        let path = std::env::temp_dir().join(format!("coder-inworld-{}.bad", std::process::id()));
        let mut file = std::fs::File::create_new(&path).unwrap();
        std::io::Write::write_all(&mut file, b"not a checkpoint").unwrap();
        drop(file);
        assert!(Frontend::open(&path, true).unwrap().is_none());
        std::fs::remove_file(&path).unwrap();
        assert!(Frontend::open(&path, true).is_err());
    }

    /// Requires a local installation, not the microphone or a network connection.
    #[test]
    #[ignore = "set CODER_TEST_ISOLATOR to a verified voice-isolator realtime safetensors"]
    fn streaming_rates_cancel_and_flush() {
        let root = std::env::var_os("CODER_TEST_ISOLATOR").expect("local Inworld installation");
        let mut input = Frontend::open(Path::new(&root), false)
            .unwrap()
            .expect("valid Inworld model");
        for rate in [48_000, 44_100, 16_000, 8_000] {
            let chunk = Chunk {
                rate,
                channels: 2,
                samples: vec![0.; 2 * rate as usize / 50],
            };
            assert!(input.push(&chunk).unwrap().is_empty());
            assert!(input.end(false).unwrap().is_empty());
            assert!(input.end(true).unwrap().is_empty());
            let mut total = 0;
            for _ in 0..50 {
                let samples = input.push(&chunk).unwrap();
                assert!(samples.iter().all(|s| s.is_finite()));
                total += samples.len();
            }
            let tail = input.end(true).unwrap();
            assert!(!tail.is_empty() && total > 0);
            assert_eq!(total + tail.len(), crate::dictation::RATE);
        }
    }
    /// Independently rendered 48 kHz mono audio, not transcripts or a mock.
    #[test]
    #[ignore = "requires CODER_TEST_ISOLATOR, CODER_TEST_MIX and CODER_TEST_REFERENCE"]
    fn matches_inworld_realtime_reference() {
        let root = std::env::var_os("CODER_TEST_ISOLATOR").unwrap();
        let mix = crate::audio::read_wav(&std::env::var("CODER_TEST_MIX").unwrap()).unwrap();
        let reference =
            crate::audio::read_wav(&std::env::var("CODER_TEST_REFERENCE").unwrap()).unwrap();
        assert_eq!((reference.channels, reference.rate), (1, 48000));
        let expected = Converter::default().convert(&reference.samples, true);
        let mut model = Frontend::open(Path::new(&root), false)
            .unwrap()
            .expect("valid Inworld model");
        let mut actual = Vec::new();
        let start = std::time::Instant::now();
        for chunk in mix.samples.chunks(960) {
            actual.extend(
                model
                    .push(&Chunk {
                        samples: chunk.to_vec(),
                        rate: mix.rate,
                        channels: mix.channels,
                    })
                    .unwrap(),
            );
        }
        actual.extend(model.end(true).unwrap());
        assert_eq!(actual.len(), expected.len());
        let power: f64 = expected.iter().map(|&x| f64::from(x).powi(2)).sum();
        let error: f64 = actual
            .iter()
            .zip(expected)
            .map(|(&a, b)| f64::from(a - b).powi(2))
            .sum();
        let relative = (error / power).sqrt();
        eprintln!(
            "Inworld reference: {} samples, relative RMS error {relative:.6}, elapsed {:?}",
            actual.len(),
            start.elapsed()
        );
        // Allow for PCM16 rounding and GGML's half-precision attention cache.
        assert!(
            relative < 0.02,
            "output differs from Inworld reference: {relative}"
        );
    }
}
