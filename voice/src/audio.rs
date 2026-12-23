//! Audio input: the default microphone through cpal, or a WAV file played
//! in real time for tests and machines without a microphone. Both deliver
//! interleaved `f32` chunks at their native rate; [`Converter`] turns them
//! into 16 kHz mono frames.

use anyhow::{Context, Result, anyhow, bail};
use cpal::traits::{DeviceTrait, HostTrait, StreamTrait};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
    mpsc::Sender,
};
use std::time::{Duration, Instant};

/// Captured audio at the source's native format.
pub struct Chunk {
    pub samples: Vec<f32>,
    pub rate: u32,
    pub channels: u16,
}

/// An open input. Dropping it closes the microphone.
pub enum Input {
    // Held only to keep the stream running until the input is dropped.
    Microphone(#[allow(dead_code)] cpal::Stream),
    File(Arc<AtomicBool>),
}

impl Drop for Input {
    fn drop(&mut self) {
        if let Input::File(stop) = self {
            stop.store(true, Ordering::Relaxed);
        }
    }
}

/// Open the default microphone and send its chunks to `tx`.
pub fn microphone(tx: Sender<Chunk>) -> Result<Input> {
    let host = cpal::default_host();
    let device = host
        .default_input_device()
        .context("No microphone was found. Voice input needs a local input device")?;
    let supported = device
        .default_input_config()
        .map_err(|e| anyhow!("The microphone has no usable format: {e}"))?;
    let config = supported.config();
    let (rate, channels) = (config.sample_rate, config.channels);
    let on_error = |error| eprintln!("coder-voice: microphone error: {error}");
    let timeout = Some(Duration::from_secs(3));
    let stream = match supported.sample_format() {
        cpal::SampleFormat::F32 => device.build_input_stream(
            config,
            move |data: &[f32], _: &_| {
                let _ = tx.send(Chunk {
                    samples: data.to_vec(),
                    rate,
                    channels,
                });
            },
            on_error,
            timeout,
        ),
        cpal::SampleFormat::I16 => device.build_input_stream(
            config,
            move |data: &[i16], _: &_| {
                let _ = tx.send(Chunk {
                    samples: data.iter().map(|&s| f32::from(s) / 32_768.).collect(),
                    rate,
                    channels,
                });
            },
            on_error,
            timeout,
        ),
        cpal::SampleFormat::U16 => device.build_input_stream(
            config,
            move |data: &[u16], _: &_| {
                let _ = tx.send(Chunk {
                    samples: data
                        .iter()
                        .map(|&s| (f32::from(s) - 32_768.) / 32_768.)
                        .collect(),
                    rate,
                    channels,
                });
            },
            on_error,
            timeout,
        ),
        other => bail!("The microphone's sample format {other} is not supported"),
    }
    .map_err(|e| anyhow!("Could not open the microphone: {e}"))?;
    stream
        .play()
        .map_err(|e| anyhow!("Could not start the microphone: {e}"))?;
    Ok(Input::Microphone(stream))
}

/// Read a whole WAV file as interleaved `f32` samples.
pub fn read_wav(path: &str) -> Result<Chunk> {
    let mut reader =
        hound::WavReader::open(path).with_context(|| format!("Could not open {path}"))?;
    let spec = reader.spec();
    let samples: Vec<f32> = match spec.sample_format {
        hound::SampleFormat::Float => reader.samples::<f32>().collect::<Result<_, _>>()?,
        hound::SampleFormat::Int => {
            let scale = f32::powi(2., i32::from(spec.bits_per_sample) - 1);
            reader
                .samples::<i32>()
                .map(|s| s.map(|v| v as f32 / scale))
                .collect::<Result<_, _>>()?
        }
    };
    Ok(Chunk {
        samples,
        rate: spec.sample_rate,
        channels: spec.channels,
    })
}

/// Play a WAV file into `tx` in real time, then keep sending silence until
/// the input is dropped, like a microphone in a quiet room.
pub fn file(path: &str, tx: Sender<Chunk>) -> Result<Input> {
    let wav = read_wav(path)?;
    let stop = Arc::new(AtomicBool::new(false));
    let flag = stop.clone();
    std::thread::Builder::new()
        .name("wav-input".into())
        .spawn(move || {
            let per_chunk = (wav.rate as usize / 50) * usize::from(wav.channels);
            let started = Instant::now();
            let mut sent = 0usize;
            let silence = vec![0.; per_chunk];
            let mut chunks = wav.samples.chunks(per_chunk);
            while !flag.load(Ordering::Relaxed) {
                let samples = chunks.next().unwrap_or(&silence).to_vec();
                sent += samples.len();
                if tx
                    .send(Chunk {
                        samples,
                        rate: wav.rate,
                        channels: wav.channels,
                    })
                    .is_err()
                {
                    return;
                }
                let due = Duration::from_secs_f64(
                    sent as f64 / f64::from(wav.rate) / f64::from(wav.channels),
                );
                if let Some(wait) = due.checked_sub(started.elapsed()) {
                    std::thread::sleep(wait);
                }
            }
        })?;
    Ok(Input::File(stop))
}

/// Downmix to mono and resample to 16 kHz.
///
/// Each output sample averages the input samples it covers (a box filter),
/// which suppresses most aliasing when going down from 44.1 or 48 kHz. That
/// is enough for speech, whose useful band for Whisper ends at 8 kHz.
#[derive(Default)]
pub struct Converter {
    /// Position of the next output sample, in input samples, relative to
    /// the start of `carry`.
    position: f64,
    carry: Vec<f32>,
}

impl Converter {
    /// Convert one chunk. Output length varies by a sample between calls.
    pub fn convert(&mut self, chunk: &Chunk) -> Vec<f32> {
        let channels = usize::from(chunk.channels.max(1));
        self.carry.extend(
            chunk
                .samples
                .chunks_exact(channels)
                .map(|frame| frame.iter().sum::<f32>() / channels as f32),
        );
        let step = f64::from(chunk.rate) / crate::dictation::RATE as f64;
        if (step - 1.).abs() < f64::EPSILON {
            self.position = 0.;
            return std::mem::take(&mut self.carry);
        }
        let mut out = Vec::with_capacity((self.carry.len() as f64 / step) as usize + 1);
        let half = (step / 2.).max(0.5);
        loop {
            let from = (self.position - half).max(0.).floor() as usize;
            let to = (self.position + half).ceil() as usize;
            if to >= self.carry.len() {
                break;
            }
            let window = &self.carry[from..=to];
            out.push(window.iter().sum::<f32>() / window.len() as f32);
            self.position += step;
        }
        let consumed = ((self.position - half).max(0.).floor() as usize).min(self.carry.len());
        self.carry.drain(..consumed);
        self.position -= consumed as f64;
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resamples_48k_stereo_to_16k_mono() {
        let mut converter = Converter::default();
        let mut total = 0;
        for _ in 0..50 {
            // 20 ms of stereo 48 kHz audio, left 0.5 and right -0.1.
            let samples = [0.5f32, -0.1].repeat(960);
            let out = converter.convert(&Chunk {
                samples,
                rate: 48_000,
                channels: 2,
            });
            assert!(out.iter().all(|s| (s - 0.2).abs() < 1e-5));
            total += out.len();
        }
        // One second in, one second out, give or take the filter's delay.
        assert!((15_990..=16_000).contains(&total), "{total}");
    }

    #[test]
    fn passes_16k_mono_through() {
        let mut converter = Converter::default();
        let out = converter.convert(&Chunk {
            samples: vec![0.25; 320],
            rate: 16_000,
            channels: 1,
        });
        assert_eq!(out.len(), 320);
    }
}
