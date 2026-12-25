//! Audio input: the default microphone through cpal, or a WAV file played
//! in real time for tests and machines without a microphone. Both deliver
//! interleaved `f32` at their native rate. After isolation, [`Converter`] turns 48 kHz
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
pub fn microphone(tx: Sender<crate::Ingest>) -> Result<Input> {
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
                let _ = tx.send(crate::Ingest::Audio(Chunk {
                    samples: data.to_vec(),
                    rate,
                    channels,
                }));
            },
            on_error,
            timeout,
        ),
        cpal::SampleFormat::I16 => device.build_input_stream(
            config,
            move |data: &[i16], _: &_| {
                let _ = tx.send(crate::Ingest::Audio(Chunk {
                    samples: data.iter().map(|&s| f32::from(s) / 32_768.).collect(),
                    rate,
                    channels,
                }));
            },
            on_error,
            timeout,
        ),
        cpal::SampleFormat::U16 => device.build_input_stream(
            config,
            move |data: &[u16], _: &_| {
                let _ = tx.send(crate::Ingest::Audio(Chunk {
                    samples: data
                        .iter()
                        .map(|&s| (f32::from(s) - 32_768.) / 32_768.)
                        .collect(),
                    rate,
                    channels,
                }));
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
pub fn file(path: &str, tx: Sender<crate::Ingest>) -> Result<Input> {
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
                    .send(crate::Ingest::Audio(Chunk {
                        samples,
                        rate: wav.rate,
                        channels: wav.channels,
                    }))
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

/// Decimate isolated 48 kHz mono by three using a windowed sinc low-pass.
/// Keep the filter history and phase across worker packets. Zero-pad only
/// at the recording boundaries, not between consecutive packets.
#[derive(Default)]
pub struct Converter {
    carry: Vec<f32>,
}

const HALF: usize = 48;
const TAPS: usize = 2 * HALF + 1;

static FILTER: std::sync::LazyLock<[f32; TAPS]> = std::sync::LazyLock::new(|| {
    use std::f64::consts::PI;
    // 7.2 kHz cutoff, below the 8 kHz output Nyquist frequency.
    let mut taps = std::array::from_fn(|i| {
        let x = PI * (i as f64 - HALF as f64);
        let sinc = if i == HALF { 0.3 } else { (x * 0.3).sin() / x };
        (sinc * (0.5 + 0.5 * (x / HALF as f64).cos())) as f32
    });
    let norm: f32 = taps.iter().sum();
    for tap in &mut taps {
        *tap /= norm;
    }
    taps
});

impl Converter {
    pub fn convert(&mut self, samples: &[f32], last: bool) -> Vec<f32> {
        if self.carry.is_empty() {
            self.carry.resize(HALF, 0.);
        }
        self.carry.extend_from_slice(samples);
        if last {
            self.carry.resize(self.carry.len() + HALF, 0.);
        }
        let out: Vec<f32> = self
            .carry
            .windows(TAPS)
            .step_by(3)
            .map(|window| window.iter().zip(FILTER.iter()).map(|(x, w)| x * w).sum())
            .collect();
        self.carry.drain(..out.len() * 3);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resamples_48k_to_16k_independently_of_packet_boundaries() {
        let signal: Vec<_> = (0..48_000).map(|n| (n as f32 * 0.15).sin()).collect();
        let mut converter = Converter::default();
        let mut out = vec![];
        for chunk in signal.chunks(137) {
            out.extend(converter.convert(chunk, false));
        }
        out.extend(converter.convert(&[], true));
        assert_eq!(out.len(), 16_000);
        assert_eq!(out, Converter::default().convert(&signal, true));
        assert!(out[20..15980].iter().any(|x| *x > 0.99));
    }

    #[test]
    fn rejects_high_frequency_aliasing() {
        let out = Converter::default().convert(&[0., 1., 0., -1.].repeat(1200), true);
        assert!(out[20..1580].iter().all(|x| x.abs() < 0.001));
    }
}
