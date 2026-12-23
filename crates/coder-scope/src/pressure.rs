//! Headless CPU cost through tessellation. No native compositor, GPU, or vsync.

// Rust guideline compliant 2026-08-12

use crate::{Desktop, live};
use coder_observe::stream::State;
use eframe::egui;
use std::time::{Duration, Instant};

fn percentiles(mut samples: Vec<Duration>) -> [u128; 3] {
    samples.sort_unstable();
    [50, 95, 99].map(|p| samples[(samples.len() * p).div_ceil(100) - 1].as_micros())
}

#[test]
#[ignore = "explicit desktop measurement only"]
fn measure_frames() {
    let (mut writer, feed) = live::channel(1, 128).unwrap();
    let mut desktop = Desktop::new(vec![feed]);
    let ctx = egui::Context::default();
    let mut frames = Vec::new();
    let mut latency = Vec::new();
    for id in 1..=220 {
        let input = egui::RawInput {
            screen_rect: Some(egui::Rect::from_min_size(
                egui::Pos2::ZERO,
                egui::vec2(1400., 820.),
            )),
            ..Default::default()
        };
        let sent = Instant::now();
        writer.record("Coder", "ask", id, State::Running);
        writer.record("Coder", "ask", id, State::Returned);
        let start = Instant::now();
        let mut out = ctx.run_ui(input, |ui| desktop.draw(ui));
        out.textures_delta.clear();
        let mesh = ctx.tessellate(out.shapes, out.pixels_per_point);
        let done = Instant::now();
        assert!(!mesh.is_empty());
        assert_eq!(
            desktop.runs[0].feed.as_ref().unwrap().cursor(),
            2 * id as u64
        );
        if id > 20 {
            frames.push(done - start);
            latency.push(done - sent);
        }
    }
    writer.finish();
    println!(
        "Headless 1400x820, 200 frames, p50/p95/p99 us: draw+tessellate {:?}, enqueue through tessellation {:?}",
        percentiles(frames),
        percentiles(latency)
    );
}
