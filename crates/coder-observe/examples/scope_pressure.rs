//! Offline v1 pressure sweep. Times publication and reader work, not IPC or GPU.

// Rust guideline compliant 2026-08-12

use coder_observe::{
    producer::Producer,
    stream::{Active, Change, Reader, State},
};
use std::time::{Duration, Instant};

const MAX: usize = 1_048_576;
const BATCH: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    Absent,
    Attached,
    Stalled,
    Disconnected,
}

fn sweep(mode: Mode, lanes: u8, sites: u32, visits: u64) {
    let mut producer = Producer::new(
        1,
        1,
        (1..=sites).collect(),
        (1..sites).map(|i| [i, i + 1]).collect(),
        1024,
    )
    .unwrap();
    let mut reader = Reader::new(1, 1, MAX, BATCH).unwrap();
    if mode != Mode::Absent {
        assert_eq!(
            reader.receive(&producer.snapshot(MAX).unwrap()),
            Change::Replaced
        );
    }
    let mut publishing = Duration::ZERO;
    let start = Instant::now();
    let mut id = 0;
    let mut batches = 0;
    while id < visits {
        let begin = Instant::now();
        let until = (id + BATCH as u64 / 2).min(visits);
        while id < until {
            let width = (until - id).min(lanes.into());
            for phase in [State::Running, State::Returned] {
                for offset in 0..width {
                    assert!(producer.publish(Active {
                        id: id + offset + 1,
                        site: ((id + offset) % u64::from(sites)) as u32 + 1,
                        lane: offset as u8,
                        phase
                    }));
                }
            }
            id += width;
        }
        publishing += begin.elapsed();
        if mode == Mode::Attached || (mode == Mode::Disconnected && batches == 0) {
            let after = reader.view().unwrap().through;
            assert_eq!(
                reader.receive(&producer.read(after, BATCH, MAX).unwrap()),
                Change::Applied
            );
            batches += 1;
            if mode == Mode::Disconnected {
                reader.disconnect();
            }
        }
    }
    if mode == Mode::Stalled {
        assert_eq!(
            reader.receive(&producer.read(0, BATCH, MAX).unwrap()),
            Change::Gap
        );
        assert_eq!(
            reader.receive(&producer.snapshot(MAX).unwrap()),
            Change::Replaced
        );
        assert!(reader.history_lost());
    }
    let elapsed = start.elapsed();
    assert_eq!(producer.through(), 2 * visits);
    if matches!(mode, Mode::Stalled | Mode::Attached) {
        let view = reader.view().unwrap();
        assert!(view.active.is_empty());
        assert_eq!((view.through, view.max_id), (2 * visits, visits));
    }
    println!(
        "{mode:?},{lanes},{sites},{visits},{batches},{},{}",
        publishing.as_micros(),
        elapsed.as_micros()
    );
}

fn main() {
    println!("mode,lanes,sites,visits,read_batches,publish_us,total_us");
    for (lanes, sites, visits) in [1, 2, 8, 64]
        .into_iter()
        .flat_map(|n| [100, 1000, 10000].map(|s| (n, s, 16384)))
        .chain([(64, 10000, 1_000_000)])
    {
        for mode in [
            Mode::Absent,
            Mode::Attached,
            Mode::Stalled,
            Mode::Disconnected,
        ] {
            sweep(mode, lanes, sites, visits);
        }
    }
}
