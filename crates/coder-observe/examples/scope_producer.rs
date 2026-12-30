//! Observe publication boundaries through the production frame encoder.

// Rust guideline compliant 2026-08-12

use coder_observe::{
    producer::Producer,
    stream::{Active, State},
};
use serde_json::Value;

fn body(frame: Vec<u8>) -> Value {
    let (prefix, bytes) = frame.split_first_chunk::<4>().unwrap();
    assert_eq!(u32::from_be_bytes(*prefix) as usize, bytes.len());
    serde_json::from_slice(bytes).unwrap()
}

fn main() {
    let mut rows = Vec::new();
    for capacity in [1, 3, 8] {
        let mut source = Producer::new(7, 9, vec![1], vec![], capacity).unwrap();
        for through in [0, 1, 4, 8] {
            while source.through() < through {
                assert!(source.publish(Active {
                    id: source.through() + 1,
                    site: 1,
                    lane: 0,
                    phase: State::Running
                }));
            }
            let snapshot = body(source.snapshot(4096).unwrap());
            for after in [0, 1, 3, 8, 9] {
                let reply = body(source.read(after, 2, 4096).unwrap());
                let mut row = [
                    capacity as u64,
                    snapshot["through"].as_u64().unwrap(),
                    reply["after"].as_u64().unwrap(),
                    u64::from(snapshot["history_lost"].as_bool().unwrap()),
                    0,
                    0,
                    0,
                    0,
                    0,
                ];
                match reply["op"].as_str().unwrap() {
                    "gap" => {
                        assert_eq!(snapshot["through"], reply["through"]);
                        row[4] = 1;
                    }
                    "events.read" => {
                        let events = reply["events"].as_array().unwrap();
                        row[5] = reply["next"].as_u64().unwrap();
                        row[6] = events.len() as u64;
                        let seq = |event: &Value| event["seq"].as_u64().unwrap();
                        row[7] = events.first().map_or(0, seq);
                        row[8] = events.last().map_or(0, seq);
                    }
                    _ => panic!("unexpected read response"),
                }
                rows.push(row);
            }
        }
    }
    println!("{}", serde_json::to_string(&rows).unwrap());
}
