//! Observe committed display state across synthetic framed responses.

// Rust guideline compliant 2026-08-12

use coder_observe::stream::{Reader, State, Status};
use serde_json::{Value, json};

fn frame(message: Value) -> Vec<u8> {
    let body = serde_json::to_vec(&message).unwrap();
    [(body.len() as u32).to_be_bytes().as_slice(), &body].concat()
}

fn snapshot(run: u64, through: u64, id: u64) -> Vec<u8> {
    frame(
        json!({"v":1,"op":"snapshot","run":run,"revision":9,"through":through,"max_id":id,"sites":[1],"edges":[],"active":[{"id":id,"site":1,"lane":0,"phase":"running"}],"history_lost":false}),
    )
}
fn batch(after: u64, next: u64, events: &[(u64, u64, &str)]) -> Vec<u8> {
    let events: Vec<_> = events
        .iter()
        .map(|(seq, id, phase)| json!({"seq":seq,"id":id,"phase":phase,"site":1,"lane":0}))
        .collect();
    frame(
        json!({"v":1,"op":"events.read","run":7,"revision":9,"after":after,"next":next,"events":events}),
    )
}
fn observe(reader: &Reader) -> [u64; 7] {
    let state = match reader.status() {
        Status::Disconnected => 0,
        Status::NeedSnapshot => 1,
        Status::Current => 2,
    };
    let v = reader.view();
    [
        reader.identity().0,
        state,
        u64::from(reader.history_lost()),
        v.map_or(0, |v| v.through),
        v.map_or(0, |v| v.max_id),
        v.map_or(0, |v| v.active.len() as u64),
        v.map_or(0, |v| {
            v.active
                .values()
                .filter(|a| a.phase == State::Waiting)
                .count() as u64
        }),
    ]
}
fn main() {
    let mut r = Reader::new(7, 9, 4096, 8).unwrap();
    let mut rows = vec![observe(&r)];
    let wait = batch(1, 2, &[(2, 1, "waiting")]);
    for msg in [
        snapshot(7, 1, 1),
        wait.clone(),
        wait,
        batch(2, 4, &[(3, 1, "running"), (5, 1, "returned")]),
        snapshot(7, 5, 2),
        frame(json!({"v":1,"op":"gap","run":7,"revision":9,"after":5,"through":10})),
        snapshot(7, 8, 3),
    ] {
        r.receive(&msg);
        rows.push(observe(&r));
    }
    r.reconnect();
    rows.push(observe(&r));
    let mut truncated = snapshot(7, 10, 3);
    truncated.pop();
    r.receive(&truncated);
    rows.push(observe(&r));
    r.reconnect();
    for msg in [
        snapshot(7, 10, 3),
        batch(10, 12, &[(11, 3, "returned"), (12, 4, "running")]),
    ] {
        r.receive(&msg);
        rows.push(observe(&r));
    }
    r.disconnect();
    rows.push(observe(&r));
    r.reconnect();
    r.receive(&snapshot(8, 13, 5));
    rows.push(observe(&r));
    let mut restarted = Reader::new(8, 9, 4096, 8).unwrap();
    rows.push(observe(&restarted));
    restarted.receive(&snapshot(8, 1, 1));
    rows.push(observe(&restarted));
    r.reconnect();
    r.receive(&snapshot(7, 12, 4));
    rows.push(observe(&r));
    rows.push(observe(&restarted));
    let mut zero = Reader::new(9, 9, 4096, 8).unwrap();
    zero.receive(&frame(json!({"v":1,"op":"snapshot","run":9,"revision":9,"through":0,"max_id":0,"sites":[1],"edges":[],"active":[],"history_lost":false})));
    rows.push(observe(&zero));
    zero.disconnect();
    zero.reconnect();
    zero.receive(&snapshot(9, 1, 1));
    rows.push(observe(&zero));
    println!("{}", serde_json::to_string(&rows).unwrap());
}
