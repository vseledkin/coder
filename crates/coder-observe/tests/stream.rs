//! Adverse transport-independent schedules for the v1 response reader.

// Rust guideline compliant 2026-08-12

use coder_observe::stream::{Change, Reader, State, Status};
use serde_json::{Value, json};

fn reader() -> Reader {
    Reader::new(1, 2, 4096, 2).unwrap()
}
fn frame(body: &[u8]) -> Vec<u8> {
    [(body.len() as u32).to_be_bytes().as_slice(), body].concat()
}
fn send(r: &mut Reader, v: Value) -> Change {
    r.receive(&frame(&serde_json::to_vec(&v).unwrap()))
}
fn snap(n: u64) -> Value {
    json!({"op":"snapshot","v":1,"run":1,"revision":2,"through":n,"max_id":5,"sites":[2,3],"edges":[[2,3]],"active":[{"id":5,"site":2,"lane":3,"phase":"running"}],"history_lost":false})
}
fn event(n: u64, phase: &str) -> Value {
    json!({"seq":n,"id":5,"site":2,"lane":3,"phase":phase})
}
fn batch(after: u64, next: u64, events: Vec<Value>) -> Value {
    json!({"op":"events.read","v":1,"run":1,"revision":2,"after":after,"next":next,"events":events})
}
fn ready() -> Reader {
    let mut r = reader();
    assert_eq!(send(&mut r, snap(1)), Change::Replaced);
    r
}

#[test]
fn rejects_bad_framing_and_fields_without_leaking_payloads() {
    for (run, rev, size, count) in [
        (0, 2, 4096, 1),
        (1, 0, 4096, 1),
        (1, 2, 4095, 1),
        (1, 2, 1_048_577, 1),
        (1, 2, 4096, 0),
        (1, 2, 4096, 257),
    ] {
        assert!(Reader::new(run, rev, size, count).is_none());
    }
    let mut r = reader();
    for n in [0u32, 4097, u32::MAX] {
        assert!(r.body_len(n.to_be_bytes()).is_none());
    }
    assert_eq!(r.body_len(4096u32.to_be_bytes()), Some(4096));
    let bytes = frame(&serde_json::to_vec(&snap(1)).unwrap());
    for end in 0..bytes.len() {
        r.reconnect();
        assert_eq!(r.receive(&bytes[..end]), Change::Disconnected);
        assert!(r.view().is_none());
    }
    for bad in [
        frame(&[255]),
        frame(b"{}"),
        [bytes.clone(), bytes].concat(),
        frame(
            snap(1)
                .to_string()
                .replace("\"v\":1", "\"v\":1,\"v\":1")
                .as_bytes(),
        ),
    ] {
        r.reconnect();
        assert_eq!(r.receive(&bad), Change::Disconnected);
    }
    for (k, v) in [
        ("v", json!(2)),
        ("run", json!(3)),
        ("revision", json!(5)),
        ("prompt", json!("forbidden")),
        ("op", json!("cancel")),
        ("sites", json!([2, 2])),
        ("edges", json!([[3, 4]])),
        ("max_id", json!(4)),
        ("through", json!(0)),
    ] {
        let mut bad = snap(1);
        bad[k] = v;
        assert_eq!(send(&mut reader(), bad), Change::Disconnected);
    }
    let mut bad = snap(1);
    bad["active"][0]["command"] = json!("forbidden");
    assert_eq!(send(&mut reader(), bad), Change::Disconnected);
}

#[test]
fn failed_batch_cannot_commit_a_prefix_or_roll_back_the_cursor() {
    for (after, next, seq, phase) in [
        (1, 3, 4, "returned"),
        (1, 4, 3, "returned"),
        (0, 3, 3, "returned"),
        (1, 3, 3, "waiting"),
    ] {
        let mut r = ready();
        let first = event(2, "waiting");
        assert_eq!(
            send(&mut r, batch(after, next, vec![first, event(seq, phase)])),
            Change::Gap
        );
        assert_eq!(r.status(), Status::NeedSnapshot);
        let view = r.view().unwrap();
        assert_eq!(view.through, 1);
        assert_eq!(view.active[&5].phase, State::Running);
        assert_eq!(send(&mut r, snap(3)), Change::Replaced);
        assert!(r.history_lost());
    }
    let mut r = reader();
    send(&mut r, snap(u64::MAX));
    assert_eq!(
        send(&mut r, batch(u64::MAX, 0, vec![event(0, "returned")])),
        Change::Gap
    );
}

#[test]
fn history_loss_requires_fresh_snapshot_and_keeps_the_gap() {
    let mut r = ready();
    assert_eq!(
        send(
            &mut r,
            json!({"v":1,"op":"gap","run":1,"revision":2,"after":1,"through":5})
        ),
        Change::Gap
    );
    for mut bad in [snap(4), snap(5)] {
        if bad["through"] == 5 {
            bad["sites"] = json!([2, 3, 4]);
        }
        assert_eq!(send(&mut r, bad), Change::Disconnected);
        assert_eq!(r.view().unwrap().through, 1);
        r.reconnect();
    }
    assert_eq!(send(&mut r, snap(5)), Change::Replaced);
    assert!(r.history_lost());
    let done = batch(5, 6, vec![event(6, "returned")]);
    assert_eq!(send(&mut r, done.clone()), Change::Applied);
    assert_eq!(send(&mut r, done), Change::Duplicate);
    assert!(r.view().unwrap().active.is_empty());
    assert_eq!(
        send(&mut r, batch(6, 7, vec![event(7, "running")])),
        Change::Gap
    );
    assert_eq!(send(&mut r, snap(7)), Change::Disconnected);
}

#[test]
fn unsolicited_events_and_identity_changes_do_not_cross_runs() {
    assert_eq!(
        send(&mut reader(), batch(0, 0, vec![])),
        Change::Disconnected
    );
    let mut r = ready();
    let mut b = batch(1, 2, vec![event(2, "returned")]);
    b["run"] = json!(2);
    assert_eq!(send(&mut r, b), Change::Disconnected);
    assert_eq!(send(&mut r, snap(3)), Change::Disconnected);
    assert_eq!(r.view().unwrap().through, 1);
    r.reconnect();
    assert_eq!(send(&mut r, snap(1)), Change::Replaced);
    assert!(!r.history_lost());
    let mut b = batch(1, 2, vec![event(2, "returned")]);
    b["events"][0]["lane"] = json!(2);
    assert_eq!(send(&mut r, b), Change::Gap);
    assert_eq!(send(&mut r, snap(3)), Change::Replaced);
    assert_eq!(
        send(
            &mut r,
            batch(
                3,
                6,
                vec![
                    event(4, "waiting"),
                    event(5, "running"),
                    event(6, "returned")
                ]
            )
        ),
        Change::Disconnected
    );
}

#[test]
fn aliases_and_events_must_be_named_objects() {
    let mut bad = snap(1);
    bad["active"][0] = json!([5, 2, 3, "running"]);
    assert_eq!(send(&mut reader(), bad), Change::Disconnected);
    let e = json!([2, 5, 2, 3, "waiting"]);
    assert_eq!(
        send(&mut ready(), batch(1, 2, vec![e])),
        Change::Disconnected
    );
    let mut bad = snap(1);
    bad["active"][0]["phase"] = json!({"running":null});
    assert_eq!(send(&mut reader(), bad), Change::Disconnected);
}
