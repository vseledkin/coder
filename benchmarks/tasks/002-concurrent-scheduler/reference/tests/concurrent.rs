//! Force observable interleavings with synchronization, not wall-clock sleeps.

// Rust guideline compliant 2026-08-12

use dispatch::{Event, Scheduler};
use std::{sync::Barrier, thread};

#[test]
fn cancel_after_claim_fences_the_worker() {
    let s = Scheduler::default();
    let worker = s.clone();
    s.submit(21);
    let gate = Barrier::new(2);
    thread::scope(|scope| {
        let handle = scope.spawn(|| {
            let lease = worker.claim();
            gate.wait();
            gate.wait();
            worker.finish(lease.unwrap())
        });
        gate.wait();
        let canceled = s.cancel(21);
        gate.wait();
        assert!(canceled);
        assert!(!handle.join().unwrap());
    });
    assert_eq!(s.drain(), [Event::Canceled(21)]);
}
#[test]
fn workers_share_each_job_once() {
    let s = Scheduler::default();
    for id in 1..=32 {
        s.submit(id);
    }
    thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(lease) = s.claim() {
                    assert!(s.finish(lease));
                }
            });
        }
    });
    let mut ids: Vec<_> = s
        .drain()
        .into_iter()
        .map(|e| match e {
            Event::Finished(id) => id,
            _ => panic!("Unexpected cancellation"),
        })
        .collect();
    ids.sort_unstable();
    assert_eq!(ids, (1..=32).collect::<Vec<_>>());
}
