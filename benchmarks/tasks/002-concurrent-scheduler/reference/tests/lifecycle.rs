//! Public contract examples for admission, cancellation, retries and delivery.

// Rust guideline compliant 2026-08-12

use dispatch::{Event, Scheduler};

#[test]
fn accepted_jobs_run_in_submission_order() {
    let s = Scheduler::default();
    for id in [8, 3, 7] {
        assert!(s.submit(id));
    }
    assert!(!s.submit(3));
    assert_eq!(s.claim().unwrap().id(), 8);
}
#[test]
fn cancellation_preserves_neighbors() {
    let s = Scheduler::default();
    for id in [11, 12, 13] {
        s.submit(id);
    }
    assert!(s.cancel(12));
    assert_eq!(s.ready(), [11, 13]);
}
#[test]
fn previous_worker_cannot_finish_new_attempt() {
    let s = Scheduler::default();
    s.submit(8);
    let first = s.claim().unwrap();
    assert_eq!(first.attempt(), 1);
    assert!(s.retry(first));
    let second = s.claim().unwrap();
    assert_eq!(second.attempt(), 2);
    assert!(!s.finish(first));
    assert!(s.finish(second));
    assert_eq!(s.drain(), [Event::Finished(8)]);
}
#[test]
fn retries_go_behind_waiters() {
    let s = Scheduler::default();
    s.submit(42);
    let job = s.claim().unwrap();
    s.submit(19);
    assert!(s.retry(job));
    assert_eq!(s.ready(), [19, 42]);
}
#[test]
fn settled_jobs_do_not_reopen() {
    let s = Scheduler::default();
    s.submit(0);
    let t = s.claim().unwrap();
    assert!(s.finish(t));
    assert!(!s.finish(t));
    assert!(!s.cancel(0));
    assert_eq!(s.drain(), [Event::Finished(0)]);
    assert!(s.drain().is_empty());
    assert!(!s.submit(0));
}
