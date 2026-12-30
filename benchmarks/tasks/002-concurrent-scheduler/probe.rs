//! Observe only the public API. No wall-clock outcomes enter the oracle.

// Rust guideline compliant 2026-08-12

use dispatch::{Event, Lease, Scheduler};
use std::{sync::Barrier, thread};

fn queue(ids: &[u64]) -> Scheduler {
    let s = Scheduler::default();
    for &id in ids {
        s.submit(id);
    }
    s
}
fn running() -> (Scheduler, Lease) {
    let s = queue(&[4]);
    let lease = s.claim().expect("Missing running job");
    (s, lease)
}
fn reissued() -> (Scheduler, Lease, Lease) {
    let (s, old) = running();
    s.retry(old);
    let new = s.claim().expect("Missing retried job");
    (s, old, new)
}
fn events(s: &Scheduler) -> Vec<u64> {
    s.drain()
        .into_iter()
        .map(|event| match event {
            Event::Finished(id) => 10 * id + 1,
            Event::Canceled(id) => 10 * id + 2,
        })
        .collect()
}

// A missing or inconsistent event, two winners or a wrong terminal ID fail.
fn race(cancel: bool) -> u64 {
    let (s, lease) = running();
    let other = s.clone();
    let gate = Barrier::new(2);
    let (finished, won) = thread::scope(|scope| {
        let h = scope.spawn(|| {
            gate.wait();
            other.finish(lease)
        });
        gate.wait();
        let won = if cancel { s.cancel(4) } else { s.finish(lease) };
        (h.join().expect("Worker failed"), won)
    });
    let expected = if won && cancel { 42 } else { 41 };
    u64::from(finished != won && events(&s) == [expected])
}
fn main() {
    let mut checks = Vec::new();
    checks.push(queue(&[7, 7]).ready());
    checks.push(
        queue(&[9, 3, 8])
            .claim()
            .map(Lease::id)
            .into_iter()
            .collect(),
    );
    let s = queue(&[3, 5, 8]);
    s.cancel(5);
    checks.push(s.ready());
    let (s, _) = running();
    s.cancel(4);
    checks.push(events(&s));
    let (s, old, _) = reissued();
    s.finish(old);
    checks.push(events(&s));
    let (s, t) = running();
    s.submit(8);
    s.retry(t);
    checks.push(s.ready());
    let (s, t) = running();
    s.finish(t);
    s.finish(t);
    checks.push(events(&s));
    let s = queue(&[6]);
    s.cancel(6);
    checks.push(vec![s.drain().len() as u64, s.drain().len() as u64]);
    let s = queue(&[9, 3]);
    let t = s.claim().unwrap();
    s.claim();
    s.cancel(3);
    s.finish(t);
    checks.push(events(&s));
    let (s, _) = running();
    s.cancel(4);
    s.drain();
    s.submit(4);
    checks.push(s.ready());
    let (s, _, new) = reissued();
    s.finish(new);
    checks.push(events(&s));
    let (s, old, _) = reissued();
    s.retry(old);
    checks.push(s.ready());
    let s = queue(&[]);
    s.cancel(0);
    checks.push(events(&s));
    let (s, t) = running();
    s.finish(t);
    s.cancel(4);
    checks.push(events(&s));
    checks.push(vec![race(false)]);
    checks.push(vec![race(true), race(true)]);
    println!("{checks:?}");
}
