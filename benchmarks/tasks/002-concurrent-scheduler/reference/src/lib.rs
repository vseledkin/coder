//! A shared, nonblocking FIFO job scheduler.
//!
//! Clones share a queue. Each call is atomic. An ID can be submitted only
//! once, even after terminal notifications have been drained. A claim removes
//! the oldest waiting job and yields a lease numbered from one. A retry puts
//! that job at the tail with a new attempt. Only the current running lease
//! may retry or finish. Canceling a queued or running job retires only that
//! job. Finish and cancel race: exactly one wins and publishes one event.
//! Drain returns unseen events in settlement order, consuming them once.
//! Invalid operations return false without changing any state.

// Rust guideline compliant 2026-08-12

mod queue;
mod settlement;

use queue::Queue;
use std::sync::{Arc, Mutex};

/// A capability for a particular running attempt.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Lease {
    id: u64,
    attempt: u64,
}

impl Lease {
    /// Return the submitted ID.
    pub fn id(self) -> u64 {
        self.id
    }
    /// Return the one-based attempt number.
    pub fn attempt(self) -> u64 {
        self.attempt
    }
}

/// A terminal notification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Event {
    Finished(u64),
    Canceled(u64),
}

/// Clonable handle to a shared scheduler.
#[derive(Clone, Debug, Default)]
pub struct Scheduler(Arc<Mutex<Queue>>);

impl Scheduler {
    fn state(&self) -> std::sync::MutexGuard<'_, Queue> {
        self.0.lock().expect("scheduler state poisoned")
    }
    /// Append a new ID if it was never submitted.
    pub fn submit(&self, id: u64) -> bool {
        self.state().submit(id)
    }
    /// Claim the oldest queued attempt, or return None immediately.
    pub fn claim(&self) -> Option<Lease> {
        self.state().claim()
    }
    /// Requeue the current attempt unless its counter is exhausted.
    pub fn retry(&self, lease: Lease) -> bool {
        self.state().retry(lease)
    }
    /// Finish only the current running lease.
    pub fn finish(&self, lease: Lease) -> bool {
        self.state().finish(lease)
    }
    /// Retire an active job, queued or running.
    pub fn cancel(&self, id: u64) -> bool {
        self.state().cancel(id)
    }
    /// Snapshot waiting IDs in dispatch order.
    pub fn ready(&self) -> Vec<u64> {
        self.state().ready.iter().map(|t| t.id).collect()
    }
    /// Consume terminal events since the previous drain.
    pub fn drain(&self) -> Vec<Event> {
        self.state().drain()
    }
}
