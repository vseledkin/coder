//! Maintain admission, dispatch and retry order under the scheduler lock.

// Rust guideline compliant 2026-08-12

use super::{Event, Lease};
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Debug, Default)]
pub(super) struct Queue {
    pub(super) ready: VecDeque<Lease>,
    pub(super) running: HashMap<u64, u64>,
    pub(super) retired: HashSet<u64>,
    pub(super) events: Vec<Event>,
}

impl Queue {
    pub(super) fn submit(&mut self, id: u64) -> bool {
        if self.retired.contains(&id)
            || self.running.contains_key(&id)
            || self.ready.iter().any(|job| job.id == id)
        {
            return false;
        }
        self.ready.push_back(Lease { id, attempt: 1 });
        true
    }
    pub(super) fn claim(&mut self) -> Option<Lease> {
        let lease = self.ready.pop_front()?;
        self.running.insert(lease.id, lease.attempt);
        Some(lease)
    }
    pub(super) fn retry(&mut self, lease: Lease) -> bool {
        let Some(attempt) = lease.attempt.checked_add(1) else {
            return false;
        };
        if self.running.get(&lease.id) != Some(&lease.attempt) {
            return false;
        }
        self.running.remove(&lease.id);
        let next = Lease {
            id: lease.id,
            attempt,
        };
        self.ready.push_back(next);
        true
    }
}
