//! Retire a job and publish its notification in the same critical section.

// Rust guideline compliant 2026-08-12

use super::{Event, Lease, queue::Queue};

impl Queue {
    fn retire(&mut self, id: u64, event: Event) -> bool {
        if !self.retired.insert(id) {
            return false;
        }
        self.events.push(event);
        true
    }
    pub(super) fn cancel(&mut self, id: u64) -> bool {
        let active = self.running.remove(&id).is_some();
        let queued = self.ready.iter().any(|job| job.id == id);
        if !active && !queued {
            return false;
        }
        if queued {
            self.ready.retain(|job| job.id != id);
        }
        self.retire(id, Event::Canceled(id))
    }
    pub(super) fn finish(&mut self, lease: Lease) -> bool {
        if self.running.get(&lease.id) != Some(&lease.attempt) {
            return false;
        }
        self.running.remove(&lease.id);
        self.retire(lease.id, Event::Finished(lease.id))
    }
    pub(super) fn drain(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }
}
