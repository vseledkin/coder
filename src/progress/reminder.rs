//! Schedule bounded progress reminders on requests the agent already needs.

// Rust guideline compliant 2026-08-12

use std::time::{Duration, Instant};

const SILENT_RESPONSES: u8 = 5;
const SILENT_TIME: Duration = Duration::from_secs(60);
const MAX_REMINDERS: u8 = 3;

/// One user's turn, reset only by visible assistant text or another user message.
pub(crate) struct Reminder {
    since: Instant,
    silent: u8,
    sent: u8,
}

impl Reminder {
    pub(crate) fn new(now: Instant) -> Self {
        Self {
            since: now,
            silent: 0,
            sent: 0,
        }
    }

    pub(crate) fn observe(&mut self, visible: bool, now: Instant) {
        if visible {
            *self = Self::new(now);
        } else {
            self.silent = self.silent.saturating_add(1);
        }
    }

    /// Re-arm after emitting a note so slow operations cannot stack reminders.
    pub(crate) fn due(&mut self, now: Instant) -> Option<u8> {
        if self.silent == 0
            || self.sent >= MAX_REMINDERS
            || (self.silent < SILENT_RESPONSES && now.duration_since(self.since) < SILENT_TIME)
        {
            return None;
        }
        self.sent += 1;
        self.silent = 0;
        self.since = now;
        Some(self.sent)
    }
}
