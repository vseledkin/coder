//! Schedule bounded progress reminders on requests the agent already needs.

// Rust guideline compliant 2026-08-12

use std::time::{Duration, Instant};

// Keep this note byte-compatible with the reference runtime's progress module.
pub(crate) const REMINDER: &str = concat!(
    "[harness] The user hasn't heard from you in a while. As you continue, keep them updated when there's ",
    "something to tell: a finding, a change of plan, or a blocker. One short sentence is enough; don't ",
    "narrate internal deliberation or invent progress. If work remains, include the update with your next ",
    "tool call in the same response."
);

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

    pub(crate) fn observe(&mut self, reply: &str, now: Instant) {
        if reply.trim().is_empty() {
            self.silent = self.silent.saturating_add(1);
        } else {
            *self = Self::new(now);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_tools_count_but_only_after_a_silent_response() {
        let mut now = Instant::now();
        let mut progress = Reminder::new(now);
        now += Duration::from_secs(120);
        assert_eq!(progress.due(now), None);
        progress.observe("", now);
        assert_eq!(progress.due(now), Some(1));
        assert_eq!(progress.due(now), None);
        progress.observe("  ", now);
        assert_eq!(progress.due(now + Duration::from_secs(59)), None);
        assert_eq!(progress.due(now + Duration::from_secs(60)), Some(2));
    }

    #[test]
    fn three_reminders_at_most_until_a_visible_update() {
        let now = Instant::now();
        let mut progress = Reminder::new(now);
        for n in 1..=20 {
            progress.observe(" ", now);
            assert_eq!(
                progress.due(now),
                match n {
                    5 => Some(1),
                    10 => Some(2),
                    15 => Some(3),
                    _ => None,
                }
            );
        }
        progress.observe("Checking the results.", now);
        assert_eq!(progress.due(now + Duration::from_secs(60)), None);
        progress.observe("", now);
        assert_eq!(progress.due(now + Duration::from_secs(60)), Some(1));
    }
}
