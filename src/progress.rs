//! Schedule bounded progress reminders on requests the agent already needs.

// Rust guideline compliant 2026-08-12

mod reminder;

pub(crate) use reminder::Reminder;
use unicode_width::UnicodeWidthChar;

// Keep this note byte-compatible with the reference runtime's progress module.
pub(crate) const REMINDER: &str = concat!(
    "[harness] The user hasn't heard from you in a while. As you continue, keep them updated when there's ",
    "something to tell: a finding, a change of plan, or a blocker. One short sentence is enough; don't ",
    "narrate internal deliberation or invent progress. If work remains, include the update with your next ",
    "tool call in the same response."
);

/// Does the assistant's text include anything visible to the user?
pub(crate) fn visible(reply: &str) -> bool {
    // Strip ANSI sequences for this check only. Preserve the original answer,
    // including intentional whitespace, when storing or returning it.
    let cleaned;
    let text = if reply.contains('\x1b') {
        cleaned = crate::terminal::clean(reply);
        &cleaned
    } else {
        reply
    };
    text.chars()
        .any(|c| !c.is_whitespace() && c.width().is_some_and(|width| width > 0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{Duration, Instant};

    #[test]
    fn long_tools_count_but_only_after_a_silent_response() {
        let mut now = Instant::now();
        let mut progress = Reminder::new(now);
        let mut measured = vec![];
        now += Duration::from_secs(120);
        let mut check = |p: &mut Reminder, time, expected| {
            let actual = p.due(time);
            assert_eq!(actual, expected);
            measured.push(u64::from(actual.unwrap_or(0)));
        };
        check(&mut progress, now, None);
        progress.observe(false, now);
        check(&mut progress, now, Some(1));
        check(&mut progress, now, None);
        progress.observe(false, now);
        check(&mut progress, now + Duration::from_secs(59), None);
        check(&mut progress, now + Duration::from_secs(60), Some(2));
        crate::receipts::observe("timedNotes.json", &[measured]);
    }

    #[test]
    fn three_reminders_at_most_until_a_visible_update() {
        let now = Instant::now();
        let mut progress = Reminder::new(now);
        for n in 1..=20 {
            progress.observe(false, now);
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
        progress.observe(true, now);
        assert_eq!(progress.due(now + Duration::from_secs(60)), None);
        progress.observe(false, now);
        assert_eq!(progress.due(now + Duration::from_secs(60)), Some(1));
    }
}
