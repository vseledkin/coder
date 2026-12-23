//! Delay transient status changes without delaying data, input, or completed results.

// Rust guideline compliant 2026-08-12

use super::Screen;
use std::time::{Duration, Instant};

pub(super) const ACTIVITY_DELAY: Duration = Duration::from_millis(200);

#[derive(Default)]
pub(super) struct Activity {
    pub label: Option<String>,
    pending: Option<(Instant, String)>,
    preview: Preview,
}

// Keep the space, never the old output. Even a pending next command can
// keep the slot open, but only visible output can open it in the first place.
#[derive(Default, PartialEq)]
enum Preview {
    #[default]
    Closed,
    Open,
    Cooling(Instant),
}

impl Activity {
    pub(super) fn reserves_preview(&self) -> bool {
        self.preview != Preview::Closed
    }

    fn update_preview(&mut self, now: Instant, running: bool, output: bool) -> bool {
        let reserved = self.reserves_preview();
        self.preview = match self.preview {
            _ if output || running && reserved => Preview::Open,
            Preview::Open => Preview::Cooling(now),
            Preview::Cooling(at) if now.duration_since(at) < ACTIVITY_DELAY => Preview::Cooling(at),
            _ => Preview::Closed,
        };
        reserved != self.reserves_preview()
    }
}

impl Screen {
    // Only a different label restarts the delay. Incoming tokens and keyboard
    // events must not keep postponing a long-running operation.
    pub(super) fn refresh_activity(&mut self, now: Instant, dirty: bool) -> bool {
        let mut changed = self.log.reveal_steps(now);
        if !self.expanded && self.busy.is_some() {
            let output = self
                .log
                .running()
                .is_some_and(|step| !step.output.is_empty());
            changed |= self
                .activity
                .update_preview(now, self.log.command_pending(), output);
        } else {
            self.activity.preview = Preview::Closed;
        }
        if dirty && self.busy.is_some() {
            let label = if self.log.partial.is_empty() {
                self.thought_title().unwrap_or("Thinking")
            } else {
                "Writing"
            };
            if self.activity.label.as_deref() == Some(label) {
                self.activity.pending = None;
            } else if self
                .activity
                .pending
                .as_ref()
                .is_none_or(|(_, next)| next != label)
            {
                self.activity.pending = Some((now, label.to_owned()));
            }
        }
        if let Some((_, label)) = self
            .activity
            .pending
            .take_if(|(since, _)| now.duration_since(*since) >= ACTIVITY_DELAY)
        {
            self.activity.label = Some(label);
            changed = true;
        }
        changed
    }

    pub(super) fn retry_countdown(&self, now: Instant) -> Option<(u64, &str)> {
        let (at, delay, reason) = self.retry_wait.as_ref()?;
        let elapsed = now.duration_since(*at);
        if elapsed < ACTIVITY_DELAY {
            return None;
        }
        let left = delay.saturating_sub(elapsed);
        Some((left.as_secs_f64().ceil() as u64, reason))
    }

    // Use the same rounded cell count for scheduling and painting. The bar
    // can stay on screen after the animation has reached its final length.
    pub(super) fn edit_bar(&self, now: Instant, width: usize) -> Option<(usize, usize)> {
        let (start, before, after) = self.edit?;
        let elapsed = now.duration_since(start).checked_sub(ACTIVITY_DELAY)?;
        let t = (elapsed.as_secs_f64() / 1.6).min(1.);
        let share = before + (t * t * (3. - 2. * t)) * (after - before);
        let n = width.saturating_sub(12).min(48);
        let filled = ((n as f64 * share).round() as usize).min(n);
        Some((filled, n - filled))
    }

    pub(super) fn activity_tick(&self, drawn: Instant, now: Instant, width: usize) -> bool {
        if self.models.loading_hidden(drawn) != self.models.loading_hidden(now) {
            return true;
        }
        if self.dialog.is_some() || self.models.waiting.is_some() {
            return false;
        }
        if self.voice.animating() {
            // The recording meter and spinners move about 12 times a second.
            return now.duration_since(drawn) >= Duration::from_millis(80);
        }
        if self.edit.is_some() {
            return self.edit_bar(drawn, width) != self.edit_bar(now, width);
        }
        let Some(start) = self.busy else {
            return false;
        };
        let tick = |at| now.duration_since(at).as_secs() != drawn.duration_since(at).as_secs();
        tick(start)
            || self
                .log
                .running()
                .and_then(|step| step.started)
                .is_some_and(tick)
            || self.retry_countdown(now) != self.retry_countdown(drawn)
    }
}
