//! Compose the log, activity line, editable draft and footer in Ratatui.

// Rust guideline compliant 2026-08-12

use super::{
    PREVIEW_LINES, Screen,
    input::COMMANDS,
    theme::fit,
    transcript::{self, duration},
    voice::Cursor,
};
use crate::goal::Status;
use ratatui::{
    Frame,
    layout::{Constraint, Layout, Position, Rect},
    style::Stylize,
    text::Line,
    widgets::Paragraph,
};
use std::time::Instant;
use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

// The ID stays with a reply through interleaved notices, completion and
// history eviction. The index is only a fast path for unchanged positions.
#[derive(Clone, Copy)]
enum Anchor {
    Banner,
    Entry { id: u64, index: usize },
}

#[derive(Clone, Copy)]
pub(super) struct ScrollAnchor {
    target: Anchor,
    offset: usize,
    scroll: usize,
}

impl ScrollAnchor {
    fn capture(top: usize, scroll: usize, banner: usize, log: &super::Log) -> Self {
        let cached = log.rows.lines.len();
        let (target, offset) = match top.checked_sub(banner) {
            None => (Anchor::Banner, top),
            Some(row) if row >= cached => (
                Anchor::Entry {
                    id: log.live_id,
                    index: log.entries.len(),
                },
                row - cached,
            ),
            Some(row) => {
                let index = log.starts.partition_point(|&start| start <= row) - 1;
                (
                    Anchor::Entry {
                        id: log.entries[index].0,
                        index,
                    },
                    row - log.starts[index],
                )
            }
        };
        Self {
            target,
            offset,
            scroll,
        }
    }

    fn top(self, scroll: usize, banner: usize, log: &super::Log) -> usize {
        let cached = log.rows.lines.len();
        let row = match self.target {
            Anchor::Banner => self.offset,
            Anchor::Entry { id, .. } if id == log.live_id => banner + cached + self.offset,
            Anchor::Entry { id, index } => {
                let at = if log.entries.get(index).is_some_and(|entry| entry.0 == id) {
                    Some(index)
                } else {
                    log.entries.iter().position(|entry| entry.0 == id)
                };
                match at {
                    Some(i) => {
                        let end = log.starts.get(i + 1).copied().unwrap_or(cached);
                        banner + (log.starts[i] + self.offset).min(end.saturating_sub(1))
                    }
                    // The anchored entry itself was discarded. Use the closest
                    // remaining position, not an offset inside unrelated text.
                    None => banner + log.starts.get(index).copied().unwrap_or(cached),
                }
            }
        };
        // Only wheel/page input since the last frame should move the anchor.
        (row + self.scroll).saturating_sub(scroll)
    }
}

type Row = Line<'static>;

pub(super) const SHORTCUTS: [(&str, &str); 18] = [
    ("/", "commands"),
    ("@", "mention a file"),
    ("!", "shell command"),
    ("enter", "send"),
    ("alt+enter", "new line"),
    ("↑ ↓", "history"),
    ("ctrl+r", "search history"),
    ("ctrl+g", "edit in $EDITOR"),
    ("alt+p", "switch model"),
    ("esc", "stop the model"),
    ("esc esc", "rewind, or clear"),
    ("ctrl+o", "command output"),
    ("ctrl+v", "paste an image"),
    ("pgup pgdn", "scroll"),
    ("ctrl+f", "search"),
    ("alt+↑ ↓", "your messages"),
    ("ctrl+l", "redraw"),
    ("ctrl+d", "quit"),
];

impl Screen {
    fn menu(&mut self, w: usize, h: usize, now: Instant) -> Vec<Row> {
        let p = self.theme;
        let mut rows = vec![];
        if self.help {
            let cols = (w.saturating_sub(1) / 29).clamp(1, 3);
            let count = SHORTCUTS.len().div_ceil(cols);
            let lines = if count > h {
                h.saturating_sub(1).max(1)
            } else {
                count
            };
            self.help_page = self.help_page.min(count.div_ceil(lines) - 1);
            for r in (self.help_page * lines..count).take(lines) {
                let mut line = Row::default();
                for i in 0..cols {
                    if let Some((k, v)) = SHORTCUTS.get(r + i * count) {
                        line.push_span(format!("  {k:<10}").fg(p.accent));
                        line.push_span(format!("{v:<17}").fg(p.dim));
                    }
                }
                rows.push(line);
            }
            if lines < count {
                rows.push(
                    Row::from(format!(
                        " {}/{} · ↑↓ more · esc close",
                        self.help_page + 1,
                        count.div_ceil(lines)
                    ))
                    .fg(p.dim),
                );
            }
            return rows;
        }
        if let Some((_, delete)) = &self.session_picker.edit {
            rows.push(
                Row::from(if *delete {
                    "Move session to trash? y confirm · Esc cancel"
                } else {
                    "Rename · Enter save · Esc cancel"
                })
                .fg(p.accent),
            );
            return rows;
        }
        if self.session_picker.active && self.input.starts_with("/resume ") {
            rows.push(
                Row::from(if self.session_picker.all {
                    "All folders · Ctrl+A here · Ctrl+R rename · Ctrl+D trash"
                } else {
                    "Here · Ctrl+A all folders · Ctrl+R rename · Ctrl+D trash"
                })
                .fg(p.dim),
            );
        }
        if !self.menu_closed
            && self.input[..self.cursor].starts_with("/effort ")
            && self.prompt().is_none()
            && !self.pasted_message()
        {
            let options = &self.status.efforts;
            let note = if options.levels.is_empty() {
                "not configurable"
            } else {
                options.label()
            };
            rows.push(Row::from(fit(&format!("  Effort · {note}"), w)).fg(p.dim));
        }
        let values = self.choices();
        let picking = self.picking_model();
        if !picking {
            self.models.closed();
            self.model_menu.close();
        } else if let Some(note) = self.model_menu.status() {
            rows.push(Row::from(fit(&note, w)).fg(p.dim));
        }
        if values.is_empty() {
            if picking && self.status.source.is_some() && !self.models.loading_hidden(now) {
                rows.push(Row::from(format!("  {}", self.models.hint())).fg(p.dim));
            }
            return rows;
        }
        let n = values.len();
        self.selected = self.selected.min(n - 1);
        let limit = 8.min(h.saturating_sub(1).max(1));
        let start = self
            .selected
            .saturating_sub(limit / 2)
            .min(n.saturating_sub(limit));
        let col = (values.iter().map(|s| s.width()).max().unwrap_or(0) + 3)
            .min(40)
            .min(
                w.saturating_sub(if picking { (w / 2).min(32) } else { 4 })
                    .max(1),
            );
        for (i, label) in values.iter().enumerate().skip(start).take(limit) {
            let picked = i == self.selected;
            let desc = COMMANDS
                .iter()
                .find(|(k, _)| label.strip_prefix('/') == Some(*k))
                .map(|(_, s)| *s)
                .unwrap_or_default();
            let desc = label
                .strip_prefix('/')
                .and_then(|key| self.commands.get(key))
                .map_or(desc, String::as_str);
            let desc = self
                .sessions
                .iter()
                .find_map(|(id, title)| {
                    (label.strip_prefix("/resume ") == Some(id)).then_some(title.as_str())
                })
                .unwrap_or(desc);
            let connection;
            let desc = if picking && let Some(source) = self.status.source.as_ref() {
                connection = self.model_menu.description(
                    i,
                    &source.route.model,
                    self.status.antigravity.as_deref(),
                );
                &connection
            } else {
                desc
            };
            let description = !desc.is_empty() && w >= col + if picking { 9 } else { 16 };
            let display;
            let label = if label.starts_with('@') && label.contains(['\n', '\t']) {
                display = label.replace('\n', "\\n").replace('\t', "\\t");
                display.as_str()
            } else {
                label
            };
            let s = fit(
                label.lines().next().unwrap_or_default(),
                if description { col - 1 } else { w - 3 },
            );
            let pad = col.saturating_sub(s.width());
            let mut row = Row::from(vec![
                if picked {
                    " ❯ ".fg(p.accent)
                } else {
                    "   ".into()
                },
                if picked {
                    s.bold().fg(p.accent)
                } else {
                    s.fg(p.text)
                },
            ]);
            if description {
                row.push_span(" ".repeat(pad));
                row.push_span(fit(desc, w - col - 4).fg(if picked { p.text } else { p.dim }));
            }
            rows.push(row);
        }
        if n > limit {
            rows.push(
                Row::from(format!("   {} of {n} · ↑↓ for more", self.selected + 1)).fg(p.dim),
            );
        }
        rows
    }

    fn composer(&self, w: usize, caret: Option<&'static str>) -> (Vec<Row>, usize, usize) {
        let p = self.theme;
        let shell = self.shell_mode();
        let prefix = if self.prompt() == Some(super::Prompt::Find) {
            "⌕ search: "
        } else if self.prompt() == Some(super::Prompt::History) {
            "⌕ history: "
        } else if shell {
            ""
        } else {
            "› "
        };
        let mut row = Row::from(prefix.fg(p.accent).bold());
        let mut rows = vec![];
        let mut x = prefix.width();
        let mut cursor = None;
        let mut text = String::new();
        let (shown, at) = self.display_draft();
        // Folded paste labels have display offsets rather than draft offsets.
        let voice = self
            .edits
            .speech
            .as_ref()
            .filter(|_| matches!(shown, std::borrow::Cow::Borrowed(_)))
            .map(super::voice::Speech::highlight);
        let color = |i: usize| match voice {
            Some((start, stable, end)) if i >= start && i < end => {
                if i < stable {
                    p.accent
                } else {
                    p.dim
                }
            }
            _ => p.text,
        };
        let mut current = p.text;
        // Insert the caret as one wrapping unit, not as draft bytes. Retain
        // the original byte offsets for highlighting and folded paste labels.
        let (left, right) = shown.split_at(at);
        let cells = left
            .grapheme_indices(true)
            .map(|(i, ch)| (i, ch, false))
            .chain(caret.map(|glyph| (at, glyph, true)))
            .chain(
                right
                    .grapheme_indices(true)
                    .map(|(i, ch)| (at + i, ch, false)),
            );
        for (i, ch, marker) in cells {
            if color(i) != current {
                row.push_span(std::mem::take(&mut text).fg(current));
                current = color(i);
            }
            if x + ch.width() > w || ch == "\n" {
                if ch == "\n" && i == at && caret.is_none() {
                    cursor = Some((x.min(w - 1), rows.len()));
                }
                row.push_span(std::mem::take(&mut text).fg(current));
                rows.push(row);
                row = Row::from("  ");
                x = 2;
                if ch == "\n" {
                    continue;
                }
            }
            if i == at && (marker || caret.is_none()) {
                cursor = Some((x, rows.len()));
            }
            if marker {
                row.push_span(std::mem::take(&mut text).fg(current));
                row.push_span(ch.to_owned().fg(p.accent).bold());
                x += ch.width();
                continue;
            }
            if shell && i == 0 {
                row.push_span("! ".fg(p.shell).bold());
                x += 2;
            } else {
                text.push_str(ch);
                x += ch.width();
            }
        }
        row.push_span(text.fg(current));
        if shown == "/voice "
            && at == shown.len()
            && self.prompt().is_none()
            && self.session_picker.edit.is_none()
            && !self.pasted_message()
            && !matches!(
                self.voice.phase,
                super::voice::Phase::Recording | super::voice::Phase::Finishing
            )
        {
            // Keep the cursor at the end of the real draft even when the hint wraps.
            cursor = Some((x, rows.len()));
            let hint = format!("[{}]", super::voice::OPTIONS.join(", "));
            for part in hint.split_inclusive(' ') {
                if row.width() + part.width() > w {
                    rows.push(row);
                    row = Row::from("  ");
                }
                row.push_span(part.to_owned().fg(p.dim));
            }
        } else if shown.is_empty() && self.prompt().is_none() && voice.is_none() && caret.is_none()
        {
            let tip = if self.foreground.is_some() {
                "Running shell command"
            } else if self.busy.is_some() {
                "Write to the model; it reads this before its next step"
            } else if let Some(suggestion) = &self.suggestion {
                row.push_span("Tab · ".fg(p.accent));
                suggestion.as_str()
            } else {
                "Ask anything · / commands · @ files"
            };
            cursor = Some((2, 0));
            for word in tip.split_whitespace() {
                if row.width() + word.width() + usize::from(row.width() > 2) > w {
                    rows.push(row);
                    row = Row::from("  ");
                }
                if row.width() > 2 {
                    row.push_span(" ".fg(p.dim));
                }
                row.push_span(word.to_owned().fg(p.dim));
            }
        }
        rows.push(row);
        if cursor.is_none() && x >= w {
            rows.push(Row::default());
            x = 2;
        }
        let (cx, cy) = cursor.unwrap_or((x, rows.len() - 1));
        (rows, cx.min(w - 1), cy)
    }

    /// Draw the rule above the input, naming any current goal.
    ///
    /// The footer yields its hints to prices and menus. This row is always
    /// drawn, so a run that can keep spending never becomes invisible.
    fn input_rule(&self, w: usize) -> (Row, bool) {
        // Two leading strokes, a space on each side and one closing stroke.
        const FRAME: usize = 5;
        const SEPARATOR: &str = " · ";
        // A shorter excerpt of the objective is noise rather than a reminder.
        const MIN_OBJECTIVE: usize = 8;

        let p = self.theme;
        let color = if self.shell_mode() { p.shell } else { p.rule };
        let Some(goal) = self.status.live.as_ref().and_then(|s| s.goal.as_ref()) else {
            return (Row::from("─".repeat(w)).fg(color), false);
        };
        let accent = match goal.status {
            Status::Active => p.accent,
            Status::Blocked | Status::UsageLimited | Status::BudgetLimited => p.warning,
            Status::Paused | Status::Complete => p.dim,
        };
        let room = w.saturating_sub(FRAME);
        let mut title = format!("Goal{SEPARATOR}{}", goal.status.label());
        let mut left = room.saturating_sub(title.width() + SEPARATOR.width());
        let fits = title.width() <= room;
        if !fits {
            // An objective in place of the state would read as the state.
            title = "Goal".into();
            left = 0;
        }
        let mut row = Row::from("── ".fg(color));
        row.push_span(title.fg(accent).bold());
        if left >= MIN_OBJECTIVE {
            // An objective can hold 4,000 characters over several lines.
            let words: Vec<_> = goal.objective.split_whitespace().collect();
            let text = fit(&super::clean(&words.join(" ")), left);
            row.push_span(format!("{SEPARATOR}{text}").fg(p.dim));
        }
        row.push_span(" ".fg(color));
        row.push_span("─".repeat(w.saturating_sub(row.width())).fg(color));
        (row, fits && goal.status == Status::Complete)
    }

    fn footer(&self, w: usize, found: usize, compact: bool) -> Row {
        let p = self.theme;
        if self.confirming_escape() {
            let hint = if self.input.is_empty() {
                "  Esc again to rewind"
            } else {
                "  Esc again to clear the input"
            };
            return Row::from(fit(hint, w)).fg(p.accent);
        }
        if let Some((_, text)) = &self.flash {
            return Row::from(fit(text, w)).fg(p.accent);
        }
        if self.confirming_ctrl_c() {
            return Row::from(fit("  Press Ctrl-C again to quit", w)).fg(p.accent);
        }
        if let Some(row) = self.voice_footer(w, Instant::now()) {
            return row;
        }
        if self.confirming_quit() {
            return Row::from(fit(
                "  Ctrl-D again to stop and quit · Esc stops this turn",
                w,
            ))
            .fg(p.accent)
            .bold();
        }
        let hint = if self.foreground.is_some() {
            "Esc stops command".into()
        } else if self.prompt() == Some(super::Prompt::Find) {
            let result = if self.input.is_empty() {
                "type to search".into()
            } else if found == 0 {
                "no match".into()
            } else {
                format!("{} of {found}", found - self.match_at % found)
            };
            format!("{result} · enter/n older · N newer · esc close")
        } else if self.normal {
            "NORMAL · i to insert".into()
        } else if self.shell_mode() {
            "! shell · the model sees the output · !! keeps it private".into()
        } else if let Some(hint) = self.voice_hint() {
            hint.into()
        } else if self.busy.is_some() {
            "enter queues a message".into()
        } else {
            "? for shortcuts".into()
        };
        // Reserve the price before optional indicators, including when the
        // ruler collapses. Use a shorter Bash marker instead of clipping it.
        let mut right = Row::default();
        let model = &self.status.model;
        let budget = w.saturating_sub(4);
        let cost = self
            .status
            .cost
            .as_deref()
            .filter(|s| s.width() <= budget)
            .unwrap_or_default();
        // On the smallest screens spend padding before hiding permission.
        if self.status.shell_dir.is_some() && !cost.is_empty() && w < cost.width() + 11 {
            let label = if w >= cost.width() + 5 { "bash" } else { "!" };
            let free = w - label.width() - cost.width();
            let margin = (free - 1).min(2);
            let mut row = Row::from(label.fg(p.ok));
            row.push_span(" ".repeat(free - margin));
            row.push_span(cost.to_owned().fg(p.dim));
            return row;
        }
        let reserved = if cost.is_empty() { 0 } else { cost.width() + 3 };
        let mut spare = budget.saturating_sub(reserved);
        // Show both states: a missing label would be a poor way to say "off".
        // A bare "bash" always means on. Before the first status the state is
        // unknown, and an external agent does not use this permission.
        let (labels, color): (&[&str], _) = if self.status.shell_dir.is_some() {
            (&["bash on", "bash"], p.ok)
        } else if self.status.model.is_empty() || self.status.antigravity.is_some() {
            (&[], p.dim)
        } else {
            (&["bash off"], p.dim)
        };
        let bash = labels.iter().find(|label| label.width() <= spare);
        if let Some(label) = bash {
            spare = spare.saturating_sub(label.width() + 3);
        }
        if compact && let Some(b) = self.status.budget {
            let (pct, color) = super::ruler::usage(b, p);
            if pct.width() <= spare {
                spare = spare.saturating_sub(pct.width() + 3);
                right.push_span(pct.fg(color).bold());
            }
        }
        // Keep voice beside the permission indicator, independent of the
        // left-hand shortcut hint. Never truncate the model to fit a badge.
        if let Some((label, color)) = self.voice_status()
            && model.width() + 2 + label.width() <= spare
        {
            if !right.spans.is_empty() {
                right.push_span("   ");
            }
            right.push_span(label.fg(color));
        }
        if let Some(label) = bash {
            if !right.spans.is_empty() {
                right.push_span("   ");
            }
            right.push_span((*label).fg(color));
        }
        let gap = if right.spans.is_empty() { 0 } else { 3 };
        let available = budget.saturating_sub(right.width() + gap);
        let mut metrics = cost.to_owned();
        if let Some(ratio) = &self.status.ratio {
            let separator = if cost.is_empty() { "" } else { " · " };
            let text = format!("cache: {ratio}{separator}{cost}");
            if text.width() + model.width() + 2 <= available {
                metrics = text;
            }
        }
        if !metrics.is_empty() {
            if gap > 0 {
                right.push_span("   ");
            }
            right.push_span(metrics.fg(p.dim));
        }
        let room = w.saturating_sub(right.width() + 4);
        let mut left = model.clone();
        if left.width() + hint.width() + 5 <= room {
            left.push_str("   ");
            left.push_str(&hint);
        } else if self.prompt() == Some(super::Prompt::Find) || self.normal {
            left = fit(&hint, room.saturating_sub(1));
        } else if left.width() + 2 > room {
            left = fit(model, room.saturating_sub(2));
        }
        let mut row = Row::from(format!("  {left}").fg(p.dim));
        row.push_span(" ".repeat(room.saturating_sub(left.width())));
        row.spans.extend(right.spans);
        row
    }

    fn activity(&self, w: usize, limit: usize, now: Instant) -> Vec<Row> {
        let p = self.theme;
        let mut rows = vec![];
        if limit == 0 {
            return rows;
        }
        if let Some((_, before, after)) = self.edit
            && let Some((filled, empty)) = self.edit_bar(now, w)
        {
            rows.push(
                Row::from(format!(
                    " ◆ Context window · {:.1}% → {:.1}%",
                    before * 100.,
                    after * 100.
                ))
                .fg(p.text),
            );
            rows.push(Row::from(vec![
                "   ".into(),
                "━".repeat(filled).fg(p.accent),
                "━".repeat(empty).fg(p.rule),
            ]));
            rows.truncate(limit);
            return rows;
        }
        let (Some(start), Some(label)) = (self.busy, self.activity.label.as_deref()) else {
            return rows;
        };
        let elapsed = now.duration_since(start);
        let countdown;
        let phase = if let Some((seconds, reason)) = self.retry_countdown(now) {
            countdown = if seconds == 0 {
                format!("Retrying now · {reason}")
            } else {
                format!("Retrying in {seconds}s · {reason}")
            };
            countdown.as_str()
        } else if self.log.running().is_some() {
            "Running"
        } else {
            label
        };
        let mut line = Row::from(" ● ".fg(p.accent));
        let clock = format!("  {}", duration(elapsed.as_secs()));
        let room = w.saturating_sub(line.width() + clock.width());
        let label = fit(&format!("{}…", phase.trim_end_matches('…')), room);
        line.push_span(label.fg(p.text));
        line.push_span(clock.fg(p.dim));
        let tokens = self.streamed.saturating_add(2) / 4;
        if tokens > 0 {
            let count = match tokens {
                0..1000 => tokens.to_string(),
                1000..1_000_000 => format!("{:.1}k", tokens as f64 / 1000.),
                _ => format!("{:.1}m", tokens as f64 / 1_000_000.),
            };
            let detail = format!(" · ↓ {count} tokens");
            if line.width() + detail.width() <= w {
                line.push_span(detail.fg(p.dim));
            }
        }
        let stop = " · esc to interrupt";
        if line.width() + stop.width() <= w {
            line.push_span(stop.fg(p.dim));
        }
        // Keep the status next to the composer. A short command replaces
        // the connector above it rather than moving the transcript.
        if let Some(step) = self.log.running() {
            let clock = duration(now.duration_since(step.started.unwrap_or(start)).as_secs());
            let label = if step.description.is_empty() {
                step.command.trim().lines().next().unwrap_or_default()
            } else {
                &step.description
            };
            rows.push(Row::from(vec![
                " │  ".fg(p.rule),
                "$ ".fg(p.shell),
                fit(label, w.saturating_sub(11 + clock.len())).fg(p.text),
                format!(" · {clock}").fg(p.dim),
            ]));
            if !self.expanded {
                for line in step
                    .output
                    .lines()
                    .rev()
                    .take(PREVIEW_LINES)
                    .collect::<Vec<_>>()
                    .into_iter()
                    .rev()
                {
                    rows.push(
                        Row::from(format!(" │    {}", fit(line, w.saturating_sub(6)))).fg(p.dim),
                    );
                }
            }
        } else {
            rows.push(Row::from(" ┆".fg(p.rule)));
        }
        // Use otherwise empty preview space for queued drafts on short screens.
        let details = rows.len();
        let lines = self.queued.lines();
        let mut drafts = lines.iter().filter(|line| line.withdrawable()).peekable();
        while let Some(text) = drafts.next() {
            rows.push(Row::from(vec![
                " │  ↳ ".fg(p.accent),
                fit(
                    text.text.lines().next().unwrap_or_default(),
                    w.saturating_sub(26),
                )
                .fg(p.dim),
                if drafts.peek().is_none() {
                    " · ↑ take back"
                } else {
                    " · at the next step"
                }
                .fg(p.dim),
            ]));
        }
        if self.activity.reserves_preview() {
            let padding = (1 + PREVIEW_LINES - details).min(limit.saturating_sub(1 + rows.len()));
            rows.splice(
                details..details,
                std::iter::repeat_with(Row::default).take(padding),
            );
        }
        rows.truncate(limit.saturating_sub(1));
        rows.push(line);
        rows
    }

    fn conversation(&mut self, f: &mut Frame<'_>, area: Rect) -> usize {
        let p = self.theme;
        let w = usize::from(area.width);
        let h = usize::from(area.height);
        self.height = h;
        let finding = self.prompt() == Some(super::Prompt::Find);
        let s = &self.status;
        let banner = p.banner(w, &s.model, &s.provider, &s.auth, &s.cwd);
        // Accumulate streamed text during the edit animation. A completed
        // response is immediately visible, even on a very fast connection.
        self.log
            .layout(w, usize::from(f.area().height), self.expanded, p);
        let empty = transcript::Rows::default();
        let partial = if self.edit.is_none() && !self.log.partial.is_empty() {
            self.log.partial.layout(w, p);
            self.log.partial.rows()
        } else {
            &empty
        };
        let cached = &self.log.rows.lines;
        let total = banner.len() + cached.len() + partial.lines.len();
        if self.scroll > 0
            && let Some(anchor) = self.scroll_anchor
        {
            let top = anchor.top(self.scroll, banner.len(), &self.log);
            self.scroll = total.saturating_sub(top + h);
        }
        if let Some(forward) = self.jump.take() {
            let top = total.saturating_sub(self.scroll + h);
            let mut marks = self.log.marks.iter().map(|at| at + banner.len());
            if forward {
                self.scroll = marks
                    .find(|at| *at > top)
                    .map_or(0, |at| total.saturating_sub(at + h));
            } else if let Some(at) = marks.rev().find(|at| *at < top) {
                self.scroll = total.saturating_sub(at + h);
            }
        }
        let row = |i: usize| {
            if i < banner.len() {
                &banner[i]
            } else if i < banner.len() + cached.len() {
                &cached[i - banner.len()]
            } else {
                &partial.lines[i - banner.len() - cached.len()]
            }
        };
        let mut hits = vec![];
        let mut count = 0;
        let mut current = 0;
        let needle = if finding {
            self.input.to_lowercase()
        } else {
            String::new()
        };
        if !needle.is_empty() {
            // Keep a range of occurrence numbers per row. A single line can
            // have several matches, each reachable with Enter or n/N.
            for i in 0..total {
                let n = row(i).to_string().to_lowercase().matches(&needle).count();
                if n > 0 {
                    hits.push((i, count..count + n));
                    count += n;
                }
            }
            if count > 0 {
                current = count - 1 - self.match_at % count;
                let (i, _) = &hits[hits.partition_point(|(_, range)| range.end <= current)];
                self.scroll = total.saturating_sub(i + h.div_ceil(2));
            }
        }
        self.scroll = self.scroll.min(total.saturating_sub(h));
        let end = total - self.scroll;
        let top = end.saturating_sub(h);
        self.scroll_anchor =
            (total > h).then(|| ScrollAnchor::capture(top, self.scroll, banner.len(), &self.log));
        self.matches = count;
        let visible: Vec<_> = (top..end)
            .map(|i| {
                let info = if i < banner.len() {
                    transcript::CopyText::default()
                } else if i < banner.len() + cached.len() {
                    self.log.rows.copy[i - banner.len()].clone()
                } else {
                    partial.copy[i - banner.len() - cached.len()].clone()
                };
                self.copy_rows.push(info);
                row(i).clone()
            })
            .collect();
        f.render_widget(Paragraph::new(visible), area);
        for (i, range) in hits {
            if (top..end).contains(&i) {
                super::selection::highlight_matches(
                    f,
                    area.y + (i - top) as u16,
                    &row(i).to_string(),
                    &needle,
                    range.contains(&current).then(|| current - range.start),
                    p,
                );
            }
        }
        count
    }

    pub(super) fn render(&mut self, f: &mut Frame<'_>, now: Instant) {
        self.composer_visible = false;
        self.painted_complete = None;
        self.painted_run = None;
        self.layout_frame(f, now, true);
    }

    pub(super) fn layout_frame(&mut self, f: &mut Frame<'_>, now: Instant, paint: bool) {
        self.copy_rows.clear();
        let area = f.area();
        let (w, h) = (area.width as usize, area.height as usize);
        if w < 12 || h < 6 {
            f.render_widget(Paragraph::new("Coder"), area);
            return;
        }
        if self.models.waiting.is_some() && !self.models.loading_hidden(now) {
            f.render_widget(Paragraph::new("  Listing models…  Esc to cancel"), area);
            return;
        }
        if let Some(dialog) = &self.dialog {
            dialog.render(f, self.theme);
            return;
        }
        let menu_height = h.saturating_sub(if self.help { 5 } else { 6 });
        let mut menu = self.menu(w, menu_height, now);
        menu.truncate(menu_height);
        let caret = self.voice.cursor(now);
        let (draft, cx, cy) = self.composer(
            w,
            match caret {
                Cursor::Glyph(glyph) => Some(glyph),
                Cursor::Native | Cursor::Hidden => None,
            },
        );
        // Keep the draft and activity visible on short terminals.
        let ruler = if menu.is_empty() && h >= 12 && draft.len().min(12) + 10 <= h {
            self.status
                .budget
                .map(|b| self.ruler(w, b))
                .unwrap_or_default()
        } else {
            vec![]
        };
        let panel_height = menu.len().max(1 + ruler.len());
        let size = draft.len().min((h - menu.len() - 4).clamp(1, 12));
        let offset = (cy + 1).saturating_sub(size);
        let gap = usize::from(self.activity.label.is_none() || self.edit_bar(now, w).is_some());
        // Leave room for both input rules and at least one history row.
        let limit = h.saturating_sub(panel_height + size + 3 + gap);
        let activity = self.activity(w, limit, now);
        let [history, working, _, top, input, bottom, panel] = Layout::vertical([
            Constraint::Min(0),
            Constraint::Length(activity.len() as u16),
            Constraint::Length(gap as u16),
            Constraint::Length(1),
            Constraint::Length(size as u16),
            Constraint::Length(1),
            Constraint::Length(panel_height as u16),
        ])
        .areas(area);
        let found = self.conversation(f, history);
        f.render_widget(Paragraph::new(activity), working);
        let rule = Line::from("─".repeat(w)).fg(if self.shell_mode() {
            self.theme.shell
        } else {
            self.theme.rule
        });
        let (title, complete) = self.input_rule(w);
        f.render_widget(title, top);
        f.render_widget(rule, bottom);
        f.render_widget(
            Paragraph::new(
                draft
                    .into_iter()
                    .skip(offset)
                    .take(size)
                    .collect::<Vec<_>>(),
            ),
            input,
        );
        if menu.is_empty() {
            let footer = self.footer(w, found, ruler.is_empty());
            let mut rows = ruler;
            rows.push(footer);
            f.render_widget(Paragraph::new(rows), panel);
        } else {
            f.render_widget(Paragraph::new(menu), panel);
        }
        if self.drag.is_some() {
            self.highlight_selection(f);
        }
        if self.voice.setup_open() {
            self.voice.render_setup(f, self.theme, now);
            return;
        }
        // A mouse hit-test rebuilds layout off-screen. Only a composer
        // frame submitted to the terminal can change the displayed run.
        if paint && top.height != 0 && input.height != 0 {
            self.composer_visible = true;
            let goal = self.status.live.as_ref().and_then(|s| s.goal.as_ref());
            self.painted_run = goal.and_then(crate::goal::Goal::active_run).cloned();
            self.painted_complete = goal
                .filter(|_| complete)
                .and_then(crate::goal::Goal::completion)
                .cloned();
        }
        if caret == Cursor::Native {
            f.set_cursor_position(Position::new(
                input.x + cx as u16,
                input.y + (cy - offset) as u16,
            ));
        }
    }
}
