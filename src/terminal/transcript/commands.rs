//! Keep shell steps together and render their summaries or full output.

// Rust guideline compliant 2026-08-12

use super::{Entry, Log, Row, Rows, Theme, duration, wrap};
use crate::terminal::{ACTIVITY_DELAY, PREVIEW_LINES, theme::fit};
use ratatui::style::{Color, Stylize};
use std::{sync::LazyLock, time::Instant};
use unicode_width::UnicodeWidthStr;

pub(in crate::terminal) struct Step {
    pub command: String,
    pub description: String,
    pub output: String,
    pub started: Option<Instant>,
    revealed: bool,
    manual: bool,
    timeout: Option<u64>,
}

impl Step {
    pub fn new(command: String, description: String, manual: bool) -> Self {
        Self {
            command,
            description,
            revealed: false,
            manual,
            timeout: None,
            started: Some(Instant::now()),
            output: String::new(),
        }
    }

    pub fn with_timeout(mut self, timeout: Option<u64>) -> Self {
        self.timeout = timeout;
        self
    }

    pub fn recorded(command: String) -> Self {
        Self {
            started: None,
            output: "[stopped]".into(),
            ..Self::new(command, String::new(), false)
        }
    }

    fn parts(&self) -> (&str, &str) {
        if self.started.is_some() {
            return (&self.output, "running");
        }
        let (body, tail) = self.output.rsplit_once('\n').unwrap_or(("", &self.output));
        if (tail.starts_with("[exit ") || tail.starts_with("[killed ") || tail == "[stopped]")
            && let Some(label) = tail.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
        {
            return (body, label);
        }
        (&self.output, "not run")
    }

    fn failed(&self) -> bool {
        let (_, status) = self.parts();
        !matches!(status, "running" | "stopped" | "exit 0")
            && !status.starts_with("exit 0,")
            && !status.starts_with("exit 0 ·")
    }
}

impl Log {
    // A live group can be followed by unrelated notices. Invalidate from that
    // group onward, leaving all earlier Markdown and command output cached.
    fn changed(&mut self, index: usize) {
        if let Some(&row) = self.starts.get(index) {
            self.rows.lines.truncate(row);
            self.rows.copy.truncate(row);
            self.starts.truncate(index);
            self.marks
                .truncate(self.marks.partition_point(|&m| m <= row));
            self.rendered = index;
        }
    }

    pub fn add_step(&mut self, step: Step) {
        let running = step.started.is_some();
        if !step.manual
            && let Some((_, Entry::Commands(group))) = self.entries.back_mut()
            && !group[0].manual
        {
            group.push(step);
            self.changed(self.entries.len() - 1);
        } else {
            self.push(Entry::Commands(vec![step]));
        }
        if running {
            self.active_step = Some(self.entries.len() - 1);
        }
    }

    pub fn foreground(&mut self, step: Step) {
        self.push(Entry::Commands(vec![step]));
        self.foreground_step = Some(self.entries.len() - 1);
    }

    // Keep the real step in place from the start so completion, retry and
    // interleaved notices cannot reorder it. Only its presentation waits.
    pub fn reveal_steps(&mut self, now: Instant) -> bool {
        let mut changed = false;
        for index in [self.active_step, self.foreground_step]
            .into_iter()
            .flatten()
        {
            if let Some((_, Entry::Commands(group))) = self.entries.get_mut(index)
                && let Some(step) = group.last_mut()
                && !step.revealed
                && step
                    .started
                    .is_some_and(|start| now.duration_since(start) >= ACTIVITY_DELAY)
            {
                step.revealed = true;
                self.changed(index);
                changed = true;
            }
        }
        changed
    }

    pub fn command_pending(&self) -> bool {
        self.active_step.is_some() || self.foreground_step.is_some()
    }

    pub fn running(&self) -> Option<&Step> {
        [self.foreground_step, self.active_step]
            .into_iter()
            .flatten()
            .find_map(|index| {
                let (_, Entry::Commands(group)) = self.entries.get(index)? else {
                    return None;
                };
                group.last().filter(|step| step.revealed)
            })
    }

    pub fn progress_changes(&self, next: &str) -> bool {
        let Some((_, Entry::Commands(steps))) = self.active_step.and_then(|i| self.entries.get(i))
        else {
            return false;
        };
        steps.last().is_some_and(|step| {
            step.revealed
                && (step.manual
                    || self.expanded
                    || step
                        .output
                        .lines()
                        .rev()
                        .take(PREVIEW_LINES)
                        .ne(next.lines().rev().take(PREVIEW_LINES)))
        })
    }

    pub fn update_step(&mut self, output: String, finished: bool) {
        self.update_command(output, finished, false);
    }

    pub fn update_foreground(&mut self, output: String, finished: bool) {
        self.update_command(output, finished, true);
    }

    fn update_command(&mut self, output: String, finished: bool, foreground: bool) {
        let slot = if foreground {
            &mut self.foreground_step
        } else {
            &mut self.active_step
        };
        let Some(index) = *slot else {
            return;
        };
        if let Some((_, Entry::Commands(group))) = self.entries.get_mut(index)
            && let Some(step) = group.last_mut()
        {
            if finished {
                step.started = None;
                *slot = None;
            }
            if output == "[stopped]" && !step.output.is_empty() {
                if !step.output.ends_with('\n') {
                    step.output.push('\n');
                }
                step.output.push_str(&output);
            } else {
                step.output = output;
            }
            if finished || step.revealed && (self.expanded || step.manual) {
                self.changed(index);
            }
        }
    }
}

const LABELS: [(&str, &str, &str, &str); 4] = [
    ("Searching for", "Searched for", "pattern", "patterns"),
    ("Reading", "Read", "file", "files"),
    ("Listing", "Listed", "directory", "directories"),
    ("Running", "Ran", "shell command", "shell commands"),
];

fn kind(command: &str) -> usize {
    // Only a display heuristic. Quoted arguments and escaped punctuation
    // must not look like operators, or a search for 'a>b' looks like a write.
    static QUOTED: LazyLock<regex::Regex> = LazyLock::new(|| {
        regex::Regex::new(r#"(?s)'[^']*'|"(?:[^"\\]|\\.)*"|\\."#)
            .expect("valid shell argument pattern")
    });
    static MODIFIES: LazyLock<regex::Regex> = LazyLock::new(|| {
        regex::Regex::new(r"(?:^|[;&|\n])\s*(?:sudo\s+)?(?:\S*/)?tee\b|\bsed\s+(?:-\w+\s+)*-i|\s-(?:delete|exec)\b")
            .expect("valid shell write pattern")
    });
    let command = QUOTED.replace_all(command, "_");
    if MODIFIES.is_match(&command)
        || command.split('>').skip(1).any(|rest| {
            // 1>out and &>out write files. 2>&1 only duplicates a descriptor.
            let target = rest
                .trim_start()
                .split([' ', '\t', '\n', '|', ';'])
                .next()
                .unwrap_or_default();
            !matches!(target, "" | "/dev/null" | "&-")
                && !target
                    .strip_prefix('&')
                    .is_some_and(|n| n.bytes().all(|c| c.is_ascii_digit()))
        })
    {
        return 3;
    }
    for part in command.split(['&', '|', ';', '\n']) {
        let mut words = part.split_whitespace();
        match words.next() {
            None | Some("cd" | "export" | "set" | "source" | "." | "pushd" | "popd") => continue,
            Some("grep" | "rg" | "ag" | "ack" | "find" | "fd") => return 0,
            Some("git") if words.next() == Some("grep") => return 0,
            Some("cat" | "head" | "tail" | "less" | "more" | "nl" | "wc" | "bat") => return 1,
            Some("ls" | "tree" | "du" | "exa" | "eza") => return 2,
            _ => return 3,
        }
    }
    3
}

fn summary(steps: &[Step]) -> String {
    let active = steps.iter().any(|s| s.started.is_some());
    let mut counts = [0; 4];
    for step in steps {
        counts[kind(&step.command)] += 1;
    }
    let mut text = String::new();
    for (n, (doing, did, one, many)) in counts.into_iter().zip(LABELS) {
        if n == 0 {
            continue;
        }
        let verb = if active { doing } else { did };
        if text.is_empty() {
            text.push_str(verb);
        } else {
            text.push_str(", ");
            text.push_str(&verb.to_ascii_lowercase());
        }
        text.push_str(&format!(" {n} {}", if n == 1 { one } else { many }));
    }
    if active {
        text.push('…');
    }
    if steps.iter().any(|s| s.parts().1 == "stopped") {
        text.push_str(" · stopped");
    }
    text
}

fn body_line(line: &str, width: usize, color: Color, p: Theme, out: &mut Rows) {
    for (mut row, before) in wrap(
        Row::from(line.replace('\t', "    ").fg(color)),
        width.saturating_sub(6).max(1),
    ) {
        row.spans.insert(0, " │    ".fg(p.rule));
        out.part(row, 6, before);
    }
}

fn preview_line(line: &str, width: usize, p: Theme, out: &mut Rows) {
    let line = fit(&line.replace('\t', "    "), width.saturating_sub(6));
    out.part(
        Row::from(vec![" │    ".fg(p.rule), line.fg(p.dim)]),
        6,
        "\n",
    );
}

fn detail(step: &Step, width: usize, limit: usize, tail: bool, p: Theme, out: &mut Rows) {
    let (body, status) = step.parts();
    let color = if step.failed() {
        p.err
    } else if step.started.is_some() {
        p.accent
    } else {
        p.dim
    };
    let status = format!("  {}", status.replace(", ", " · "));
    let timeout = step
        .timeout
        .map(|s| format!(" · timeout {}", duration(s)))
        .unwrap_or_default();
    let prefix = if step.manual {
        " ! "
    } else if tail {
        " │    $ "
    } else {
        " ├─ $ "
    };
    let room = width.saturating_sub(prefix.width());
    if tail {
        // Keep the outcome on the same row as the command, even when the
        // first line is wide or the script contains a long heredoc.
        let mut lines = step.command.trim().lines();
        let first = lines.next().unwrap_or_default().replace('\t', "    ");
        let mut note = match lines.count() {
            0 => String::new(),
            1 => " +1 line".to_owned(),
            n => format!(" +{n} lines"),
        };
        let available = room.saturating_sub(status.width());
        if note.width() >= available {
            note.clear();
        }
        // Preserve enough of the command to identify it before adding a timeout.
        const MIN_COMMAND_CELLS: usize = 8;
        if note.width() + timeout.width() + MIN_COMMAND_CELLS <= available {
            note.push_str(&timeout);
        }
        out.part(
            Row::from(vec![
                prefix.fg(p.shell),
                fit(&first, available.saturating_sub(note.width())).fg(p.text),
                note.fg(p.dim),
                fit(&status, room).fg(color),
            ]),
            prefix.width() as u16,
            "\n",
        );
    } else {
        let mut lines = step.command.lines();
        let first = lines.next().unwrap_or_default().replace('\t', "    ");
        let row = Row::from(vec![first.fg(p.text), timeout.fg(p.dim), status.fg(color)]);
        for (j, (mut row, before)) in wrap(row, room.max(1)).into_iter().enumerate() {
            let lead = if j == 0 {
                prefix
            } else if step.manual {
                "   "
            } else {
                " │    "
            };
            row.spans.insert(0, lead.fg(p.shell));
            out.part(row, lead.width() as u16, before);
        }
        for line in lines {
            body_line(line, width, p.text, p, out);
        }
    }
    let body = body.trim_end_matches('\n');
    if body.is_empty() {
        if step.started.is_none() && !tail {
            body_line("(no output)", width, p.dim, p, out);
        }
        return;
    }
    if limit == usize::MAX {
        for line in body.lines() {
            body_line(line, width, p.dim, p, out);
        }
        return;
    }
    // A failed tool needs its diagnostic tail. A manual command keeps both
    // ends so its first rows and final result are visible without expanding.
    let lines = body.lines().count();
    let mut body = body.lines();
    if lines > limit {
        let head = if tail { 0 } else { limit / 2 };
        for line in body.by_ref().take(head) {
            preview_line(line, width, p, out);
        }
        let omitted = lines - limit + 1;
        let label = if tail { "earlier lines" } else { "lines" };
        preview_line(&format!("… +{omitted} {label} · ctrl+o"), width, p, out);
        body.nth(omitted - 1);
    }
    for line in body {
        preview_line(line, width, p, out);
    }
}

pub(super) fn render(
    steps: &[Step],
    width: usize,
    height: usize,
    expanded: bool,
    p: Theme,
    out: &mut Rows,
) {
    // Only the last command in a group can still be running.
    let steps = match steps.split_last() {
        Some((step, rest)) if step.started.is_some() && !step.revealed => rest,
        _ => steps,
    };
    if steps.is_empty() {
        return;
    }
    out.part(Row::from(" │".fg(p.rule)), 2, "\n");
    if expanded || steps[0].manual {
        for step in steps {
            let limit = if expanded {
                usize::MAX
            } else {
                height.saturating_sub(12).max(20)
            };
            detail(step, width, limit, false, p, out);
        }
        return;
    }
    let failed = steps.iter().filter(|s| s.failed());
    let count = failed.clone().count();
    let mut row = Row::from(summary(steps).fg(p.dim));
    if count > 0 {
        row.push_span(format!(" · {count} failed").fg(p.err));
    }
    for (i, (mut row, before)) in wrap(row, width.saturating_sub(4).max(1))
        .into_iter()
        .enumerate()
    {
        row.spans
            .insert(0, if i == 0 { " ├─ " } else { " │  " }.fg(p.rule));
        out.part(row, 4, before);
    }
    for step in failed.take(3) {
        detail(step, width, 8, true, p, out);
    }
    if count > 3 {
        body_line(
            &format!("… and {} more failed · ctrl+o for every command", count - 3),
            width,
            p.dim,
            p,
            out,
        );
    }
}
