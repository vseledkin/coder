//! Keep shell steps together and render their summaries or full output.

// Rust guideline compliant 2026-08-12

use super::{Entry, Log, Row, Rows, Theme, wrap};
use ratatui::style::{Color, Stylize};
use std::time::Instant;

pub(in crate::terminal) struct Step {
    pub command: String,
    pub description: String,
    pub output: String,
    pub started: Option<Instant>,
    manual: bool,
}

impl Step {
    pub fn new(command: String, description: String, manual: bool) -> Self {
        Self {
            command,
            description,
            manual,
            started: Some(Instant::now()),
            output: String::new(),
        }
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
            && let Some(Entry::Commands(group)) = self.entries.back_mut()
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

    pub fn running(&self) -> Option<&Step> {
        let Entry::Commands(group) = self
            .entries
            .get(self.foreground_step.or(self.active_step)?)?
        else {
            return None;
        };
        group.last()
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
        if let Some(Entry::Commands(group)) = self.entries.get_mut(index)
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
            if self.expanded || finished || step.manual {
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
    // This classification is only for the conversation summary.
    static MODIFIES: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(r"\btee\b|\bsed\s+(?:-\w+\s+)*-i|\s-(?:delete|exec)\b").unwrap()
    });
    if MODIFIES.is_match(command)
        || command.match_indices('>').any(|(i, _)| {
            let rest = command[i + 1..].trim_start_matches('>').trim_start();
            !command[..i].ends_with(|c: char| c.is_ascii_digit() || matches!(c, '&' | '>'))
                && !rest.is_empty()
                && !rest.starts_with('&')
                && !rest.starts_with("/dev/null")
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

fn detail(step: &Step, width: usize, limit: usize, tail: bool, p: Theme, out: &mut Rows) {
    let (body, status) = step.parts();
    let color = if step.failed() {
        p.err
    } else if step.started.is_some() {
        p.accent
    } else {
        p.dim
    };
    let prefix = if step.manual { " ! " } else { " ├─ $ " };
    for (i, line) in step.command.lines().enumerate() {
        if i > 0 {
            body_line(line, width, p.text, p, out);
            continue;
        }
        let row = Row::from(vec![
            line.replace('\t', "    ").fg(p.text),
            format!("  {}", status.replace(", ", " · ")).fg(color),
        ]);
        for (j, (mut row, before)) in wrap(row, width.saturating_sub(prefix.chars().count()).max(1))
            .into_iter()
            .enumerate()
        {
            let lead = if j == 0 {
                prefix
            } else if step.manual {
                "   "
            } else {
                " │    "
            };
            row.spans.insert(0, lead.fg(p.shell));
            out.part(row, lead.chars().count() as u16, before);
        }
    }
    let body = body.trim_end_matches('\n');
    if body.is_empty() {
        if step.started.is_none() && !tail {
            body_line("(no output)", width, p.dim, p, out);
        }
        return;
    }
    let lines = body.lines().count();
    let omitted = if lines > limit { lines - limit + 1 } else { 0 };
    if tail && omitted > 0 {
        body_line(
            &format!("… +{omitted} earlier lines · ctrl+o"),
            width,
            p.dim,
            p,
            out,
        );
    }
    let start = if tail { omitted } else { 0 };
    for line in body.lines().skip(start).take(lines - omitted) {
        body_line(line, width, p.dim, p, out);
    }
    if !tail && omitted > 0 {
        body_line(
            &format!("… +{omitted} lines · ctrl+o"),
            width,
            p.dim,
            p,
            out,
        );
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
