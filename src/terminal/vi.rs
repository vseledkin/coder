//! Apply Vim motions and operators to complete graphemes and folded attachments.

// Rust guideline compliant 2026-08-12

mod count;
mod motion;

use super::Screen;
use std::{collections::HashMap, mem, ops::Range};
use unicode_segmentation::UnicodeSegmentation;

#[derive(Default)]
pub(super) struct Vi {
    pub(super) pending: Pending,
    registers: HashMap<char, (String, bool)>,
    pub(super) linewise: bool,
}

#[derive(Default)]
pub(super) struct Pending {
    register: Option<char>,
    operator: Option<char>,
    count: usize,
    operator_count: usize,
    prefix: Option<char>,
}

impl Screen {
    pub(super) fn before(&self, at: usize) -> usize {
        self.edge(
            self.input[..at]
                .grapheme_indices(true)
                .next_back()
                .map_or(0, |(i, _)| i),
            false,
        )
    }

    pub(super) fn after(&self, at: usize) -> usize {
        self.edge(
            at + self.input[at..].graphemes(true).next().map_or(0, str::len),
            true,
        )
    }

    fn move_or_apply(&mut self, cmd: &Pending, to: usize) {
        if let Some(op) = cmd.operator {
            self.operate(
                op,
                cmd.register,
                self.cursor.min(to)..self.cursor.max(to),
                false,
            );
        } else {
            self.cursor = to;
        }
    }

    fn rows(&mut self, cmd: &Pending, at: usize) {
        let row = self.line_at(self.cursor);
        let target = self.line_at(at);
        if let Some(op) = cmd.operator {
            self.operate(
                op,
                cmd.register,
                row.start.min(target.start)..row.end.max(target.end),
                true,
            );
        } else {
            self.cursor = self.first_nonblank(target);
        }
    }

    fn relative_row(&self, at: usize, up: bool, count: usize) -> usize {
        let mut row = self.line_at(at);
        for _ in 0..count {
            if up && row.start > 0 {
                row = self.line_at(row.start - 1);
            } else if !up && row.end < self.input.len() {
                row = self.line_at(row.end + 1);
            } else {
                break;
            }
        }
        row.start
    }

    fn operate(
        &mut self,
        action: char,
        register: Option<char>,
        range: Range<usize>,
        linewise: bool,
    ) {
        if range.is_empty() && !linewise {
            return;
        }
        let text = self.input[range.clone()].to_string();
        if let Some(name) = register {
            self.vi.registers.insert(name, (text, linewise));
        } else {
            self.killed = text;
            self.labels.cut.clear();
            self.vi.linewise = linewise;
        }
        if action == 'y' {
            return;
        }
        self.checkpoint(false);
        let mut cut = range;
        if linewise && action == 'd' {
            if cut.end < self.input.len() {
                cut.end += 1;
            } else if cut.start > 0 {
                cut.start -= 1;
            }
        }
        self.cursor = cut.start;
        self.replace_text(cut, "");
        if action == 'c' {
            self.normal = false;
            self.edits.typing = true;
        }
    }

    fn put(&mut self, register: Option<char>, below: bool, count: usize) {
        let (text, linewise) = if let Some(name) = register {
            let Some(data) = self.vi.registers.get(&name) else {
                return;
            };
            data.clone()
        } else {
            (self.killed.clone(), self.vi.linewise)
        };
        if text.is_empty() && !linewise {
            return;
        }
        // A count on a large folded register must not amplify one paste
        // beyond the four MiB draft history budget.
        if count > 1 && text.len().saturating_add(1).saturating_mul(count) > 4 * 1024 * 1024 {
            self.log.push(super::Entry::Note(
                "Repeated paste exceeds 4 MiB".into(),
                true,
            ));
            return;
        }
        let text = if count == 1 {
            text
        } else if linewise {
            std::iter::repeat_n(text.as_str(), count)
                .collect::<Vec<_>>()
                .join("\n")
        } else {
            text.repeat(count)
        };
        self.checkpoint(false);
        let row = self.line_at(self.cursor);
        if linewise {
            self.cursor = if below { row.end } else { row.start };
            if below {
                self.insert("\n");
            }
            let start = self.cursor;
            self.insert(&text);
            if !below {
                self.insert("\n");
            }
            self.cursor = start;
        } else {
            if below {
                self.cursor = self.after(self.cursor).min(row.end);
            }
            self.insert(&text);
            self.cursor = self.before(self.cursor);
        }
    }

    pub(super) fn vi_key(&mut self, key: char) {
        let mut cmd = mem::take(&mut self.vi.pending);
        if cmd.register == Some('"') {
            if key.is_ascii_alphanumeric() {
                cmd.register = Some(key);
                self.vi.pending = cmd;
            }
            return;
        }
        let count = count::combine(cmd.operator_count, cmd.count);
        let row = self.line_at(self.cursor);
        if let Some(prefix) = cmd.prefix {
            match prefix {
                'i' | 'a' if matches!(key, 'w' | 'W') => {
                    if let Some(op) = cmd.operator
                        && let Some(span) = self.word_object(prefix == 'a', key == 'W', count)
                    {
                        self.operate(op, cmd.register, span, false);
                    }
                }
                'f' | 'F' | 't' | 'T' => {
                    if let Some(to) = self.find_char(prefix, key, count, cmd.operator.is_some()) {
                        self.move_or_apply(&cmd, to);
                    }
                }
                'g' if key == 'g' => self.goto(&cmd, count),
                'r' if self.cursor < row.end => {
                    let mut end = self.cursor;
                    for _ in 0..count {
                        if end >= row.end {
                            return;
                        }
                        end = self.after(end);
                    }
                    self.checkpoint(false);
                    self.replace_text(self.cursor..end, &key.to_string().repeat(count));
                    self.cursor += (count - 1) * key.len_utf8();
                }
                _ => {}
            }
        } else if key == '"' && cmd.operator.is_none() {
            cmd.register = Some('"');
            self.vi.pending = cmd;
            return;
        } else if key.is_ascii_digit() && (key != '0' || cmd.count != 0) {
            cmd.count = count::digit(cmd.count, key as usize - '0' as usize);
            self.vi.pending = cmd;
            return;
        } else if matches!(key, 'f' | 'F' | 't' | 'T' | 'g')
            || cmd.operator.is_some() && matches!(key, 'a' | 'i')
            || cmd.operator.is_none() && key == 'r'
        {
            cmd.prefix = Some(key);
            self.vi.pending = cmd;
            return;
        } else if cmd.operator == Some(key) {
            self.rows(&cmd, self.relative_row(self.cursor, false, count - 1));
        } else if matches!(key, 'j' | 'k') && cmd.operator.is_some() {
            self.rows(&cmd, self.relative_row(self.cursor, key == 'k', count));
        } else if key == 'G' {
            if cmd.count == 0 && cmd.operator_count == 0 {
                self.rows(&cmd, self.input.len());
            } else {
                self.goto(&cmd, count);
            }
        } else if matches!(
            key,
            '0' | '$' | '^' | 'h' | 'l' | 'b' | 'w' | 'e' | 'B' | 'W' | 'E'
        ) {
            let to = match key {
                '0' => row.start,
                '$' => row.end,
                '^' => self.first_nonblank(row),
                'h' | 'l' => self.horizontal(key == 'h', count),
                _ => self.word_motion(key, cmd.operator, count),
            };
            self.move_or_apply(&cmd, to);
        } else if cmd.operator.is_none() {
            match key {
                'd' | 'y' | 'c' => {
                    cmd.operator = Some(key);
                    cmd.operator_count = mem::take(&mut cmd.count);
                    self.vi.pending = cmd;
                    return;
                }
                'D' | 'C' => self.operate(
                    key.to_ascii_lowercase(),
                    cmd.register,
                    self.cursor..row.end,
                    false,
                ),
                'Y' | 'S' => {
                    self.operate(if key == 'S' { 'c' } else { 'y' }, cmd.register, row, true)
                }
                'x' | 'X' | 's' => {
                    let to = self.horizontal(key == 'X', count);
                    self.operate(
                        if key == 's' { 'c' } else { 'd' },
                        cmd.register,
                        self.cursor.min(to)..self.cursor.max(to),
                        false,
                    );
                }
                '~' => self.toggle_case(count),
                'J' => self.join_rows(count),
                'i' | 'a' | 'I' | 'A' => {
                    self.normal = false;
                    self.cursor = match key {
                        'I' => self.first_nonblank(row),
                        'A' => row.end,
                        'a' => self.after(self.cursor).min(row.end),
                        _ => self.cursor,
                    };
                }
                'o' | 'O' => {
                    self.checkpoint(false);
                    self.cursor = if key == 'o' { row.end } else { row.start };
                    self.insert("\n");
                    if key == 'O' {
                        self.cursor -= 1;
                    }
                    self.normal = false;
                    self.edits.typing = true;
                }
                'p' | 'P' => self.put(cmd.register, key == 'p', count),
                'u' => {
                    for _ in 0..count {
                        self.undo(false);
                    }
                }
                'j' | 'k' => {
                    let up = key == 'k';
                    for _ in 0..count {
                        let row = self.line_at(self.cursor);
                        // Arrow keys may enter history. Vim motions stay in this draft.
                        if up && row.start == 0 || !up && row.end == self.input.len() {
                            break;
                        }
                        self.vertical(up);
                    }
                }
                _ => {}
            }
        }
        if self.normal {
            self.cursor = self.edge(self.cursor, false);
            let row = self.line_at(self.cursor);
            if self.cursor == row.end && !row.is_empty() {
                self.cursor = self.before(row.end);
            }
        }
    }

    fn horizontal(&self, back: bool, count: usize) -> usize {
        let row = self.line_at(self.cursor);
        let mut at = self.cursor;
        for _ in 0..count {
            if back && at > row.start {
                at = self.before(at);
            } else if !back && at < row.end {
                at = self.after(at);
            } else {
                break;
            }
        }
        at
    }

    fn goto(&mut self, cmd: &Pending, count: usize) {
        let at = self.relative_row(0, false, count - 1);
        self.rows(cmd, at);
    }

    fn toggle_case(&mut self, count: usize) {
        let end = self.horizontal(false, count);
        if end == self.cursor {
            return;
        }
        self.checkpoint(false);
        let spans = self.folds();
        let mut text = String::new();
        for (i, ch) in self.input[self.cursor..end].char_indices() {
            if spans.iter().any(|(r, _)| r.contains(&(self.cursor + i))) {
                text.push(ch);
            } else if ch.is_uppercase() {
                text.extend(ch.to_lowercase());
            } else {
                text.extend(ch.to_uppercase());
            }
        }
        self.replace_text(self.cursor..end, &text);
        self.cursor += text.len();
    }

    fn join_rows(&mut self, count: usize) {
        for n in 0..count.max(2) - 1 {
            let end = self.line_at(self.cursor).end;
            if end == self.input.len() {
                break;
            }
            if n == 0 {
                self.checkpoint(false);
            }
            let next = self.first_nonblank(self.line_at(end + 1));
            self.replace_text(end..next, " ");
            self.cursor = end;
        }
    }
}
