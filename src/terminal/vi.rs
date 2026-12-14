//! Apply Vim motions and operators to complete graphemes and folded attachments.

// Rust guideline compliant 2026-08-12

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
}

impl Screen {
    fn before(&self, at: usize) -> usize {
        self.edge(
            self.input[..at]
                .grapheme_indices(true)
                .next_back()
                .map_or(0, |(i, _)| i),
            false,
        )
    }

    fn after(&self, at: usize) -> usize {
        self.edge(
            at + self.input[at..].graphemes(true).next().map_or(0, str::len),
            true,
        )
    }

    fn word_end(&self, start: usize, skip: bool) -> usize {
        let tail = &self.input[start..];
        let at = if skip {
            self.input.len() - tail.trim_start().len()
        } else {
            start
        };
        let limit = self.folds().into_iter().find(|(r, _)| r.start >= at);
        if let Some((r, _)) = &limit
            && r.start == at
        {
            return r.end;
        }
        let text = &self.input[at..limit.map_or(self.input.len(), |(r, _)| r.start)];
        let mut chars = text.grapheme_indices(true);
        let class = |g: &str| {
            (
                g.starts_with(char::is_whitespace),
                g.starts_with(char::is_alphanumeric) || g.starts_with('_'),
            )
        };
        let Some((_, first)) = chars.next() else {
            return at;
        };
        at + chars
            .find(|&(_, c)| class(c) != class(first))
            .map_or(text.len(), |(i, _)| i)
    }

    fn vi_motion(&self, at: usize, key: char, operator: Option<char>) -> Option<usize> {
        let line = self.line_at(at);
        Some(match key {
            '0' => line.start,
            '$' => line.end,
            'h' => self.before(at).max(line.start),
            'l' => self.after(at).min(line.end),
            'b' => {
                let head = self.input[..at].trim_end();
                self.edge(
                    head.split_word_bound_indices()
                        .next_back()
                        .map_or(0, |(i, _)| i),
                    false,
                )
            }
            'w' => {
                let end = self.word_end(at, false);
                if operator == Some('c')
                    || operator.is_some() && self.folds().iter().any(|(r, _)| r.start == at)
                {
                    end
                } else {
                    self.input.len() - self.input[end..].trim_start().len()
                }
            }
            'e' => {
                let end = self.word_end(at, true);
                if operator.is_some() {
                    end
                } else if end == self.after(at) && end < self.input.len() {
                    self.before(self.word_end(end, true))
                } else {
                    self.before(end)
                }
            }
            _ => return None,
        })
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
        self.input.replace_range(cut, "");
        if action == 'c' {
            self.normal = false;
            self.edits.typing = true;
        }
    }

    fn put(&mut self, register: Option<char>, below: bool) {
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
        if key == '"' && cmd.operator.is_none() {
            cmd.register = Some('"');
            self.vi.pending = cmd;
            return;
        }
        if key.is_ascii_digit() && (key != '0' || cmd.count != 0) {
            cmd.count = (cmd.count * 10 + (key as usize - '0' as usize)).min(999);
            self.vi.pending = cmd;
            return;
        }
        let row = self.line_at(self.cursor);
        let count = cmd.count.max(1);
        if let Some(op) = cmd.operator
            && key == op
        {
            let mut end = row.end;
            for _ in 1..count {
                if end == self.input.len() {
                    break;
                }
                end = self.line_at(end + 1).end;
            }
            self.operate(op, cmd.register, row.start..end, true);
        } else if let Some(mut to) = self.vi_motion(self.cursor, key, cmd.operator) {
            for _ in 1..count {
                let next = self.vi_motion(to, key, cmd.operator).unwrap_or(to);
                if next == to {
                    break;
                }
                to = next;
            }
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
        } else if cmd.operator.is_none() {
            match key {
                'd' | 'y' | 'c' => {
                    cmd.operator = Some(key);
                    self.vi.pending = cmd;
                    return;
                }
                'D' | 'C' => self.operate(
                    key.to_ascii_lowercase(),
                    cmd.register,
                    self.cursor..row.end,
                    false,
                ),
                'Y' => self.operate('y', cmd.register, row, true),
                'x' => {
                    let mut end = self.cursor;
                    for _ in 0..count {
                        if end == row.end {
                            break;
                        }
                        end = self.after(end).min(row.end);
                    }
                    self.operate('d', cmd.register, self.cursor..end, false);
                }
                'i' | 'a' | 'I' | 'A' => {
                    self.normal = false;
                    self.cursor = match key {
                        'I' => row.start,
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
                'p' | 'P' => self.put(cmd.register, key == 'p'),
                'u' => self.undo(false),
                'j' | 'k' => {
                    for _ in 0..count {
                        self.vertical(key == 'k');
                    }
                }
                _ => {}
            }
        }
        if self.normal {
            let row = self.line_at(self.cursor);
            if self.cursor == row.end && !row.is_empty() {
                self.cursor = self.before(row.end);
            }
        }
    }
}
