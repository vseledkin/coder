//! Vim motion ranges in UTF-8 byte coordinates, with folded attachments as single units.

// Rust guideline compliant 2026-08-12

use super::Screen;
use std::ops::Range;
use unicode_segmentation::UnicodeSegmentation;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Word,
    Symbol,
    Space,
    Fold,
}

struct Run {
    kind: Kind,
    span: Range<usize>,
}

impl Screen {
    fn word_runs(&self, row: Range<usize>, big: bool) -> Vec<Run> {
        let mut runs: Vec<Run> = Vec::new();
        let mut from = row.start;
        for (span, _) in self
            .folds()
            .into_iter()
            .filter(|(r, _)| row.contains(&r.start))
            .chain([(row.end..row.end, String::new())])
        {
            for (offset, g) in self.input[from..span.start].grapheme_indices(true) {
                let at = from + offset;
                let kind = if g.starts_with(char::is_whitespace) {
                    Kind::Space
                } else if big || g.starts_with(char::is_alphanumeric) || g.starts_with('_') {
                    Kind::Word
                } else {
                    Kind::Symbol
                };
                if let Some(run) = runs.last_mut().filter(|r| r.kind == kind) {
                    run.span.end = at + g.len();
                } else {
                    runs.push(Run {
                        kind,
                        span: at..at + g.len(),
                    });
                }
            }
            from = span.end;
            if !span.is_empty() {
                runs.push(Run {
                    kind: Kind::Fold,
                    span,
                });
            }
        }
        runs
    }

    pub(super) fn first_nonblank(&self, row: Range<usize>) -> usize {
        let end = self
            .folds()
            .into_iter()
            .find(|(span, _)| row.contains(&span.start))
            .map_or(row.end, |(span, _)| span.start);
        end - self.input[row.start..end].trim_start().len()
    }

    pub(super) fn word_object(
        &self,
        around: bool,
        big: bool,
        count: usize,
    ) -> Option<Range<usize>> {
        let runs = self.word_runs(self.line_at(self.cursor), big);
        let i = runs.iter().position(|r| r.span.contains(&self.cursor))?;
        let mut span = runs[i].span.clone();
        let mut rest = runs[i + 1..].iter().peekable();
        for _ in 1..count {
            let Some(next) = rest.find(|r| r.kind != Kind::Space) else {
                break;
            };
            span.end = next.span.end;
        }
        if around {
            if let Some(next) = rest.peek().filter(|r| r.kind == Kind::Space) {
                span.end = next.span.end;
            } else if i > 0 && runs[i - 1].kind == Kind::Space {
                span.start = runs[i - 1].span.start;
            }
        }
        Some(span)
    }

    // The regular editor stops after the word. Vim's e stops on its last glyph.
    pub(in crate::terminal) fn forward_word(&self) -> usize {
        self.word_runs(0..self.input.len(), false)
            .into_iter()
            .find(|run| run.kind != Kind::Space && run.span.end > self.cursor)
            .map_or(self.input.len(), |run| run.span.end)
    }

    pub(in crate::terminal) fn word_motion(
        &self,
        key: char,
        op: Option<char>,
        count: usize,
    ) -> usize {
        let row = self.line_at(self.cursor);
        let range = if op.is_none() {
            0..self.input.len()
        } else {
            row
        };
        let runs = self.word_runs(range.clone(), key.is_ascii_uppercase());
        let words = runs.iter().filter(|r| r.kind != Kind::Space);
        let at = self.cursor;
        match key.to_ascii_lowercase() {
            'b' => words
                .rev()
                .filter(|r| r.span.start < at)
                .nth(count - 1)
                .map_or(range.start, |r| r.span.start),
            'e' => {
                let after = if op.is_some() { at } else { self.after(at) };
                let end = words
                    .filter(|r| r.span.end > after)
                    .nth(count - 1)
                    .map_or(range.end, |r| r.span.end);
                if op.is_some() || end == range.start {
                    end
                } else {
                    self.before(end)
                }
            }
            _ => {
                if count == 1
                    && op.is_some()
                    && let Some(here) = runs.iter().find(|r| r.span.contains(&at))
                    && (here.kind == Kind::Fold || op == Some('c') && here.kind != Kind::Space)
                {
                    return here.span.end;
                }
                words
                    .filter(|r| r.span.start > at)
                    .nth(count - 1)
                    .map_or(range.end, |r| r.span.start)
            }
        }
    }

    pub(super) fn find_char(
        &self,
        motion: char,
        target: char,
        count: usize,
        editing: bool,
    ) -> Option<usize> {
        let row = self.line_at(self.cursor);
        let forward = motion.is_ascii_lowercase();
        let folds = self.folds();
        let hits = self.input[row.clone()]
            .grapheme_indices(true)
            .filter(|(_, g)| g.starts_with(target))
            .map(|(offset, _)| row.start + offset)
            .filter(|&at| {
                let idx = folds.partition_point(|(span, _)| span.end <= at);
                folds.get(idx).is_none_or(|(span, _)| !span.contains(&at))
            });
        let pos = if forward {
            hits.filter(|&at| at > self.cursor).nth(count - 1)?
        } else {
            hits.rev().filter(|&at| at < self.cursor).nth(count - 1)?
        };
        Some(match motion {
            'f' if editing => self.after(pos),
            't' if !editing => self.before(pos),
            'T' => self.after(pos),
            _ => pos,
        })
    }
}
