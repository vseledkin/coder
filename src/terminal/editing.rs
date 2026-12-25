//! Keep draft edits separate from transient search and picker input.

// Rust guideline compliant 2026-08-12

use super::{Screen, paste_labels::Mark, voice::Speech};
use std::{collections::VecDeque, mem};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Prompt {
    Find,
    History,
    Model,
    Setting,
}

pub(super) struct Saved {
    kind: Prompt,
    text: String,
    cursor: usize,
    edits: Edits,
    normal: bool,
    scroll: usize,
    scroll_anchor: Option<super::view::ScrollAnchor>,
}

type Snapshot = (String, usize, Vec<Mark>, Option<Speech>);

#[derive(Default)]
pub(super) struct Edits {
    pub(super) speech: Option<Speech>,
    undo: VecDeque<Snapshot>,
    redo: Vec<Snapshot>,
    pub(super) marks: Vec<Mark>,
    pub(super) last_cut: Option<crossterm::event::KeyCode>,
    pub(super) typing: bool,
    pub(super) drop_path: Option<super::input::DropPath>,
}

impl Edits {
    pub(super) fn end_speech(&mut self, discard: bool) {
        // Never resurrect canceled speech through Undo or Redo.
        let finish = |snapshot: &mut Snapshot| snapshot.3.take().is_none() || !discard;
        self.undo.retain_mut(finish);
        self.redo.retain_mut(finish);
    }
}

impl Screen {
    // Ctrl-T moves the previous glyph past the cursor. At the end of a
    // line, swap the last pair. Treat every folded paste as one glyph.
    pub(super) fn transpose(&mut self, prev: usize, next: usize) {
        let line = self.line_at(self.cursor);
        let (mid, end) = if self.cursor == line.end {
            (prev, self.cursor)
        } else {
            (self.cursor, next)
        };
        if mid <= line.start {
            return;
        }
        self.checkpoint(false);
        let start = self.before(mid);
        let swapped = format!("{}{}", &self.input[mid..end], &self.input[start..mid]);
        if let Some(speech) = &mut self.edits.speech {
            speech.edit(start..end, swapped.len());
        }
        self.input.replace_range(start..end, &swapped);
        let boundary = start + (end - mid);
        for mark in &mut self.edits.marks {
            if mark.range == (start..mid) {
                mark.range = boundary..end;
            } else if mark.range == (mid..end) {
                mark.range = start..boundary;
            }
        }
        self.edits.marks.sort_by_key(|mark| mark.range.start);
        self.cursor = end;
        self.selected = 0;
    }

    pub(super) fn checkpoint(&mut self, typing: bool) {
        let edits = &mut self.edits;
        if !mem::replace(&mut edits.typing, typing) || !typing {
            edits.redo.clear();
            // Retain one large draft, but avoid multiplying it on every edit.
            let mut bytes = self.input.len();
            for (text, ..) in &edits.undo {
                bytes += text.len();
            }
            while edits.undo.len() >= 100 || bytes > 4 * 1024 * 1024 {
                let Some((old, ..)) = edits.undo.pop_front() else {
                    break;
                };
                bytes -= old.len();
            }
            edits.undo.push_back((
                self.input.clone(),
                self.cursor,
                edits.marks.clone(),
                edits.speech.clone(),
            ));
        }
    }

    pub(super) fn undo(&mut self, redo: bool) {
        let edits = &mut self.edits;
        let Some((text, cursor, marks, speech)) = (if redo {
            edits.redo.pop()
        } else {
            edits.undo.pop_back()
        }) else {
            return;
        };
        let undo_preview = edits.speech.is_some() && speech.is_none();
        let prior = (
            mem::replace(&mut self.input, text),
            mem::replace(&mut self.cursor, cursor),
            mem::replace(&mut edits.marks, marks),
            mem::replace(&mut edits.speech, speech),
        );
        if redo {
            edits.undo.push_back(prior);
        } else {
            edits.redo.push(prior);
        }
        edits.typing = false;
        if undo_preview {
            self.voice_detach();
        }
        self.cursor = self.edge(self.cursor, true);
        self.selected = 0;
    }

    pub(super) fn prompt(&self) -> Option<Prompt> {
        self.saved.as_ref().map(|saved| saved.kind)
    }

    pub(super) fn open_prompt(&mut self, kind: Prompt) {
        self.voice_detach();
        self.close_prompt();
        self.saved = Some(Saved {
            kind,
            text: mem::take(&mut self.input),
            cursor: self.cursor,
            edits: mem::take(&mut self.edits),
            normal: mem::take(&mut self.normal),
            scroll: self.scroll,
            scroll_anchor: self.scroll_anchor,
        });
        self.match_at = 0;
        self.moving = false;
        self.menu_closed = false;
        self.set_input(if kind == Prompt::Model {
            "/model ".into()
        } else {
            String::new()
        });
    }

    pub(super) fn close_prompt(&mut self) {
        if let Some(saved) = self.saved.take() {
            self.input = saved.text;
            self.cursor = saved.cursor;
            self.normal = saved.normal;
            self.edits = saved.edits;
            self.scroll = saved.scroll;
            self.scroll_anchor = saved.scroll_anchor;
            self.selected = 0;
            self.menu_closed = true;
        }
    }

    pub(super) fn clear_draft(&mut self) {
        self.draft = Default::default();
        if !self.input.is_empty() {
            self.cleared_drops = Some((self.history.len(), mem::take(&mut self.drops)));
            self.remember_marks();
            self.history.push(mem::take(&mut self.input));
        }
        self.set_input(String::new());
        self.index = None;
    }
}
