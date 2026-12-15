//! Collect single-use choices and masked credentials separately from the chat editor.

// Rust guideline compliant 2026-08-12

use super::{
    Update, clean, send,
    theme::{Theme, fit, suffix},
    transcript::wrap,
};
use crossterm::event::{Event, KeyCode as K, KeyEventKind, KeyModifiers as M};
use ratatui::{Frame, layout::Position, style::Stylize, text::Line, widgets::Paragraph};
use std::sync::mpsc;
use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

pub(crate) type Choice = (String, String);

enum Field {
    Pick(Vec<Choice>, bool),
    Text,
    Password,
}

pub(super) struct Dialog {
    title: String,
    hint: String,
    field: Field,
    value: String,
    selected: usize,
    reply: mpsc::Sender<Option<String>>,
}

fn ask(title: &str, hint: &str, field: Field, value: &str, selected: usize) -> Option<String> {
    let (reply, result) = mpsc::channel();
    send(Update::Dialog(Dialog {
        title: clean(title),
        hint: clean(hint),
        field,
        value: clean(value),
        selected,
        reply,
    }));
    result.recv().ok().flatten()
}

/// Keep typeahead inside a sequence of questions until the caller finishes.
pub(crate) struct Questions;
impl Drop for Questions {
    fn drop(&mut self) {
        send(Update::QuestionsDone);
    }
}

pub(crate) fn select(
    title: &str,
    hint: &str,
    choices: Vec<Choice>,
    filterable: bool,
) -> Option<String> {
    select_at(title, hint, choices, filterable, 0)
}

pub(crate) fn select_at(
    title: &str,
    hint: &str,
    choices: Vec<Choice>,
    filterable: bool,
    selected: usize,
) -> Option<String> {
    let selected = selected.min(choices.len().saturating_sub(1));
    ask(title, hint, Field::Pick(choices, filterable), "", selected)
}

pub(crate) fn text(title: &str, hint: &str, initial: &str) -> Option<String> {
    ask(title, hint, Field::Text, initial, 0)
}

pub(crate) fn password(title: &str) -> Option<String> {
    ask(
        title,
        "Type or paste the key. Coder saves it in your private auth.json.",
        Field::Password,
        "",
        0,
    )
}

/// Check a typed name against the same service list used for completions.
pub(crate) fn model(name: &str, current: &str) -> Option<String> {
    if name == current {
        return Some(name.to_owned());
    }
    let _questions = Questions;
    let (reply, result) = mpsc::channel();
    send(Update::ModelNames(reply));
    let known = result.recv().ok()??;
    if known.is_empty() || known.iter().any(|item| item == name) {
        return Some(name.to_owned());
    }
    let mut near = known
        .into_iter()
        .filter(|item| item.len() <= 256 && name.len() <= 256)
        .map(|item| (strsim::normalized_levenshtein(&item, name), item))
        .filter(|(score, _)| *score >= 0.4)
        .collect::<Vec<_>>();
    near.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut choices = near
        .into_iter()
        .take(3)
        .map(|(_, item)| (item.clone(), item))
        .collect::<Vec<_>>();
    choices.push((name.into(), format!("Use {name} anyway")));
    choices.push((String::new(), format!("Keep {current}")));
    select(
        &format!("{name} is not a model this service lists"),
        "Choose a model or press Esc to keep the current one.",
        choices,
        false,
    )
    .filter(|id| !id.is_empty())
}

impl Dialog {
    pub(super) fn local_picker(
        title: &str,
        hint: &str,
        choices: Vec<Choice>,
    ) -> (Self, mpsc::Receiver<Option<String>>) {
        let (reply, choice) = mpsc::channel();
        (
            Self {
                title: title.into(),
                hint: hint.into(),
                field: Field::Pick(choices, false),
                value: String::new(),
                selected: 0,
                reply,
            },
            choice,
        )
    }
    fn matches(&self) -> Vec<&Choice> {
        let Field::Pick(choices, _) = &self.field else {
            return vec![];
        };
        let q = self.value.trim().to_lowercase();
        choices
            .iter()
            .filter(|(id, label)| {
                label.to_lowercase().contains(&q) || id.to_lowercase().starts_with(&q)
            })
            .collect()
    }

    // Return true when this dialog is finished. Never hand an event to the composer.
    pub(super) fn event(&mut self, event: Event) -> bool {
        let editable = !matches!(self.field, Field::Pick(_, false));
        match event {
            Event::Paste(text) if editable => {
                self.value
                    .extend(text.trim().chars().filter(|c| !c.is_control()));
                self.selected = 0;
            }
            Event::Key(k) if k.kind != KeyEventKind::Release => {
                let ctrl = k.modifiers.contains(M::CONTROL);
                match k.code {
                    K::Esc => return self.finish(None),
                    K::Char('c' | 'd') if ctrl => return self.finish(None),
                    K::Enter => {
                        if matches!(self.field, Field::Pick(..)) {
                            if let Some((key, _)) = self.matches().get(self.selected) {
                                return self.finish(Some(key.clone()));
                            }
                        } else {
                            let value = self.value.trim();
                            return self.finish((!value.is_empty()).then(|| value.to_owned()));
                        }
                    }
                    K::Char('n') if ctrl => {
                        self.selected =
                            (self.selected + 1).min(self.matches().len().saturating_sub(1))
                    }
                    K::Char('p') if ctrl => self.selected = self.selected.saturating_sub(1),
                    K::Down | K::Tab => {
                        self.selected =
                            (self.selected + 1).min(self.matches().len().saturating_sub(1))
                    }
                    K::Up | K::BackTab => self.selected = self.selected.saturating_sub(1),
                    K::Char('u') if ctrl => {
                        self.value.clear();
                        self.selected = 0;
                    }
                    K::Backspace if editable => {
                        if let Some((i, _)) = self.value.grapheme_indices(true).next_back() {
                            self.value.truncate(i);
                        }
                        self.selected = 0;
                    }
                    K::Char(c)
                        if editable
                            && !ctrl
                            && !c.is_control()
                            && !k.modifiers.contains(M::ALT) =>
                    {
                        self.value.push(c);
                        self.selected = 0;
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        false
    }

    fn finish(&self, value: Option<String>) -> bool {
        let _ = self.reply.send(value);
        true
    }

    pub(super) fn render(&self, frame: &mut Frame<'_>, theme: Theme) {
        let area = frame.area();
        let width = usize::from(area.width).saturating_sub(4);
        let height = usize::from(area.height);
        let mut rows = vec![
            Line::from(format!("  {}", fit(&self.title, width)))
                .fg(theme.accent)
                .bold(),
        ];
        let editable = !matches!(self.field, Field::Pick(_, false));
        let hint_limit = height.saturating_sub(5 + usize::from(editable)).min(5);
        rows.extend(
            self.hint
                .lines()
                .flat_map(|s| wrap(Line::from(s.to_owned()), width))
                .take(hint_limit)
                .map(|(s, _)| Line::from(format!("  {s}")).fg(theme.dim)),
        );
        rows.push(Line::default());
        if editable {
            let field = if matches!(self.field, Field::Password) {
                "•".repeat(self.value.graphemes(true).take(width).count())
            } else {
                suffix(&self.value, width).to_owned()
            };
            frame.set_cursor_position(Position::new((3 + field.width()) as u16, rows.len() as u16));
            rows.push(Line::from(format!(" › {field}")).fg(theme.text));
        }
        let choices = self.matches();
        let room = height.saturating_sub(rows.len() + 2).max(1);
        let limit = room.min(12);
        let start = self
            .selected
            .saturating_sub(limit / 2)
            .min(choices.len().saturating_sub(limit));
        let mut labels = Vec::new();
        let mut skip = 0;
        for (i, (_, label)) in choices.iter().enumerate().skip(start).take(limit) {
            let first = labels.len();
            let label = clean(label).replace(['\n', '\t'], " ");
            for (line, _) in wrap(Line::from(label), width) {
                labels.push(if i == self.selected {
                    let prefix = if labels.len() == first {
                        " ❯ "
                    } else {
                        "   "
                    };
                    Line::from(format!("{prefix}{line}"))
                        .fg(theme.accent)
                        .bg(theme.band)
                        .bold()
                } else {
                    Line::from(format!("   {line}")).fg(theme.text)
                });
            }
            if i == self.selected {
                // Wrapped labels above the selection can consume several
                // rows. Keep its marker and as much of the label as fits.
                skip = labels.len().saturating_sub(room).min(first);
            }
        }
        let clipped = labels.len() > room || choices.len() > limit;
        rows.extend(labels.into_iter().skip(skip).take(room));
        let hint = if matches!(self.field, Field::Pick(..)) {
            if choices.is_empty() {
                rows.push(Line::from("   No matches").fg(theme.dim));
            }
            "esc cancel · ↑↓ move · enter select"
        } else {
            "esc cancel · enter confirm"
        };
        rows.push(if clipped {
            Line::from(format!("   {} of {}", self.selected + 1, choices.len())).fg(theme.dim)
        } else {
            Line::default()
        });
        rows.push(Line::from(format!("  {}", fit(hint, width))).fg(theme.dim));
        frame.render_widget(Paragraph::new(rows), area);
    }
}

#[test]
fn dialog_clips_and_erases_whole_graphemes() {
    use crossterm::event::KeyEvent;
    use ratatui::{Terminal, backend::TestBackend};
    let mut terminal = Terminal::new(TestBackend::new(12, 10)).unwrap();
    for field in [Field::Text, Field::Password] {
        let masked = matches!(field, Field::Password);
        let (reply, result) = mpsc::channel();
        let mut dialog = Dialog {
            title: "Value".into(),
            hint: String::new(),
            field,
            value: String::new(),
            selected: 0,
            reply,
        };
        // Only one spare cell. The leading two-cell glyph cannot fit.
        dialog.event(Event::Paste("👩‍💻payload".into()));
        let frame = terminal
            .draw(|f| dialog.render(f, Theme::default()))
            .unwrap();
        let shown: String = (3..12).map(|x| frame.buffer[(x, 2)].symbol()).collect();
        assert_eq!(
            shown.trim_end(),
            if masked {
                "••••••••"
            } else {
                "payload"
            }
        );

        dialog.event(Event::Paste("e\u{301}👨‍💻".into()));
        let key = |code| Event::Key(KeyEvent::new(code, M::NONE));
        dialog.event(key(K::Backspace));
        dialog.event(key(K::Backspace));
        assert!(dialog.event(key(K::Enter)));
        assert_eq!(result.recv().unwrap().as_deref(), Some("👩‍💻payload"));
    }
}
