//! Voice setup and repair. Keep the same panel in place from consent to verification.

// Rust guideline compliant 2026-08-12

use super::{
    ISOLATOR_BYTES, MODEL_BYTES, MODEL_SIZE, Phase, Screen, Voice, animation_tick, isolator_path,
    spinner,
};
use crate::terminal::{
    Theme, clean,
    theme::{blend, suffix},
};
use crossterm::event::{
    Event, KeyCode as K, KeyEventKind, KeyModifiers as M, MouseButton, MouseEventKind,
};
use ratatui::{
    Frame,
    layout::{Constraint::Length, Position, Rect},
    style::{Color, Style, Stylize},
    text::Line,
    widgets::{Block, BorderType, Clear},
};
use std::time::Instant;
use unicode_width::UnicodeWidthStr;

/// Share the button rectangles between painting and hit testing, including after a resize.
struct Panel {
    area: Rect,
    yes: Rect,
    no: Rect,
    compact: bool,
}

impl Panel {
    fn new(screen: Rect, downloading: bool) -> Self {
        let area = screen.centered(Length(66), Length(13));
        let compact = area.width < 32;
        let row = area
            .bottom()
            .saturating_sub(if area.height >= 10 { 3 } else { 2 });
        let (yes, no, gap) = match (downloading, compact) {
            (true, _) => (0, 10, 0),
            (false, true) => (5, 4, 1),
            (false, false) => (17, 11, 2),
        };
        let x = area.x + area.width.saturating_sub(yes + no + gap) / 2;
        Self {
            area,
            yes: Rect::new(x, row, yes, 1),
            no: Rect::new(x + yes + gap, row, no, 1),
            compact,
        }
    }

    fn line(&self, f: &mut Frame<'_>, y: u16, text: Line<'_>) {
        let rect = Rect::new(self.area.x + 1, self.area.y + y, self.area.width - 2, 1);
        f.render_widget(text.centered(), rect);
    }
}

impl Screen {
    /// Keep paste, stray clicks and unrelated keys out of the draft while setup owns focus.
    pub(in crate::terminal) fn voice_setup_event(
        &mut self,
        event: &Event,
        (w, h): (u16, u16),
    ) -> bool {
        if !self.voice.setup_open() || matches!(event, Event::Resize(..)) {
            return false;
        }
        let downloading = self.voice.phase == Phase::Downloading;
        let choice = match event {
            Event::Key(k) if k.kind == KeyEventKind::Press => match k.code {
                K::Esc => Some(false),
                K::Char('c') if k.modifiers.contains(M::CONTROL) => Some(false),
                _ if downloading
                    || w < 12
                    || h < 6
                    || k.modifiers.intersects(M::CONTROL | M::ALT) =>
                {
                    None
                }
                K::Char('y' | 'Y') => Some(true),
                K::Char('n' | 'N') => Some(false),
                K::Enter => Some(matches!(
                    self.voice.phase,
                    Phase::Consent { download: true, .. }
                )),
                K::Left | K::Right | K::Tab | K::BackTab => {
                    if let Phase::Consent { download, .. } = &mut self.voice.phase {
                        *download = match k.code {
                            K::Left => true,
                            K::Right => false,
                            _ => !*download,
                        };
                    }
                    None
                }
                _ => None,
            },
            Event::Mouse(m)
                if m.kind == MouseEventKind::Down(MouseButton::Left) && w >= 12 && h >= 6 =>
            {
                let panel = Panel::new(Rect::new(0, 0, w, h), downloading);
                let pos = Position::new(m.column, m.row);
                if panel.no.contains(pos) {
                    Some(false)
                } else if panel.yes.contains(pos) {
                    Some(true)
                } else {
                    None
                }
            }
            _ => None,
        };
        match choice {
            Some(true) => self.voice_download(),
            Some(false) => {
                self.voice_off();
                if downloading {
                    self.flash = Some((
                        Instant::now(),
                        "  Download stopped · /voice to resume".into(),
                    ));
                }
            }
            None => {}
        }
        true
    }
}

impl Voice {
    pub(in crate::terminal) fn setup_open(&self) -> bool {
        matches!(self.phase, Phase::Consent { .. } | Phase::Downloading)
    }

    fn destination(&self, width: usize) -> String {
        let Some(home) = &self.home else {
            return String::new();
        };
        let path = if self.setting_up_isolator {
            isolator_path(home)
        } else {
            self.settings.model(home)
        };
        let path = std::env::home_dir()
            .and_then(|base| path.strip_prefix(base).ok())
            .map_or_else(|| path.clone(), |tail| std::path::Path::new("~").join(tail));
        let name = clean(&path.to_string_lossy()).replace(['\n', '\r', '\t'], " ");
        if name.width() <= width {
            name
        } else {
            format!("…{}", suffix(&name, width.saturating_sub(1)))
        }
    }

    pub(in crate::terminal) fn render_setup(&self, f: &mut Frame<'_>, p: Theme, now: Instant) {
        let screen = f.area();
        let panel = Panel::new(screen, self.phase == Phase::Downloading);
        let area = panel.area;
        let width = usize::from(area.width - 2);
        let heading = if area.height >= 12 { 2 } else { 1 };
        f.buffer_mut()
            .set_style(screen, Style::new().fg(p.rule).bg(Color::Reset));
        f.render_widget(Clear, area);
        f.render_widget(
            Block::bordered()
                .border_type(BorderType::Rounded)
                .border_style(p.accent)
                .bg(p.band),
            area,
        );
        let repair = matches!(self.phase, Phase::Consent { repair: true, .. });
        let title = if repair {
            let title = if width >= 24 {
                "⚠  Voice model damaged"
            } else {
                "Damaged"
            };
            Line::from(title).fg(p.warning).bold()
        } else if width >= 34 {
            Line::from(vec![
                "▁▃▆▂▅█▃▂  ".fg(p.accent),
                "Voice input".fg(p.text).bold(),
                "  ▂▃█▅▂▆▃▁".fg(p.accent),
            ])
        } else if width >= 11 {
            Line::from("Voice input").fg(p.text).bold()
        } else {
            Line::from("Voice").fg(p.text).bold()
        };
        panel.line(f, heading, title);
        let hint = if let Phase::Consent { download, repair } = self.phase {
            panel.consent(f, p, self, download, repair)
        } else {
            panel.progress(f, p, self, now)
        };
        if area.height >= 10 {
            panel.line(f, area.height - 2, Line::from(hint).fg(p.dim));
        }
    }
}

impl Panel {
    fn consent(
        &self,
        f: &mut Frame<'_>,
        p: Theme,
        voice: &Voice,
        download: bool,
        repair: bool,
    ) -> &'static str {
        let height = self.area.height;
        let width = usize::from(self.area.width - 2);
        let roomy = height >= 12;
        let body = if roomy { 4 } else { 2 };
        if height >= 7 {
            let model = if repair && width >= 42 {
                "The installed model failed its checksum."
            } else if repair && width >= 16 {
                "Checksum failed"
            } else if voice.setting_up_isolator {
                if width >= 36 {
                    "Download Inworld Voice Isolator v1?"
                } else {
                    "Inworld"
                }
            } else if width >= 40 {
                "Download Whisper large-v3-turbo (Q5_0)?"
            } else if width >= 22 {
                "Whisper large-v3-turbo"
            } else {
                "Whisper"
            };
            self.line(f, body, Line::from(model).fg(p.text).bold());
        }
        let model_size = if voice.setting_up_isolator {
            "233 MB"
        } else {
            MODEL_SIZE
        };
        let mut size = Line::from(model_size.fg(p.accent).bold());
        if width >= 28 {
            let detail = if voice.setting_up_isolator {
                "  ·  Inworld realtime"
            } else if repair {
                "  ·  Whisper large-v3-turbo"
            } else {
                "  ·  One-time download"
            };
            if model_size.width() + detail.width() <= width {
                size.push_span(detail.fg(p.dim));
            }
        }
        self.line(f, body + u16::from(height >= 7), size);
        if height >= 9 {
            self.line(
                f,
                body + 2,
                Line::from(voice.destination(width - 2)).fg(p.dim),
            );
        }
        if height >= 8 {
            let note = if repair && width >= 49 {
                "Only a verified download replaces this file."
            } else if repair && width >= 25 {
                "Verify before replacing"
            } else if width >= 32 {
                "✓ Audio stays on this computer"
            } else if width >= 18 {
                "✓ Local audio only"
            } else {
                "Local only"
            };
            self.line(
                f,
                body + if roomy {
                    4
                } else if height >= 9 {
                    3
                } else {
                    2
                },
                Line::from(note).fg(if repair { p.dim } else { p.ok }),
            );
        }
        let (yes, no) = if self.compact {
            ("Yes", "No")
        } else if repair {
            ("Repair model", "Not now")
        } else {
            ("Yes, download", "Not now")
        };
        f.render_widget(button(yes, p, download), self.yes);
        f.render_widget(button(no, p, !download), self.no);
        if width >= 40 {
            "← → choose   Enter confirm   Esc cancel"
        } else if width >= 18 {
            "Y / N  ·  Esc back"
        } else {
            "Y / N"
        }
    }

    fn progress(&self, f: &mut Frame<'_>, p: Theme, voice: &Voice, now: Instant) -> &'static str {
        let height = self.area.height;
        let width = usize::from(self.area.width - 2);
        let roomy = height >= 12;
        let body = if roomy { 4 } else { 2 };
        let (done, reported) = voice.progress;
        let pinned = if voice.setting_up_isolator {
            ISOLATOR_BYTES
        } else {
            MODEL_BYTES
        };
        // The model is pinned, so even before the HTTP headers arrive we
        // know the denominator. A resumed transfer already includes prior bytes.
        let total = if reported == 0 { pinned } else { reported };
        let done = done.min(total);
        let percent = (u128::from(done) * 100 / u128::from(total)) as usize;
        let bar_width = width.saturating_sub(6).max(8);
        if height >= 7 {
            let label = if done == 0 {
                "Connecting…"
            } else if done == total {
                "Verifying model"
            } else if voice.setting_up_isolator {
                "Downloading Inworld"
            } else {
                "Downloading Whisper"
            };
            let label = if width >= 23 {
                format!("{} {label}", spinner(now))
            } else {
                label
                    .split_whitespace()
                    .next()
                    .unwrap_or_default()
                    .to_owned()
            };
            self.line(f, body, Line::from(label).fg(p.text).bold());
        }
        let bar_y = body + if roomy { 2 } else { u16::from(height >= 7) };
        self.line(f, bar_y, meter(bar_width, p, animation_tick(now), percent));
        let mut stats = Line::from(format!("{percent}%").fg(p.accent).bold());
        if width >= 22 {
            stats.push_span(
                format!("  ·  {} / {} MB", done / 1_000_000, total / 1_000_000).fg(p.text),
            );
        }
        self.line(f, bar_y + 1, stats);
        f.render_widget(button("Cancel", p, false), self.no);
        if width >= 36 {
            "Esc stops  ·  /voice resumes later"
        } else {
            "Esc stops"
        }
    }
}

fn button(label: &'static str, p: Theme, selected: bool) -> Line<'static> {
    let text = Line::from(label).centered();
    if selected {
        text.bg(p.accent).fg(p.band).bold()
    } else {
        text.bg(blend(p.band, p.text, 0.09)).fg(p.text)
    }
}

fn meter(width: usize, p: Theme, tick: usize, percent: usize) -> Line<'static> {
    let mut line = Line::default();
    for i in 0..width {
        let lit = i < width * percent / 100;
        let color = if lit {
            let base = blend(p.accent, p.code, i as f64 / width as f64);
            // A traveling glint keeps the bar alive between progress reports.
            let distance = i.abs_diff(tick % width).min(5);
            blend(base, p.text, (5 - distance) as f64 / 8.)
        } else {
            p.rule
        };
        line.push_span(if lit { "━" } else { "─" }.fg(color));
    }
    line
}
