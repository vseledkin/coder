//! Coder's terminal palettes and session header.

// Rust guideline compliant 2026-08-12

use ratatui::{
    style::{Color, Stylize},
    text::Line,
};
use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Theme {
    pub accent: Color,
    pub text: Color,
    pub dim: Color,
    pub rule: Color,
    pub band: Color,
    pub code: Color,
    pub shell: Color,
    pub ok: Color,
    pub err: Color,
    pub warning: Color,
    pub critical: Color,
    pub num: Color,
    pub string: Color,
}
fn rgb(v: u32) -> Color {
    Color::Rgb((v >> 16) as u8, (v >> 8) as u8, v as u8)
}
pub(super) fn blend(a: Color, b: Color, t: f64) -> Color {
    if let (Color::Rgb(r, g, b), Color::Rgb(x, y, z)) = (a, b) {
        let c = |l: u8, h: u8| (l as f64 + (h as f64 - l as f64) * t.clamp(0., 1.)).round() as u8;
        Color::Rgb(c(r, x), c(g, y), c(b, z))
    } else {
        b
    }
}
impl Default for Theme {
    fn default() -> Self {
        Self::new("auto")
    }
}
impl Theme {
    pub fn new(name: &str) -> Self {
        let light = name == "light"
            || name == "auto"
                && std::env::var("COLORFGBG")
                    .ok()
                    .and_then(|s| s.rsplit(';').next()?.parse::<u8>().ok())
                    // The xterm gray ramp starts at #080808 (232) and
                    // crosses half brightness at #808080 (244).
                    .is_some_and(|n| matches!(n, 7 | 15 | 231 | 244..=255));
        if light {
            Self {
                accent: rgb(0x6B3FF2),
                text: rgb(0x0B0B0C),
                dim: rgb(0x66666B),
                rule: rgb(0xB4B4AE),
                band: rgb(0xE9E9E4),
                code: rgb(0x2A5FD1),
                shell: rgb(0xD92A5E),
                ok: rgb(0x1A7F37),
                err: rgb(0xCF222E),
                warning: rgb(0xA56100),
                critical: rgb(0xCF222E),
                num: rgb(0x8A5300),
                string: rgb(0x22723F),
            }
        } else {
            Self {
                accent: rgb(0xA48BFF),
                text: rgb(0xF5F5F2),
                dim: rgb(0x9C9CA1),
                rule: rgb(0x55555C),
                band: rgb(0x26262B),
                code: rgb(0x8FB6FF),
                shell: rgb(0xFF4D8D),
                ok: rgb(0x5CC98B),
                err: rgb(0xFF6B6B),
                warning: rgb(0xFFC42E),
                critical: rgb(0xFF4B50),
                num: rgb(0xEDC27A),
                string: rgb(0x9AD9AE),
            }
        }
    }

    pub fn banner(
        self,
        width: usize,
        model: &str,
        provider: &str,
        auth: &str,
        path: &str,
    ) -> Vec<Line<'static>> {
        let room = width.saturating_sub(3);
        let mut about = model.to_owned();
        if !provider.is_empty() && about.width() + provider.width() + 3 <= room {
            about.push_str(" · ");
            about.push_str(provider);
        }
        let mut folder = path.to_string();
        if folder.width() > room {
            folder = format!("…{}", suffix(path, room.saturating_sub(1)));
        }
        let mut title = Line::from("Coder").fg(self.text);
        let version = concat!("  v", env!("CARGO_PKG_VERSION"));
        if room >= title.width() + version.width() {
            title.push_span(version.fg(self.dim));
        }
        let mut details = vec![title];
        details.push(Line::from(fit(&about, room)).fg(self.text));
        if !auth.is_empty() {
            details.push(Line::from(fit(auth, room)).fg(self.dim));
        }
        details.push(Line::from(folder).fg(self.dim));
        details
            .into_iter()
            .map(|mut row| {
                row.spans.insert(0, "  ".into());
                row
            })
            .collect()
    }
}

/// Keep the longest suffix of whole graphemes that fits in the available cells.
pub(super) fn suffix(s: &str, width: usize) -> &str {
    let mut cells = 0;
    let mut start = s.len();
    for (i, glyph) in s.grapheme_indices(true).rev() {
        cells += glyph.width();
        if cells > width {
            break;
        }
        start = i;
    }
    &s[start..]
}

pub(super) fn fit(s: &str, width: usize) -> String {
    if s.width() <= width {
        return s.into();
    }
    if width == 0 {
        return String::new();
    }
    let mut cells = 1;
    let mut out = String::new();
    for c in s.graphemes(true) {
        cells += c.width();
        if cells > width {
            break;
        }
        out.push_str(c);
    }
    out.push('…');
    out
}

/// Only undo mode changes made by this process. A terminal can start with
/// notifications already enabled, permanently set, or unsupported.
#[derive(Default)]
pub(super) struct Appearance {
    pub attached: bool,
    pub auto: bool,
    mode: Option<u8>,
    owns: bool,
}

impl Appearance {
    fn write(&self, bytes: &[u8]) {
        use std::io::Write;
        if self.attached {
            let mut out = std::io::stdout().lock();
            let _ = out.write_all(bytes).and_then(|()| out.flush());
        }
    }

    pub fn configure(&mut self, auto: bool) {
        if self.auto != auto {
            self.auto = auto;
            if !auto {
                self.close();
            } else if self.mode.is_none() {
                self.write(b"\x1b[?2031$p");
            } else {
                self.subscribe();
            }
        }
        if auto {
            self.write(b"\x1b]11;?\x1b\\");
        }
    }

    fn subscribe(&mut self) {
        if self.auto && matches!(self.mode, Some(1..=3)) {
            if self.mode == Some(2) && !self.owns {
                self.owns = true;
                self.write(b"\x1b[?2031h");
            }
            self.write(b"\x1b[?996n");
        }
    }

    pub fn report(&mut self, report: super::vt::Report) -> Option<Theme> {
        use super::vt::Report;
        match report {
            Report::Mode(mode) if self.mode.is_none() => {
                self.mode = Some(mode);
                self.subscribe();
            }
            Report::Light(light) if self.auto => {
                return Some(Theme::new(if light { "light" } else { "dark" }));
            }
            _ => {}
        }
        None
    }

    pub fn close(&mut self) {
        if self.owns {
            self.write(b"\x1b[?2031l");
            self.owns = false;
        }
    }
}

impl Drop for Appearance {
    fn drop(&mut self) {
        self.close();
    }
}
