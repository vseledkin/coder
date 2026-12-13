//! Coder's terminal palettes and responsive wordmark.

// Rust guideline compliant 2026-08-12

use ratatui::{
    style::{Color, Stylize},
    text::{Line, Span},
};
use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

#[derive(Clone, Copy, Debug)]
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
    spectrum: [u32; 8],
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
                    .is_some_and(|n| matches!(n, 7 | 15 | 231..=255));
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
                spectrum: [
                    0xD49400, 0xE86A0C, 0xEC3B3B, 0xEC3A7C, 0xC232BE, 0x6B3FF2, 0x2F6BF0, 0x0FA3D6,
                ],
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
                spectrum: [
                    0xFFC42E, 0xFF8A2A, 0xFF4A4A, 0xFF4D8D, 0xD43DD0, 0x7A4DFF, 0x3A78FF, 0x22C3F3,
                ],
            }
        }
    }
    fn gradient(self, text: &str, width: usize) -> Line<'static> {
        let last = self.spectrum.len() - 1;
        Line::from(
            text.chars()
                .enumerate()
                .map(|(i, ch)| {
                    let pos = i as f64 * last as f64 / (width - 1) as f64;
                    let j = (pos as usize).min(last - 1);
                    Span::raw(ch.to_string()).fg(blend(
                        rgb(self.spectrum[j]),
                        rgb(self.spectrum[j + 1]),
                        pos - j as f64,
                    ))
                })
                .collect::<Vec<_>>(),
        )
    }

    pub(super) fn wordmark(self) -> Line<'static> {
        self.gradient("Coder", 5).bold()
    }

    pub fn banner(
        self,
        width: usize,
        model: &str,
        provider: &str,
        auth: &str,
        path: &str,
    ) -> Vec<Line<'static>> {
        const MARK: [&str; 5] = [
            " ▄████▄            ██",
            "██▀  ▀▀  ▄██▄   ▄████  ▄██▄  ██▄██",
            "██      ██  ██ ██  ██ ██▄▄██ ██▀",
            "██▄  ▄▄ ██  ██ ██  ██ ██▀▀▀▀ ██",
            " ▀████▀  ▀██▀   ▀████  ▀████ ██",
        ];
        let logo_width = MARK.iter().map(|s| s.width()).max().unwrap_or_default();
        let wide = width >= logo_width + 30;
        let room = width.saturating_sub(if wide { logo_width + 6 } else { 3 });
        let mut about = model.to_owned();
        if !provider.is_empty() && about.width() + provider.width() + 3 <= room {
            about.push_str(" · ");
            about.push_str(provider);
        }
        let mut folder = path.to_string();
        if folder.width() > room {
            let mut n = 1;
            let mut at = path.len();
            for (i, ch) in path.grapheme_indices(true).rev() {
                n += ch.width();
                if n > room {
                    break;
                }
                at = i;
            }
            folder = format!("…{}", &path[at..]);
        }
        let mut title = self.wordmark();
        let version = concat!("  v", env!("CARGO_PKG_VERSION"));
        if room >= title.width() + version.width() {
            title.push_span(version.fg(self.dim).not_bold());
        }
        let mut details = vec![
            title,
            Line::default(),
            Line::from(fit(&about, room)).fg(self.text),
        ];
        if !auth.is_empty() {
            details.push(Line::from(fit(auth, room)).fg(self.dim));
        }
        details.push(Line::from(folder).fg(self.dim));
        if wide {
            details.resize(MARK.len(), Line::default());
        }
        details
            .into_iter()
            .enumerate()
            .map(|(i, detail)| {
                let mut row = Line::from("  ");
                if wide {
                    let mark = self.gradient(MARK[i], logo_width);
                    row.spans.extend(mark.spans);
                    row.push_span(" ".repeat(logo_width + 3 - MARK[i].width()));
                }
                for span in detail.spans {
                    let style = detail.style.patch(span.style);
                    row.push_span(span.style(style));
                }
                row
            })
            .collect()
    }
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
