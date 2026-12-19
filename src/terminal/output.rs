//! Present only changed cells and cursor state, together in one terminal update.

// Rust guideline compliant 2026-08-12

use crossterm::SynchronizedUpdate;
use ratatui::{
    Terminal,
    backend::{Backend, ClearType, CrosstermBackend, WindowSize},
    buffer::Cell,
    layout::{Position, Size},
};
use std::{
    io::{self, Write},
    time::Duration,
};

// A nested PTY can share the parent's controlling terminal. Size frames
// for the actual output, not /dev/tty, which Crossterm checks first.
fn stdout_window() -> Option<WindowSize> {
    let w = rustix::termios::tcgetwinsize(io::stdout()).ok()?;
    Some(WindowSize {
        columns_rows: Size::new(w.ws_col, w.ws_row),
        pixels: Size::new(w.ws_xpixel, w.ws_ypixel),
    })
}

pub(super) fn size() -> io::Result<(u16, u16)> {
    match stdout_window() {
        Some(w) => Ok((w.columns_rows.width, w.columns_rows.height)),
        None => crossterm::terminal::size(),
    }
}

#[derive(Default)]
pub(super) struct Metrics {
    requested: u64,
    written: u64,
    cells: u64,
    bytes: u64,
    elapsed: Duration,
}

impl Metrics {
    pub(super) fn record<W>(&mut self, output: &mut Output<W>, duration: Duration) {
        self.requested += 1;
        self.written += u64::from(output.written != 0);
        self.cells += std::mem::take(&mut output.changed);
        self.bytes += std::mem::take(&mut output.written);
        self.elapsed += duration;
    }

    pub(super) fn report(&self, session: Duration) -> String {
        let seconds = session.as_secs_f64().max(0.001);
        format!(
            "TUI metrics: requested={} written={} cells={} bytes={} draw_us={} bytes_per_second={:.0}",
            self.requested,
            self.written,
            self.cells,
            self.bytes,
            self.elapsed.as_micros(),
            self.bytes as f64 / seconds
        )
    }
}

// Count bytes at the writer, including synchronized-update delimiters.
struct Meter<'a, W>(&'a mut W, &'a mut u64);

impl<W: Write> Write for Meter<'_, W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let n = self.0.write(bytes)?;
        *self.1 += n as u64;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0.flush()
    }
}

pub(super) struct Output<W> {
    writer: W,
    measure: bool,
    changed: u64,
    written: u64,
    bytes: Vec<u8>,
    visible: Option<bool>,
    cursor: Option<Position>,
}

impl<W: Write> Output<W> {
    pub(super) fn fullscreen(writer: W, measure: bool) -> io::Result<Terminal<Self>> {
        let mut output = Self {
            writer,
            measure,
            changed: 0,
            written: 0,
            bytes: Vec::new(),
            visible: None,
            cursor: None,
        };
        // Clear with the first frame, without querying cursor position on a PTY.
        output.clear()?;
        Terminal::new(output)
    }

    fn backend(&mut self) -> CrosstermBackend<&mut Vec<u8>> {
        CrosstermBackend::new(&mut self.bytes)
    }
}

impl<W: Write> Backend for Output<W> {
    type Error = io::Error;

    fn draw<'a, I>(&mut self, content: I) -> io::Result<()>
    where
        I: Iterator<Item = (u16, u16, &'a Cell)>,
    {
        // Even an empty Crossterm draw emits color resets. A nonempty diff
        // moves the hardware cursor, so restore it even at the same position.
        let mut cells = content.peekable();
        if cells.peek().is_some() {
            self.cursor = None;
            if self.measure {
                let mut count = 0;
                self.backend().draw(cells.inspect(|_| count += 1))?;
                self.changed += count;
            } else {
                self.backend().draw(cells)?;
            }
        }
        Ok(())
    }

    fn hide_cursor(&mut self) -> io::Result<()> {
        if self.visible != Some(false) {
            self.backend().hide_cursor()?;
            self.visible = Some(false);
        }
        Ok(())
    }

    fn show_cursor(&mut self) -> io::Result<()> {
        if self.visible != Some(true) {
            self.backend().show_cursor()?;
            self.visible = Some(true);
        }
        Ok(())
    }

    fn set_cursor_position<P: Into<Position>>(&mut self, position: P) -> io::Result<()> {
        let position = position.into();
        if self.cursor != Some(position) {
            self.backend().set_cursor_position(position)?;
            self.cursor = Some(position);
        }
        Ok(())
    }

    fn get_cursor_position(&mut self) -> io::Result<Position> {
        self.backend().get_cursor_position()
    }

    fn clear(&mut self) -> io::Result<()> {
        self.clear_region(ClearType::All)
    }

    fn clear_region(&mut self, kind: ClearType) -> io::Result<()> {
        self.cursor = None;
        self.backend().clear_region(kind)
    }

    fn size(&self) -> io::Result<Size> {
        size().map(Size::from)
    }

    fn window_size(&mut self) -> io::Result<WindowSize> {
        stdout_window().map_or_else(|| self.backend().window_size(), Ok)
    }

    fn flush(&mut self) -> io::Result<()> {
        if !self.bytes.is_empty() {
            if self.measure {
                Meter(&mut self.writer, &mut self.written)
                    .sync_update(|out| out.write_all(&self.bytes))??;
            } else {
                self.writer
                    .sync_update(|out| out.write_all(&self.bytes))??;
            }
            self.bytes.clear();
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ratatui::{TerminalOptions, Viewport, layout::Rect};

    #[test]
    fn unchanged_cells_and_cursor_emit_nothing() {
        let output = Output {
            writer: Vec::new(),
            measure: true,
            changed: 0,
            written: 0,
            bytes: Vec::new(),
            visible: None,
            cursor: None,
        };
        let mut term = Terminal::with_options(
            output,
            TerminalOptions {
                viewport: Viewport::Fixed(Rect::new(0, 0, 20, 2)),
            },
        )
        .unwrap();
        let mut rows = Vec::new();
        let mut metrics = Metrics::default();
        let mut total_bytes = 0;
        for (text, cursor) in [
            ("a", Some(1)),
            ("a", Some(1)),
            ("a", Some(0)),
            ("b", Some(0)),
            ("b", None),
            ("b", None),
            ("c", None),
            ("c", Some(0)),
        ] {
            term.draw(|frame| {
                frame.render_widget(text, frame.area());
                if let Some(x) = cursor {
                    frame.set_cursor_position((x, 0));
                }
            })
            .unwrap();
            let bytes = std::mem::take(&mut term.backend_mut().writer);
            total_bytes += bytes.len() as u64;
            metrics.record(term.backend_mut(), Duration::from_micros(3));
            assert_eq!(metrics.bytes, total_bytes);
            if !bytes.is_empty() {
                assert!(bytes.starts_with(b"\x1b[?2026h") && bytes.ends_with(b"\x1b[?2026l"));
            }
            rows.push([
                u64::from(!bytes.is_empty()),
                metrics.requested,
                metrics.written,
                metrics.cells,
                metrics.elapsed.as_micros() as u64,
            ]);
        }
        assert_eq!(metrics.requested, 8);
        assert_eq!(metrics.written, 6);
        assert_eq!(metrics.cells, 3);
        assert_eq!(metrics.elapsed.as_micros(), 24);
        assert_eq!(
            rows.iter().map(|r| r[0]).collect::<Vec<_>>(),
            [1, 0, 1, 1, 1, 0, 1, 1]
        );
        crate::receipts::observe("frameWrites.json", &rows);
    }
}
