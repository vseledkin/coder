//! Interactive phone host controls. Only fixed activity labels enter the log.

// Rust guideline compliant 2026-08-12

use std::{
    collections::VecDeque,
    io::{self, BufWriter},
    time::Instant,
};

use chrono::Local;
use crossterm::{
    cursor::{Hide, Show},
    event::{
        self, DisableBracketedPaste, EnableBracketedPaste, KeyCode, KeyEvent, KeyEventKind,
        KeyModifiers,
    },
    execute,
    style::ResetColor,
    terminal::{self, Clear, ClearType, EnterAlternateScreen, LeaveAlternateScreen},
};
use ratatui::{
    Frame, Terminal,
    backend::CrosstermBackend,
    layout::Rect,
    style::{Color, Style, Stylize},
    text::{Line, Span},
    widgets::{Block, BorderType, Paragraph},
};

const ACCENT: Color = Color::Cyan;
const LOG_LIMIT: usize = 128;
const VERIFY_WIDTH: u16 = 58;
const VERIFY_HEIGHT: u16 = 12;

pub(super) struct Restore;

impl Restore {
    pub(super) fn enter() -> io::Result<Self> {
        terminal::enable_raw_mode()?;
        let guard = Self;
        execute!(
            io::stderr(),
            EnterAlternateScreen,
            EnableBracketedPaste,
            Hide,
            Clear(ClearType::All)
        )?;
        Ok(guard)
    }
}

impl Drop for Restore {
    fn drop(&mut self) {
        let _ = execute!(
            io::stderr(),
            ResetColor,
            Clear(ClearType::All),
            Show,
            DisableBracketedPaste,
            LeaveAlternateScreen
        );
        let _ = terminal::disable_raw_mode();
        #[cfg(target_os = "macos")]
        {
            // As in the chat TUI, let Darwin clear PENDIN after restoring canonical mode.
            use nix::poll::{PollFd, PollFlags, poll};
            use std::os::fd::AsFd;
            let stdin = io::stdin();
            let _ = poll(&mut [PollFd::new(stdin.as_fd(), PollFlags::POLLIN)], 0u16);
        }
    }
}

pub(super) enum Action {
    Pair,
    Hide,
    Revoke,
    Quit,
    Deny,
    Verify(String),
}

enum Dialog {
    Main,
    Verify {
        code: String,
        input: String,
        until: Instant,
    },
    Revoke,
    Connecting,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Button {
    Pair,
    Revoke,
    Quit,
}

pub(super) struct Dashboard {
    pub(super) paired: bool,
    pub(super) qr: Option<(String, Instant)>,
    pub(super) notice: Option<&'static str>,
    bash: bool,
    connected: bool,
    dialog: Dialog,
    selected: Button,
    offset: usize,
    log: VecDeque<(String, &'static str)>,
}

impl Dashboard {
    pub(super) fn new(paired: bool, bash: bool) -> Self {
        let mut dashboard = Self {
            paired,
            bash,
            connected: false,
            qr: None,
            notice: None,
            dialog: Dialog::Main,
            selected: Button::Pair,
            offset: 0,
            log: VecDeque::new(),
        };
        dashboard.record("LAN host ready.");
        dashboard
    }

    pub(super) fn record(&mut self, message: &'static str) {
        if self.log.len() == LOG_LIMIT {
            self.log.pop_front();
        }
        if self.offset > 0 {
            self.offset = (self.offset + 1).min(LOG_LIMIT - 1);
        }
        self.log
            .push_back((Local::now().format("%H:%M:%S").to_string(), message));
    }

    pub(super) fn connection(&mut self, connected: bool) {
        self.connected = connected;
        self.record(if connected {
            "iPhone connected."
        } else {
            "iPhone disconnected. Sessions retained."
        });
    }

    pub(super) fn confirm(&mut self, code: String, until: Instant) {
        self.qr = None;
        self.dialog = Dialog::Verify {
            code,
            input: String::new(),
            until,
        };
    }

    pub(super) fn home(&mut self) {
        self.qr = None;
        self.dialog = Dialog::Main;
        self.selected = Button::Pair;
    }

    fn buttons(&self) -> &'static [Button] {
        if self.paired {
            &[Button::Pair, Button::Revoke, Button::Quit]
        } else {
            &[Button::Pair, Button::Quit]
        }
    }

    pub(super) fn key(&mut self, key: KeyEvent, area: Rect) -> Option<Action> {
        if key.kind != KeyEventKind::Press {
            return None;
        }
        if key.modifiers == KeyModifiers::CONTROL && key.code == KeyCode::Char('c') {
            return Some(Action::Quit);
        }
        if !(key.modifiers - KeyModifiers::SHIFT).is_empty() {
            return None;
        }
        use KeyCode::{Char, Enter, Esc};
        let visible = area.width >= VERIFY_WIDTH && area.height >= VERIFY_HEIGHT;
        match &mut self.dialog {
            Dialog::Verify { input, .. } => {
                match key.code {
                    Esc => return Some(Action::Deny),
                    Char(c) if visible && input.len() < 8 && c.is_ascii_hexdigit() => {
                        input.push(c.to_ascii_lowercase())
                    }
                    KeyCode::Backspace => {
                        input.pop();
                    }
                    Enter if visible && input.len() == 8 => {
                        let answer = std::mem::take(input);
                        self.dialog = Dialog::Connecting;
                        return Some(Action::Verify(answer));
                    }
                    _ => (),
                }
                return None;
            }
            Dialog::Revoke => {
                match key.code {
                    Char('y' | 'Y') if visible => return Some(Action::Revoke),
                    Esc | Char('n' | 'N') => self.dialog = Dialog::Main,
                    _ => (),
                }
                return None;
            }
            Dialog::Connecting => return None,
            Dialog::Main => (),
        }
        let buttons = self.buttons();
        let chosen = match key.code {
            Char('q' | 'Q') => Button::Quit,
            Char('r' | 'R') if self.paired => Button::Revoke,
            Char('p' | 'P') => Button::Pair,
            KeyCode::Up
            | KeyCode::Down
            | KeyCode::PageUp
            | KeyCode::PageDown
            | KeyCode::Home
            | KeyCode::End => {
                let rows = usize::from(self.panes(area).1.height.saturating_sub(2));
                if rows > 0 {
                    let limit = self.log.len().saturating_sub(rows);
                    self.offset = self.offset.min(limit);
                    self.offset = match key.code {
                        KeyCode::Up => (self.offset + 1).min(limit),
                        KeyCode::Down => self.offset.saturating_sub(1),
                        KeyCode::PageUp => (self.offset + rows).min(limit),
                        KeyCode::PageDown => self.offset.saturating_sub(rows),
                        KeyCode::Home => limit,
                        _ => 0,
                    };
                }
                return None;
            }
            Esc if self.qr.is_some() => return Some(Action::Hide),
            Enter => self.selected,
            KeyCode::Left | KeyCode::BackTab | KeyCode::Right | KeyCode::Tab => {
                let index = buttons
                    .iter()
                    .position(|b| *b == self.selected)
                    .unwrap_or(0);
                let delta = if matches!(key.code, KeyCode::Left | KeyCode::BackTab) {
                    buttons.len() - 1
                } else {
                    1
                };
                self.selected = buttons[(index + delta) % buttons.len()];
                return None;
            }
            _ => return None,
        };
        match chosen {
            Button::Pair => Some(Action::Pair),
            Button::Quit => Some(Action::Quit),
            Button::Revoke => {
                self.dialog = Dialog::Revoke;
                None
            }
        }
    }

    // Keep all QR modules and their quiet zone intact. Prefer side-by-side,
    // then stacked, then a dedicated QR with Esc returning to the log.
    fn panes(&self, area: Rect) -> (Rect, Rect) {
        let body = Rect::new(0, 1, area.width, area.height.saturating_sub(2));
        let Some((image, _)) = &self.qr else {
            return (Rect::default(), body);
        };
        let (w, h) = qr_size(image);
        if body.width < w || body.height <= h {
            return (
                Rect::new(0, 1, area.width, 2),
                Rect::new(0, 3, body.width, body.height.saturating_sub(2)),
            );
        }
        if body.width >= w + 44 {
            (
                Rect::new(0, 1, w + 2, body.height),
                Rect::new(w + 2, 1, body.width - w - 2, body.height),
            )
        } else if body.height >= h + 6 {
            (
                Rect::new(0, 1, body.width, h + 1),
                Rect::new(0, h + 2, body.width, body.height - h - 1),
            )
        } else {
            (body, Rect::default())
        }
    }

    fn activity(&self, frame: &mut Frame<'_>, area: Rect) {
        if area.height < 3 {
            return;
        }
        let rows = usize::from(area.height - 2);
        let offset = self.offset.min(self.log.len().saturating_sub(rows));
        let status = if offset == 0 {
            " LIVE ".green()
        } else {
            " PAUSED ".yellow()
        };
        let mut block = Block::bordered()
            .border_type(BorderType::Rounded)
            .border_style(Style::new().dark_gray())
            .title(" Activity ".fg(ACCENT).bold())
            .title(Line::from(status).right_aligned());
        if self.log.len() > rows {
            block = block
                .title_bottom(Line::from(" ↑ ↓ Scroll · End Live ".fg(ACCENT)).right_aligned());
        }
        let inner = block.inner(area);
        frame.render_widget(block, area);
        let start = self.log.len().saturating_sub(rows + offset);
        for (i, (time, message)) in self.log.iter().skip(start).take(rows).enumerate() {
            let style = if message.contains("failed")
                || message.contains("interrupted")
                || message.contains("rejected")
            {
                Style::new().yellow()
            } else {
                Style::default()
            };
            frame.render_widget(
                Line::from(vec![
                    format!(" {time}  ").dark_gray(),
                    Span::styled(*message, style),
                ]),
                Rect::new(inner.x, inner.y + i as u16, inner.width, 1),
            );
        }
    }

    pub(super) fn render(&self, frame: &mut Frame<'_>) {
        let area = frame.area();
        if area.width < 34 || area.height < 5 {
            frame.render_widget(Paragraph::new("Enlarge terminal · Ctrl+C quits"), area);
            return;
        }
        let row = |y| Rect::new(0, y, area.width, 1);
        let state = if self.connected {
            "CONNECTED".green()
        } else if self.paired {
            "PAIRED · WAITING".yellow()
        } else {
            "NOT PAIRED".yellow()
        };
        let mut header = vec![
            "  CODER ".bold().fg(ACCENT),
            " / serve    ".bold(),
            state.bold(),
        ];
        if area.width >= 54 {
            header.push(if self.bash {
                "    Bash ON".red().bold()
            } else {
                "    Bash off".dark_gray()
            });
        }
        frame.render_widget(Line::from(header), row(0));

        if !matches!(self.dialog, Dialog::Main) {
            if area.width < VERIFY_WIDTH || area.height < VERIFY_HEIGHT {
                frame.render_widget(
                    Line::from("Enlarge terminal · Esc cancels").centered(),
                    row(area.height / 2),
                );
                return;
            }
            let (lines, help) = match &self.dialog {
                Dialog::Verify { code, input, until } => {
                    let seconds = until.saturating_duration_since(Instant::now()).as_secs() + 1;
                    let bash = if self.bash {
                        "Unsandboxed Bash is ON.".red().bold()
                    } else {
                        "Bash is off.".dark_gray()
                    };
                    (
                        vec![
                            "Verify iPhone".bold().fg(ACCENT).into(),
                            format!("Compare with iPhone:  {code}  ·  {seconds}s")
                                .bold()
                                .into(),
                            "Only if they match, enter the eight characters.".into(),
                            format!("[ {}{} ]", input, "_".repeat(8 - input.len()))
                                .fg(ACCENT)
                                .bold()
                                .into(),
                            "Grants folder browsing, creation and phone sessions.".into(),
                            bash.into(),
                            if self.paired {
                                "Replaces the paired iPhone.".yellow().into()
                            } else {
                                Line::default()
                            },
                        ],
                        "Enter  Approve     Esc  Deny",
                    )
                }
                Dialog::Revoke => (
                    vec![
                        "Revoke access and stop?".red().bold().into(),
                        "Forgets this iPhone and stops pending work.".into(),
                        "Does not erase session history or undo changes.".into(),
                    ],
                    "Y  Revoke and stop     Esc  Cancel",
                ),
                Dialog::Connecting => (
                    vec!["Establishing secure connection…".fg(ACCENT).into()],
                    "Ctrl+C  Quit",
                ),
                Dialog::Main => return,
            };
            let y = (area.height - lines.len() as u16) / 2;
            frame.render_widget(
                Paragraph::new(lines).centered(),
                Rect::new(0, y, area.width, area.height - y),
            );
            frame.render_widget(Line::from(help).centered().bold(), row(area.height - 1));
            return;
        }
        let (pairing, log) = self.panes(area);
        if let Some((image, expires)) = &self.qr {
            let secs = expires.saturating_duration_since(Instant::now()).as_secs();
            let title = format!("Pair Mac · Private QR · {}:{:02}", secs / 60, secs % 60);
            frame.render_widget(
                Line::from(title).centered().bold(),
                Rect::new(pairing.x, 1, pairing.width, 1),
            );
            let (width, height) = qr_size(image);
            if pairing.width >= width && pairing.height > height {
                let rect = Rect::new(
                    pairing.x + (pairing.width - width) / 2,
                    2 + (pairing.height - 1 - height) / 2,
                    width,
                    height,
                );
                frame.render_widget(
                    Paragraph::new(image.as_str()).style(Style::new().black().on_white()),
                    rect,
                );
            } else {
                frame.render_widget(
                    Line::from(format!("QR needs {width} × {} · Zoom out", height + 3))
                        .centered()
                        .yellow(),
                    row(2),
                );
            }
            if let Some(message) = self.notice {
                frame.render_widget(Line::from(message).centered().yellow(), row(0));
            }
        }
        self.activity(frame, log);
        let mut menu = Vec::new();
        for button in self.buttons() {
            let label = match button {
                Button::Pair if self.qr.is_some() => " P Refresh ",
                Button::Pair => " P Pair ",
                Button::Revoke => " R Revoke ",
                Button::Quit => " Q Quit ",
            };
            menu.push(if self.selected == *button {
                label.black().on_cyan().bold()
            } else {
                label.bold()
            });
        }
        if self.qr.is_some() {
            menu.push(" Esc Hide ".dark_gray());
        }
        if area.width >= 68 {
            menu.push("   ← → Select   Enter Run".dark_gray());
        }
        frame.render_widget(Line::from(menu).centered(), row(area.height - 1));
    }
}

fn qr_size(image: &str) -> (u16, u16) {
    (
        image.lines().next().map_or(0, |line| line.chars().count()) as u16,
        image.lines().count() as u16,
    )
}

pub(super) struct Screen {
    terminal: Terminal<CrosstermBackend<BufWriter<io::Stderr>>>,
    input: crate::terminal::KeyReader,
    events: VecDeque<event::Event>,
    last_area: Rect,
}

impl Screen {
    pub(super) fn new() -> io::Result<Self> {
        Ok(Self {
            terminal: Terminal::new(CrosstermBackend::new(BufWriter::new(io::stderr())))?,
            input: crate::terminal::KeyReader::default(),
            events: VecDeque::new(),
            last_area: Rect::default(),
        })
    }

    pub(super) fn draw(&mut self, dashboard: &Dashboard) -> io::Result<()> {
        self.last_area = self.terminal.draw(|frame| dashboard.render(frame))?.area;
        Ok(())
    }

    // Observe dimensions separately from input: resizing must never swallow a key.
    pub(super) fn poll(&mut self, dashboard: &mut Dashboard) -> io::Result<Option<Action>> {
        if self.events.is_empty() {
            self.input.poll_now(&mut self.events)?;
        }
        let area = Rect::from(self.terminal.size()?);
        if self.events.is_empty() && area == self.last_area {
            return Ok(None);
        }
        // Never treat a bracketed paste as approval. Limit input work per tick.
        for _ in 0..32 {
            let Some(input) = self.events.pop_front() else {
                break;
            };
            if let event::Event::Key(key) = input
                && let Some(action) = dashboard.key(key, area)
            {
                return Ok(Some(action));
            }
        }
        self.draw(dashboard)?;
        Ok(None)
    }
}
