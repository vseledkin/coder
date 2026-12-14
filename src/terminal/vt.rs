//! Decode keys and appearance reports from one Unix terminal input stream.

// Rust guideline compliant 2026-08-12

use crossterm::event::{
    Event, KeyCode as K, KeyEvent, KeyModifiers as M, MouseButton, MouseEvent, MouseEventKind,
};
use nix::{
    errno::Errno,
    poll::{PollFd, PollFlags, poll},
    unistd,
};
use std::{
    collections::VecDeque,
    io,
    os::fd::AsFd,
    time::{Duration, Instant},
};

#[derive(Debug, PartialEq)]
pub(super) enum Report {
    Mode(u8),
    Light(bool),
}

#[derive(Default)]
pub(super) struct Reader {
    pending: Vec<u8>,
    paste_at: Option<usize>,
    received: Option<Instant>,
    pub reports: Vec<Report>,
}

const ESC: u8 = 27;
const END: &[u8] = b"\x1b[201~";

impl Reader {
    pub fn poll(&mut self, events: &mut VecDeque<Event>) -> io::Result<()> {
        let stdin = io::stdin();
        let mut fd = [PollFd::new(stdin.as_fd(), PollFlags::POLLIN)];
        match poll(&mut fd, 20u16) {
            Err(Errno::EINTR) => return Ok(()),
            Err(e) => return Err(e.into()),
            Ok(0) => {
                if self
                    .received
                    .is_some_and(|t| t.elapsed() >= Duration::from_millis(32))
                {
                    self.decode(events, true);
                }
                return Ok(());
            }
            Ok(_) => {}
        }
        let mut bytes = [0; 16384];
        let n = match unistd::read(&stdin, &mut bytes) {
            Err(Errno::EINTR | Errno::EAGAIN) => return Ok(()),
            Err(e) => return Err(e.into()),
            Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
            Ok(n) => n,
        };
        self.pending.extend_from_slice(&bytes[..n]);
        self.received = Some(Instant::now());
        self.decode(events, false);
        Ok(())
    }

    fn decode(&mut self, events: &mut VecDeque<Event>, timeout: bool) {
        let mut offset = 0;
        while offset < self.pending.len() {
            let data = &self.pending[offset..];
            if let Some(at) = self.paste_at {
                // Search only new bytes and a possible split terminator. Control
                // sequences in a paste are text, including appearance reports.
                let Some(end) = data[at..].windows(END.len()).position(|w| w == END) else {
                    self.paste_at = Some(data.len().saturating_sub(END.len() - 1));
                    break;
                };
                events.push_back(Event::Paste(
                    String::from_utf8_lossy(&data[..at + end]).into_owned(),
                ));
                self.paste_at = None;
                offset += at + end + END.len();
            } else if data.starts_with(b"\x1b[200~") {
                self.paste_at = Some(0);
                offset += 6;
            } else if data.starts_with(b"\x1b]11;") {
                let Some(i) = data.iter().enumerate().skip(5).find_map(|(i, &b)| {
                    (b == 7 || b == ESC && data.get(i + 1) == Some(&b'\\')).then_some(i)
                }) else {
                    if data.len() <= 256 {
                        break;
                    }
                    offset += 5;
                    continue;
                };
                if let Some(light) = background(&data[5..i]) {
                    self.reports.push(Report::Light(light));
                }
                offset += i + if data[i] == 7 { 1 } else { 2 };
            } else if data.starts_with(b"\x1b[") || data.starts_with(b"\x1bO") {
                let Some(i) = data[2..].iter().position(|c| (0x40..=0x7e).contains(c)) else {
                    if data.len() < 256 && !(timeout && data.len() == 2) {
                        break;
                    }
                    offset += 2;
                    continue;
                };
                let end = i + 2;
                let args = std::str::from_utf8(&data[2..end]).unwrap_or("");
                match (args, data[end]) {
                    ("?997;1", b'n') => self.reports.push(Report::Light(false)),
                    ("?997;2", b'n') => self.reports.push(Report::Light(true)),
                    (args, b'y') if args.starts_with("?2031;") && args.ends_with('$') => {
                        if let Ok(mode) = args[6..args.len() - 1].parse() {
                            self.reports.push(Report::Mode(mode));
                        }
                    }
                    ("", b'M') => {
                        if data.len() < 6 {
                            break;
                        }
                        if let Some(event) = mouse(
                            data[3].saturating_sub(32),
                            data[4].saturating_sub(32).into(),
                            data[5].saturating_sub(32).into(),
                            false,
                        ) {
                            events.push_back(event);
                        }
                        offset += 6;
                        continue;
                    }
                    _ => events.extend(csi(args, data[end])),
                }
                offset += end + 1;
            } else {
                if !timeout && (data == [ESC] || b"\x1b]11;".starts_with(data)) {
                    break;
                }
                let alt = data[0] == ESC && data.len() > 1 && data[1] != ESC;
                let bytes = &data[usize::from(alt)..];
                let n = match bytes[0] {
                    0xc2..=0xdf => 2,
                    0xe0..=0xef => 3,
                    0xf0..=0xf4 => 4,
                    _ => 1,
                };
                if bytes.len() < n {
                    break;
                }
                let ch = std::str::from_utf8(&bytes[..n])
                    .ok()
                    .and_then(|s| s.chars().next());
                if let Some(ch) = ch {
                    events.push_back(key(ch, if alt { M::ALT } else { M::NONE }));
                    offset += n + usize::from(alt);
                } else {
                    offset += 1;
                }
            }
        }
        self.pending.drain(..offset);
        if timeout || self.pending.is_empty() {
            self.received = None;
        }
    }
}

fn key(ch: char, mut mods: M) -> Event {
    let code = match ch {
        '\r' => K::Enter,
        '\t' => K::Tab,
        '\x1b' => K::Esc,
        '\x7f' | '\x08' => K::Backspace,
        '\x01'..='\x1a' => {
            mods.insert(M::CONTROL);
            K::Char(char::from(ch as u8 + 96))
        }
        '\x1f' => {
            mods.insert(M::CONTROL);
            K::Char('_')
        }
        '\0' => K::Null,
        c => K::Char(c),
    };
    Event::Key(KeyEvent::new(code, mods))
}

fn csi(args: &str, end: u8) -> Option<Event> {
    if let Some(args) = args.strip_prefix('<')
        && matches!(end, b'm' | b'M')
    {
        let mut cols = args.split(';');
        return mouse(
            cols.next()?.parse().ok()?,
            cols.next()?.parse().ok()?,
            cols.next()?.parse().ok()?,
            end == b'm',
        );
    }
    if args.starts_with('?') {
        return None;
    }
    let mut args = args.split(';');
    let first = args.next()?.split(':').next()?;
    let mut modifier = args.next().unwrap_or("1").split(':');
    let bits = modifier.next()?.parse::<u8>().ok()?.saturating_sub(1);
    if modifier.next() == Some("3") {
        return None;
    }
    let mut mods = M::NONE;
    mods.set(M::SHIFT, bits & 1 != 0);
    mods.set(M::ALT, bits & 2 != 0);
    mods.set(M::CONTROL, bits & 4 != 0);
    let code = match end {
        b'A' => K::Up,
        b'B' => K::Down,
        b'C' => K::Right,
        b'D' => K::Left,
        b'H' => K::Home,
        b'F' => K::End,
        b'Z' => K::BackTab,
        b'u' => return Some(key(char::from_u32(first.parse().ok()?)?, mods)),
        b'~' => match first {
            "1" | "7" => K::Home,
            "2" => K::Insert,
            "3" => K::Delete,
            "4" | "8" => K::End,
            "5" => K::PageUp,
            "6" => K::PageDown,
            "27" => return Some(key(char::from_u32(args.next()?.parse().ok()?)?, mods)),
            _ => return None,
        },
        _ => return None,
    };
    Some(Event::Key(KeyEvent::new(code, mods)))
}

fn mouse(bits: u8, x: u16, y: u16, release: bool) -> Option<Event> {
    use MouseEventKind as Kind;
    let mut modifiers = M::NONE;
    modifiers.set(M::SHIFT, bits & 4 != 0);
    modifiers.set(M::ALT, bits & 8 != 0);
    modifiers.set(M::CONTROL, bits & 16 != 0);
    let button = match bits & 3 {
        1 => MouseButton::Middle,
        2 => MouseButton::Right,
        _ => MouseButton::Left,
    };
    let kind = match bits & 0b1100011 {
        64 => Kind::ScrollUp,
        65 => Kind::ScrollDown,
        35 => Kind::Moved,
        3 => Kind::Up(button),
        _ if release => Kind::Up(button),
        32..=34 => Kind::Drag(button),
        0..=2 => Kind::Down(button),
        _ => return None,
    };
    Some(Event::Mouse(MouseEvent {
        kind,
        column: x.checked_sub(1)?,
        row: y.checked_sub(1)?,
        modifiers,
    }))
}

fn background(raw: &[u8]) -> Option<bool> {
    let mut parts = std::str::from_utf8(raw)
        .ok()?
        .strip_prefix("rgb:")?
        .split('/');
    let mut channel = || {
        let hex = parts.next()?;
        if !(1..=4).contains(&hex.len()) || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        Some(u16::from_str_radix(hex, 16).ok()? as f64 / ((1u32 << (4 * hex.len())) - 1) as f64)
    };
    let brightness = 0.2126 * channel()? + 0.7152 * channel()? + 0.0722 * channel()?;
    parts.next().is_none().then_some(brightness > 0.5)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partial_reports_are_never_keys_and_pasted_reports_are_literal() {
        let pasted = "hello\x1b[?997;2n\x1b]11;rgb:f/f/f\x07\nworld";
        let input = format!(
            "\x1b[?2031;2$y\x1b]11;rgb:ffff/ffff/ffff\x1b\\\x1b[200~{pasted}\x1b[201~\x1b[?997;1n!"
        );
        for chunk in 1..=input.len() {
            let mut events = VecDeque::new();
            let mut reader = Reader::default();
            for bytes in input.as_bytes().chunks(chunk) {
                reader.pending.extend_from_slice(bytes);
                reader.decode(&mut events, false);
            }
            assert_eq!(
                reader.reports,
                [Report::Mode(2), Report::Light(true), Report::Light(false)]
            );
            assert_eq!(events, [Event::Paste(pasted.into()), key('!', M::NONE)]);
        }
        for bad in [
            b"rgb:/0/0".as_slice(),
            b"rgb:fffff/0/0",
            b"rgb:gg/ff/ff",
            b"rgb:0/0/0/0",
        ] {
            assert_eq!(background(bad), None);
        }
        assert_eq!(background(b"rgb:0/0/0"), Some(false));
        assert_eq!(background(b"rgb:F/ff/FFFF"), Some(true));
    }

    #[test]
    fn slow_report_then_escape_unicode_mouse_and_modified_keys() {
        let mut reader = Reader::default();
        let mut events = VecDeque::new();
        reader.pending.extend_from_slice(b"\x1b[?997;");
        reader.decode(&mut events, true);
        assert!(events.is_empty());
        reader.pending.extend_from_slice(b"2n\x1b");
        reader.decode(&mut events, true);
        assert_eq!(reader.reports, [Report::Light(true)]);
        for b in "界\x1bp\x1b[13;2u\x1b[1;1R\x1b[<0;2;3M\x1b[3~\x1b[A\x1b[1;3B".bytes() {
            reader.pending.push(b);
            reader.decode(&mut events, false);
        }
        assert_eq!(
            events,
            [
                key('\x1b', M::NONE),
                key('界', M::NONE),
                key('p', M::ALT),
                key('\r', M::SHIFT),
                Event::Mouse(MouseEvent {
                    kind: MouseEventKind::Down(MouseButton::Left),
                    column: 1,
                    row: 2,
                    modifiers: M::NONE
                }),
                Event::Key(KeyEvent::new(K::Delete, M::NONE)),
                Event::Key(KeyEvent::new(K::Up, M::NONE)),
                Event::Key(KeyEvent::new(K::Down, M::ALT)),
            ]
        );
    }
}
