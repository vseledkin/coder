//! Separate terminal appearance replies from keyboard and paste events.

// Rust guideline compliant 2026-08-12

mod policy;

use super::{ESC, Report, background};

const OSC: &[u8] = b"\x1b]11;";
const MODE: &[u8] = b"\x1b[?2031;";
const SCHEME: &[u8] = b"\x1b[?997;";
const MAX_REPORT: usize = 256;

pub(super) enum Frame {
    Wait,
    Consume(usize, Option<Report>),
}

// Store a possible keyboard boundary only after a complete value. If a
// terminator eventually arrives, the whole framed reply takes precedence.
#[derive(Default)]
pub(super) struct Parser {
    paused: Option<usize>,
}

impl Parser {
    pub(super) fn parse(&mut self, data: &[u8], timeout: bool) -> Option<Frame> {
        if data.len() < 3 || data[0] != ESC {
            return None;
        }
        let frame = if let Some(body) = data.strip_prefix(OSC) {
            self.osc(body, timeout)
        } else if let Some(body) = data.strip_prefix(MODE) {
            self.csi(body, true, timeout)
        } else if let Some(body) = data.strip_prefix(SCHEME) {
            self.csi(body, false, timeout)
        } else if OSC.starts_with(data) {
            // ESC ] 1 and ESC ] 1 1 are unambiguous even after a key timeout.
            Frame::Wait
        } else {
            return None;
        };
        if matches!(frame, Frame::Consume(..)) {
            self.paused = None;
        }
        Some(frame)
    }

    fn unfinished(&self, recognized: usize, boundary: bool, timeout: bool, invalid: bool) -> Frame {
        match policy::cut(recognized, self.paused, boundary, timeout, invalid) {
            Some(at) => Frame::Consume(at, None),
            None => Frame::Wait,
        }
    }

    fn osc(&mut self, body: &[u8], timeout: bool) -> Frame {
        let base = OSC.len();
        // A second escape sequence or an Enter interrupts a damaged reply.
        // Never scan across it to consume a later report's terminator.
        if let Some(end) = body.iter().position(u8::is_ascii_control) {
            let len = match body[end..] {
                [7, ..] => 1,
                [ESC, b'\\', ..] => 2,
                [ESC] => return Frame::Wait,
                _ => return self.unfinished(base + rgb_prefix(&body[..end]), true, timeout, true),
            };
            return Frame::Consume(
                base + end + len,
                background(&body[..end]).map(Report::Light),
            );
        }
        let recognized = rgb_prefix(body);
        // A read may already include keyboard input after the last channel.
        // Prefer an earlier pause when the draft starts with hex digits.
        if timeout && background(&body[..recognized]).is_some() {
            self.paused.get_or_insert(base + recognized);
        }
        self.unfinished(
            base + recognized,
            body.len() >= MAX_REPORT,
            timeout,
            recognized < body.len(),
        )
    }

    fn csi(&mut self, body: &[u8], mode: bool, timeout: bool) -> Frame {
        let base = if mode { MODE.len() } else { SCHEME.len() };
        let digits = body
            .iter()
            .take_while(|c| c.is_ascii_digit() || **c == b';')
            .count();
        let tail = &body[digits..];
        let value = &body[..digits];
        let suffix = if mode { b"$y".as_slice() } else { b"n" };
        if tail.starts_with(suffix) {
            let report = match (mode, value) {
                (false, b"1") => Some(Report::Light(false)),
                (false, b"2") => Some(Report::Light(true)),
                (true, [n @ b'0'..=b'9']) => Some(Report::Mode(n - b'0')),
                _ => None,
            };
            return Frame::Consume(base + digits + suffix.len(), report);
        }
        let recognized = base + digits + usize::from(mode && tail.starts_with(b"$"));
        let invalid = !suffix.starts_with(tail);
        if timeout && digits == 1 && !invalid {
            self.paused = Some(recognized);
        }
        self.unfinished(
            recognized,
            invalid || body.len() >= MAX_REPORT,
            timeout,
            invalid,
        )
    }
}

// Bound the portion that can belong to an unfinished rgb:h/h/h reply.
// A byte outside the grammar is the start of ordinary terminal input.
fn rgb_prefix(body: &[u8]) -> usize {
    let mut n = 0;
    for byte in b"rgb:" {
        if body.get(n) != Some(byte) {
            return n;
        }
        n += 1;
    }
    for channel in 0..3 {
        let start = n;
        while n < start + 4 && body.get(n).is_some_and(u8::is_ascii_hexdigit) {
            n += 1;
        }
        if channel == 2 || start == n || body.get(n) != Some(&b'/') {
            break;
        }
        n += 1;
    }
    n
}
