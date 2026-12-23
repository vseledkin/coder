//! Read a dedicated push-only child connection into the ordinary bounded feed.

// Rust guideline compliant 2026-08-12

use super::{Active, Feed, REVIEWED, State, SyncSender, Update, channel};
use scope_window::dispatch::{Message, Phase, Validator};
use std::{
    io::{self, Read},
    path::Path,
};

/// Open the parent terminal's structural feed. No discovery or execution.
///
/// # Errors
/// Fails on an incompatible graph, pairing failure or unavailable reader thread.
pub fn connect(path: &Path) -> io::Result<Feed> {
    let (recorder, mut feed) = channel(1, 1024).ok_or(io::ErrorKind::InvalidData)?;
    let stream = scope_window::pair::connect(path, REVIEWED)?;
    let tx = recorder.tx.ok_or(io::ErrorKind::InvalidData)?;
    std::thread::Builder::new()
        .name("terminal-feed".into())
        .spawn(move || receive(stream, tx))?;
    feed.terminal = true;
    Ok(feed)
}

fn receive(mut stream: impl Read, tx: SyncSender<Update>) {
    let mut validator = Validator::default();
    let mut bytes = [0; 21];
    while stream.read_exact(&mut bytes).is_ok() {
        let Some(msg) = Message::decode(bytes).filter(|m| validator.accept(*m)) else {
            return;
        };
        let Message::Visit(visit) = msg else {
            let _ = tx.send(Update::End);
            return;
        };
        let event = Active {
            site: visit.site,
            id: visit.id,
            lane: 0,
            phase: match visit.phase {
                Phase::Running => State::Running,
                Phase::Returned => State::Returned,
                Phase::Failed => State::Failed,
            },
        };
        // Only the reader thread waits for the display. Coder never waits.
        if tx.send(Update::Visit(event, Some(visit.frame))).is_err() {
            return;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::live::Link;
    use scope_window::dispatch::Visit;

    #[test]
    fn terminal_feed_is_causal_and_breaks_on_truncated_or_invalid_input() {
        let mut bytes = Vec::new();
        for (site, id, frame) in [(7, 1, 0), (32, 2, 1), (8, 3, 0)] {
            if frame == 0 && id == 3 {
                bytes.extend(
                    Message::Visit(Visit {
                        site: 7,
                        id: 1,
                        frame: 0,
                        phase: Phase::Returned,
                    })
                    .encode(),
                );
            }
            bytes.extend(
                Message::Visit(Visit {
                    site,
                    id,
                    frame,
                    phase: Phase::Running,
                })
                .encode(),
            );
            if id != 1 {
                bytes.extend(
                    Message::Visit(Visit {
                        site,
                        id,
                        frame,
                        phase: Phase::Returned,
                    })
                    .encode(),
                );
            }
        }
        for suffix in [vec![], vec![0; 20], vec![4; 21], vec![0; 21]] {
            let (r, mut feed) = channel(1, 32).unwrap();
            receive(bytes.as_slice().chain(suffix.as_slice()), r.tx.unwrap());
            feed.poll();
            assert_eq!(feed.incoming(2), Some(Link::Call(1)));
            assert_eq!(feed.incoming(3), Some(Link::Control(1)));
            assert_eq!(feed.cursor(), 6);
            assert!(feed.ended);
            assert_eq!(feed.disconnected, suffix != vec![0; 21]);
        }
    }
}
