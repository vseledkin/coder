//! Authenticate structural feeds outside the UI thread and enforce bounded queues.

// Rust guideline compliant 2026-08-12

use super::{Active, Feed, REVIEWED, State, SyncSender, Update, channel};
use scope_window::{
    Lease,
    dispatch::Phase,
    hub::Address,
    packet::{Packet, Stream},
};
use std::{
    io::{self, Read},
    path::Path,
    sync::mpsc,
    thread,
};

pub(crate) struct Incoming {
    stream: std::os::unix::net::UnixStream,
    pub(crate) alias: u64,
    base: u64,
}
impl Incoming {
    pub(crate) fn start(self) -> Option<Feed> {
        let (recorder, mut feed) = channel(self.alias, 1024)?;
        let tx = recorder.tx?;
        thread::Builder::new()
            .name("terminal-feed".into())
            .spawn(move || receive(self.stream, tx, self.base))
            .ok()?;
        feed.alias = Some(self.alias);
        feed.incomplete = self.base != 0;
        Some(feed)
    }
}

pub(crate) fn listen(home: &Path, lease: &Lease) -> io::Result<mpsc::Receiver<Incoming>> {
    let address = Address::new(home)?;
    let listener = address.listen(lease)?;
    let (tx, rx) = mpsc::sync_channel(8);
    // This listener lives only in the standalone viewer, for its one lease.
    thread::Builder::new()
        .name("scope-hub".into())
        .spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { break };
                if let Ok((alias, base)) = address.admit(&mut stream, REVIEWED)
                    && matches!(
                        tx.try_send(Incoming {
                            stream,
                            alias,
                            base
                        }),
                        Err(mpsc::TrySendError::Disconnected(_))
                    )
                {
                    break;
                }
            }
        })?;
    Ok(rx)
}

fn receive(mut stream: impl Read, tx: SyncSender<Update>, base: u64) {
    let mut validator = Stream::after(base);
    let mut bytes = [0; 64];
    while stream.read_exact(&mut bytes).is_ok() {
        let Some(packet) = Packet::decode(bytes).filter(|m| validator.accept(*m)) else {
            return;
        };
        let update = match packet {
            Packet::End => {
                let _ = tx.send(Update::End);
                return;
            }
            Packet::Totals(t) => Update::Totals(t),
            Packet::Visit(visit, time) => {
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
                Update::Visit(event, Some(visit.frame), Some(time))
            }
        };
        if tx.send(update).is_err() {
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
        use Phase::{Returned, Running};
        for (site, id, frame, phase) in [
            (7, 1, 0, Running),
            (32, 2, 1, Running),
            (32, 2, 1, Returned),
            (7, 1, 0, Returned),
            (8, 3, 0, Running),
            (8, 3, 0, Returned),
        ] {
            bytes.extend(
                Packet::Visit(
                    Visit {
                        site,
                        id,
                        frame,
                        phase,
                    },
                    bytes.len() as u64,
                )
                .encode()
                .unwrap(),
            );
        }
        for suffix in [vec![], vec![0; 63], vec![4; 64], vec![0; 64]] {
            let (r, mut feed) = channel(1, 32).unwrap();
            receive(bytes.as_slice().chain(suffix.as_slice()), r.tx.unwrap(), 0);
            feed.poll();
            assert_eq!(feed.incoming(2), Some(Link::Call(1)));
            assert_eq!(feed.incoming(3), Some(Link::Control(1)));
            assert_eq!(feed.duration(1), Some(192));
            assert_eq!(feed.cursor(), 6);
            assert!(feed.ended);
            assert_eq!(feed.disconnected, suffix != vec![0; 64]);
        }
    }
}

#[test]
fn pause_commits_totals_and_iteration_timing_with_their_events() {
    use scope_window::{dispatch::Visit, packet::Totals};
    let (r, mut feed) = channel(10, 10).unwrap();
    feed.paused = true;
    let visit = Visit {
        site: 3,
        id: 1,
        frame: 0,
        phase: Phase::Running,
    };
    let totals = Totals {
        calls: 1,
        input: Some(42),
        output: Some(2),
        cached: Some(0),
        written: None,
        usd: Some(0.125),
        plan: true,
    };
    let trace = [
        Packet::Visit(visit, 100),
        Packet::Visit(
            Visit {
                phase: Phase::Returned,
                ..visit
            },
            204,
        ),
        Packet::Totals(totals),
        Packet::End,
    ];
    let bytes = trace.map(|p| p.encode().unwrap()).concat();
    receive(bytes.as_slice(), r.tx.unwrap(), 0);
    feed.poll();
    assert_eq!(
        (feed.iterations, feed.duration(1), feed.totals),
        (0, None, None)
    );
    feed.paused = false;
    feed.poll();
    assert_eq!(
        (feed.iterations, feed.duration(1), feed.totals),
        (1, Some(104), Some(totals))
    );
    assert!(
        feed.summary()
            .contains("0 cache read · ? written · $0.125000 at API prices")
    );
}
