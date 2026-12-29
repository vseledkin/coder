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
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread,
};

pub(crate) struct Incoming {
    stream: std::os::unix::net::UnixStream,
    pub(crate) alias: u64,
    base: u64,
}
impl Incoming {
    pub(crate) fn start(self) -> Option<Feed> {
        let (_, mut feed) = channel(self.alias, 1024)?;
        feed.alias = Some(self.alias);
        self.resume(&mut feed)?;
        Some(feed)
    }

    pub(crate) fn resume(self, feed: &mut Feed) -> Option<()> {
        // Each omitted root group is balanced, including every nested child:
        // exactly two dispatch records per allocated ID. Totals do not count.
        let offset = self.base.checked_mul(2)?;
        let through = feed.offset.checked_add(feed.source.through())?;
        let skip = through.saturating_sub(offset);
        let (tx, rx) = mpsc::sync_channel(super::QUEUE + 1);
        thread::Builder::new()
            .name("terminal-feed".into())
            .spawn(move || receive(self.stream, tx, self.base, skip))
            .ok()?;
        if offset > through {
            // The relay evicted the missing range. Never join edges over it.
            let (_, mut fresh) = channel(self.alias, 1024)?;
            fresh.alias = Some(self.alias);
            fresh.incomplete = true;
            fresh.paused = feed.paused;
            fresh.offset = offset;
            *feed = fresh;
        }
        feed.rx = rx;
        feed.ended = false;
        feed.disconnected = false;
        feed.retry_since = None;
        Some(())
    }
}

pub(crate) struct Inbox {
    pub(crate) rx: mpsc::Receiver<Incoming>,
    stop: Arc<AtomicBool>,
}
impl Drop for Inbox {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
    }
}

pub(crate) fn listen(home: &Path, lease: &Lease) -> io::Result<Inbox> {
    let address = Address::new(home)?;
    let listener = address.listen(lease)?;
    listener.set_nonblocking(true)?;
    let (tx, rx) = mpsc::sync_channel(8);
    let inbox = Inbox {
        rx,
        stop: Arc::default(),
    };
    let stop = Arc::clone(&inbox.stop);
    // This listener lives only in the standalone viewer, for its one lease.
    thread::Builder::new()
        .name("scope-hub".into())
        .spawn(move || {
            while !stop.load(Ordering::Relaxed) {
                let mut stream = match listener.accept() {
                    Ok((stream, _)) => stream,
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(std::time::Duration::from_millis(80));
                        continue;
                    }
                    Err(_) => break,
                };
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
    Ok(inbox)
}

fn receive(mut stream: impl Read, tx: SyncSender<Update>, base: u64, mut skip: u64) {
    let mut validator = Stream::after(base);
    let mut bytes = [0; 64];
    while stream.read_exact(&mut bytes).is_ok() {
        let Some(packet) = Packet::decode(bytes).filter(|m| validator.accept(*m)) else {
            return;
        };
        // Validate the entire replay, including the overlap, but never apply
        // an old snapshot or count the same iteration twice.
        if skip > 0 {
            match packet {
                Packet::Visit(..) => skip -= 1,
                Packet::Totals(_) => (),
                Packet::End => return,
            }
            continue;
        }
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
            receive(
                bytes.as_slice().chain(suffix.as_slice()),
                r.tx.unwrap(),
                0,
                0,
            );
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
    receive(bytes.as_slice(), r.tx.unwrap(), 0, 0);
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

#[test]
fn reconnect_skips_replayed_visits_without_resetting_the_desktop() {
    use scope_window::dispatch::Visit;
    use std::{
        io::Write,
        os::unix::net::UnixStream,
        time::{Duration, Instant},
    };
    let (_other_writer, mut other) = channel(12, 1024).unwrap();
    other.alias = Some(12);
    let mut desktop = crate::Desktop::new(vec![other]);
    let attach = |desktop: &mut crate::Desktop, base| {
        let (stream, writer) = UnixStream::pair().unwrap();
        desktop.connect(Incoming {
            stream,
            alias: 13,
            base,
        });
        writer
    };
    let packet = |site, id, phase, time| {
        Packet::Visit(
            Visit {
                site,
                id,
                frame: 0,
                phase,
            },
            time,
        )
        .encode()
        .unwrap()
    };
    let start = packet(3, 1, Phase::Running, 10);
    let first = [
        start,
        packet(3, 1, Phase::Returned, 20),
        packet(1, 2, Phase::Running, 30),
    ]
    .concat();
    let mut rows = vec![];
    let mut observe = |desktop: &mut crate::Desktop, cursor, lost| {
        let limit = Instant::now() + Duration::from_secs(3);
        let feed = desktop.runs[1].feed.as_mut().unwrap();
        loop {
            feed.poll();
            if feed.cursor() == cursor && feed.disconnected == lost {
                break;
            }
            assert!(Instant::now() < limit, "missing update");
            thread::sleep(Duration::from_millis(2));
        }
        rows.push([
            feed.cursor(),
            feed.iterations,
            feed.active().map_or(0, |v| v.id),
            u64::from(feed.reconnecting()),
            u64::from(feed.incomplete),
        ]);
    };
    let mut writer = attach(&mut desktop, 0);
    writer.write_all(&first).unwrap();
    observe(&mut desktop, 3, false);
    desktop.runs[1].selected = "Coder.edit".into();
    desktop.current = 0;
    drop(writer);
    observe(&mut desktop, 3, true);
    let mut writer = attach(&mut desktop, 0);
    writer.write_all(&first).unwrap();
    writer
        .write_all(&packet(1, 2, Phase::Returned, 40))
        .unwrap();
    writer.write_all(&packet(3, 3, Phase::Running, 50)).unwrap();
    observe(&mut desktop, 5, false);
    assert_eq!(desktop.runs[1].feed.as_ref().unwrap().duration(2), Some(10));
    assert_eq!(desktop.runs[1].selected, "Coder.edit");
    assert_eq!(desktop.current, 0);
    drop(writer);
    observe(&mut desktop, 5, true);
    let mut writer = attach(&mut desktop, 1);
    writer.write_all(&first[128..]).unwrap();
    writer
        .write_all(&packet(1, 2, Phase::Returned, 40))
        .unwrap();
    writer.write_all(&packet(3, 3, Phase::Running, 50)).unwrap();
    writer
        .write_all(&packet(3, 3, Phase::Returned, 60))
        .unwrap();
    observe(&mut desktop, 6, false);
    assert_eq!(desktop.runs.len(), 2);
    if let Some(dir) = std::env::var_os("SCOPE_TEST_RECEIPTS") {
        let file = std::fs::File::create_new(Path::new(&dir).join("scopeResume.json")).unwrap();
        serde_json::to_writer(file, &rows).unwrap();
    }
}

// Deliver already paired sockets to the normal desktop inbox without opening a hub.
#[cfg(test)]
impl Inbox {
    pub(crate) fn selection_pairs() -> (Self, impl Fn(u64, u64) -> std::os::unix::net::UnixStream) {
        use std::os::unix::net::UnixStream;
        let (tx, rx) = mpsc::channel();
        let inbox = Self {
            rx,
            stop: Arc::default(),
        };
        (inbox, move |alias, base| {
            let (stream, writer) = UnixStream::pair().unwrap();
            writer
                .set_write_timeout(Some(std::time::Duration::from_secs(3)))
                .unwrap();
            tx.send(Incoming {
                stream,
                alias,
                base,
            })
            .unwrap();
            writer
        })
    }
}

#[cfg(test)]
use std::os::unix::net::UnixStream;

// Stage the actual hub's queued Incoming, not a fabricated alias or Update.
// A ready handshake alone does not guarantee the listener's try_send succeeded.
#[cfg(test)]
impl Inbox {
    pub(crate) fn staged(
        self,
        address: Address,
    ) -> (Self, impl Fn(u64) -> (UnixStream, UnixStream)) {
        let (tx, rx) = mpsc::sync_channel(1);
        let gate = Self {
            rx,
            stop: Arc::default(),
        };
        (gate, move |alias| {
            let timeout = std::time::Duration::from_secs(5);
            let writer = address.send_to(REVIEWED, alias, 0).unwrap();
            let incoming = self.rx.recv_timeout(timeout).unwrap();
            assert_eq!((incoming.alias, incoming.base), (alias, 0));
            let witness = incoming.stream.try_clone().unwrap();
            assert!(tx.try_send(incoming).is_ok());
            (writer, witness)
        })
    }
}

#[cfg(test)]
impl Feed {
    // Wait for the only worker sender to vanish, without polling the feed.
    pub(crate) fn wait_for_idle_loss(&self, writer: UnixStream) {
        assert!(matches!(self.rx.try_recv(), Err(mpsc::TryRecvError::Empty)));
        drop(writer);
        assert!(matches!(
            self.rx.recv_timeout(std::time::Duration::from_secs(5)),
            Err(mpsc::RecvTimeoutError::Disconnected)
        ));
        assert!(!self.ended && !self.disconnected && self.retry_since.is_none());
    }

    pub(crate) fn published_visits(&self) -> u64 {
        self.source.through()
    }
}
