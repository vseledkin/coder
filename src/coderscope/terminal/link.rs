//! One opt-in observation per chat. Pairing and recovery never block dispatch.

// Rust guideline compliant 2026-08-12

use super::{Packet, Phase, UnixStream, Visit, no_hooks, pair_child};
use anyhow::{Result, ensure};
use scope_window::packet::{History, Stream};
use std::{
    io::Write,
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex, OnceLock, Weak,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    time::{Duration, Instant},
};

pub(super) struct Relay {
    pub socket: UnixStream,
    pub exited: mpsc::Receiver<()>,
}

struct Output {
    tx: mpsc::SyncSender<Packet>,
    alias: u64,
}

// The screen gets only a weak reference to this chat. Until explicit opt-in
// there is no worker, IPC, or event history, just the current dispatch stack.
#[derive(Default)]
pub(super) struct Link {
    active: Mutex<Vec<Packet>>,
    output: OnceLock<Output>,
    closed: Arc<AtomicBool>,
}

pub(crate) struct Request {
    link: Weak<Link>,
    cwd: PathBuf,
    bash: bool,
}

impl Link {
    pub(super) fn request(self: &Arc<Self>, cwd: &Path, bash: bool) -> Request {
        Request {
            link: Arc::downgrade(self),
            cwd: cwd.into(),
            bash,
        }
    }
    pub(super) fn closed(&self) -> bool {
        self.closed.load(Ordering::Acquire)
    }
    pub(super) fn close(&self) {
        self.closed.store(true, Ordering::Release);
    }
    pub(super) fn send(&self, packet: Packet) {
        if self.closed() {
            return;
        }
        // Only the dispatch thread updates the stack. The activation thread
        // takes it once, after installing the sender, before reading the queue.
        if self.output.get().is_none()
            && let Ok(mut stack) = self.active.try_lock()
            && self.output.get().is_none()
        {
            if let Packet::Visit(v, _) = packet {
                if v.phase == Phase::Running {
                    stack.push(packet);
                } else {
                    stack.pop();
                }
            }
            return;
        }
        if self
            .output
            .get()
            .is_none_or(|out| out.tx.try_send(packet).is_err())
        {
            self.close();
        }
    }

    pub(super) fn start(
        &self,
        alias: u64,
        relay: Relay,
        reconnect: impl Fn(u64) -> Result<Relay> + Send + 'static,
    ) -> Result<()> {
        let (tx, rx) = mpsc::sync_channel(512);
        ensure!(
            self.output.set(Output { tx, alias }).is_ok(),
            "Already observing this chat"
        );
        let prefix = std::mem::take(
            &mut *self
                .active
                .lock()
                .map_err(|_| anyhow::anyhow!("Missing Scope stack"))?,
        );
        let closed = self.closed.clone();
        std::thread::Builder::new()
            .name("scope-forward".into())
            .spawn(move || {
                let _ = forward(prefix, rx, relay, reconnect, &closed);
                closed.store(true, Ordering::Release);
            })?;
        Ok(())
    }
}

impl Request {
    pub(crate) fn open(&self, store: &crate::auth::Store) -> Result<()> {
        let link = self
            .link
            .upgrade()
            .ok_or_else(|| anyhow::anyhow!("Chat has ended"))?;
        ensure!(
            !link.closed() && no_hooks(store),
            "Live Scope unavailable for this chat"
        );
        if let Some(output) = link.output.get() {
            super::super::open(Some(&store.0))?;
            ui_println!("Live Scope · Live {:08x} · read-only", output.alias as u32);
            return Ok(());
        }
        let root = std::path::absolute(&store.0)?;
        let cwd = self.cwd.clone();
        let mut random = [0; 8];
        getrandom::fill(&mut random).map_err(|_| anyhow::anyhow!("Cannot allocate live alias"))?;
        let alias = u64::from_be_bytes(random).max(1);
        let pair = move |base: Option<u64>| {
            let (exe, home) = super::super::executable()?;
            pair_child(&cwd, alias, |path| {
                let mut cmd = super::super::viewer(&exe, &home, None);
                cmd.env("CODER_HOME", &root);
                if let Some(base) = base {
                    cmd.arg("--terminal-resume").arg(path).arg(base.to_string());
                } else {
                    cmd.arg("--terminal-view").arg(path);
                }
                cmd.spawn()
            })
            .map_err(|_| anyhow::anyhow!("Could not pair the Scope relay"))
        };
        let relay = pair(None)?;
        ensure!(!link.closed() && no_hooks(store), "Chat no longer eligible");
        link.start(alias, relay, move |base| pair(Some(base)))?;
        if self.bash {
            ui_println!(
                "Bash runs as you without a sandbox. Use only trusted workspaces with Scope."
            );
        }
        ui_println!(
            "Live Scope relay attached · Live {:08x} · read-only",
            alias as u32
        );
        Ok(())
    }
}

// A late attachment can start inside a child. Assign consecutive observation
// IDs to the open stack and future visits, without exposing earlier dispatch.
#[derive(Default)]
struct Numbers {
    high: u64,
    stack: Vec<(u64, u64)>,
}
impl Numbers {
    fn map(&mut self, packet: Packet) -> Option<Packet> {
        let Packet::Visit(mut v, time) = packet else {
            return Some(packet);
        };
        let id = if v.phase == Phase::Running {
            self.high = self.high.checked_add(1)?;
            self.stack.push((v.id, self.high));
            self.high
        } else {
            let (original, assigned) = self.stack.pop()?;
            if original != v.id {
                return None;
            }
            assigned
        };
        if v.frame != 0 {
            let &(parent, assigned) = self.stack.first()?;
            if parent != v.frame {
                return None;
            }
            v.frame = assigned;
        }
        Some(Packet::Visit(Visit { id, ..v }, time))
    }
}

fn send(relay: &mut Relay, packet: Packet) -> Result<()> {
    relay.socket.write_all(
        &packet
            .encode()
            .ok_or_else(|| anyhow::anyhow!("Invalid Scope packet"))?,
    )?;
    Ok(())
}

fn forward(
    prefix: Vec<Packet>,
    rx: mpsc::Receiver<Packet>,
    relay: Relay,
    reconnect: impl Fn(u64) -> Result<Relay>,
    closed: &AtomicBool,
) -> Result<()> {
    let mut history = History::default();
    let mut validator = Stream::default();
    let mut numbers = Numbers::default();
    let mut prefix = prefix.into_iter();
    let mut output = Some(relay);
    let mut retry = Instant::now();
    loop {
        let next = prefix
            .next()
            .map_or_else(|| rx.recv_timeout(Duration::from_millis(350)), Ok);
        if next.is_err() && closed.load(Ordering::Acquire) {
            return Ok(());
        }
        if matches!(next, Err(mpsc::RecvTimeoutError::Disconnected)) {
            return Ok(());
        }
        if output.as_ref().is_some_and(|r| r.exited.try_recv().is_ok()) {
            output = None;
        }
        if let Ok(packet) = next {
            let packet = numbers
                .map(packet)
                .ok_or_else(|| anyhow::anyhow!("Invalid Scope packet"))?;
            ensure!(validator.accept(packet), "Invalid Scope packet");
            history.push(packet)?;
            if output.as_mut().is_some_and(|r| send(r, packet).is_err()) {
                output = None;
            }
            if packet == Packet::End {
                return Ok(());
            }
        }
        if output.is_none() && Instant::now() >= retry {
            // A queued packet can outlive the chat that authorized this link.
            if closed.load(Ordering::Acquire) {
                return Ok(());
            }
            if let Ok(mut relay) = reconnect(history.base())
                // Pairing can block. Recheck before releasing the retained history.
                && !closed.load(Ordering::Acquire)
                && history
                    .records()
                    .all(|packet| send(&mut relay, packet).is_ok())
            {
                output = Some(relay);
            }
            retry = Instant::now() + Duration::from_secs(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{cell::Cell, io::Read};

    // Queue work before the forwarder runs. Exit and close are synchronized
    // explicitly: no timing, actual desktop, process IDs or real sessions.
    #[test]
    fn reconnect_cut() {
        let mut rows = Vec::new();
        for cut in 0..=2_u64 {
            let link = Link::default();
            let (tx, rx) = mpsc::sync_channel(2);
            let packet = Packet::Totals(Default::default());
            tx.send(packet).unwrap();
            tx.send(Packet::End).unwrap();
            drop(tx);
            let (socket, _reader) = UnixStream::pair().unwrap();
            let (exit, exited) = mpsc::channel();
            exit.send(()).unwrap();
            let (replacement, mut reader) = UnixStream::pair().unwrap();
            let replacement = Cell::new(Some(replacement));
            let attempts = Cell::new(0_u64);
            if cut == 1 {
                link.close();
            }
            forward(
                Vec::new(),
                rx,
                Relay { socket, exited },
                |base| {
                    assert_eq!(base, 0);
                    attempts.set(attempts.get() + 1);
                    if cut == 2 {
                        link.close();
                    }
                    Ok(Relay {
                        socket: replacement.take().expect("unexpected second pairing"),
                        exited: mpsc::channel().1,
                    })
                },
                &link.closed,
            )
            .unwrap();
            drop(replacement);
            let mut bytes = Vec::new();
            reader.read_to_end(&mut bytes).unwrap();
            let (records, rest) = bytes.as_chunks::<64>();
            assert!(rest.is_empty());
            let packets: Vec<_> = records
                .iter()
                .map(|&b| Packet::decode(b).unwrap())
                .collect();
            rows.push([
                cut,
                u64::from(link.closed()),
                attempts.get(),
                packets.len() as u64,
                u64::from(packets.first() == Some(&packet)),
                u64::from(packets.last() == Some(&Packet::End)),
            ]);
            if cut == 0 {
                assert_eq!(packets, [packet, Packet::End]);
            } else {
                assert!(
                    packets.is_empty(),
                    "closed chat replayed queued bytes at cut {cut}"
                );
            }
            assert_eq!(attempts.get(), u64::from(cut != 1));
        }
        crate::receipts::observe("scopeRevoke.json", &rows);
    }
}
