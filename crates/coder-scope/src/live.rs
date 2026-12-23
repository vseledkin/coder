//! One-way, in-process demonstration channel for the compiled-in Coder graph.
//!
//! Only the trusted local harness creates a pair. This is not an IPC grant.
//! The writer has no reader handle, and a bounded queue is its only output.

// Rust guideline compliant 2026-08-12

use coder_observe::{
    producer::Producer,
    stream::{Active, Change, Reader, State, Status},
};
use sigil_lang::Target;
use std::{
    collections::BTreeMap,
    sync::mpsc::{self, Receiver, SyncSender, TryRecvError},
};

/// Reviewed graph shared with the developer fixture, never a workspace lookup.
pub const SOURCE: &str = include_str!("../../../benchmarks/sigil/coder.sgl");
const REVIEWED: &str = "784672e17ee79902d5e4301810698b7fdc01a54714b2275c6db0aa1f7ef11e2c";
// Two turns allow 256 admitted visits, each with a start and a finish.
const QUEUE: usize = 512;
const BODY: usize = 65_536;
const BATCH: usize = 128;
const HISTORY: usize = 256;

#[derive(Debug)]
enum Update {
    Visit(Active),
    End,
}

/// The only handle retained by the demo host. An invalid or full feed stops
/// observation rather than accepting a suffix with an undetectable hole.
#[derive(Debug)]
pub struct Recorder {
    ids: BTreeMap<String, BTreeMap<String, u32>>,
    tx: Option<SyncSender<Update>>,
}

impl Recorder {
    /// Resolve local names before enqueueing. Never send source text or outputs.
    pub fn record(&mut self, agent: &str, site: &str, id: usize, phase: State) {
        let Some(tx) = &self.tx else { return };
        if !matches!(phase, State::Running | State::Returned | State::Failed) {
            self.tx = None;
            return;
        }
        let Some(&site) = self.ids.get(agent).and_then(|nodes| nodes.get(site)) else {
            self.tx = None;
            return;
        };
        let event = Active {
            id: id as u64,
            site,
            lane: 0,
            phase,
        };
        if tx.try_send(Update::Visit(event)).is_err() {
            self.tx = None;
        }
    }

    /// Close the fixture feed explicitly. An unannounced drop is incomplete.
    pub fn finish(mut self) {
        if let Some(tx) = self.tx.take() {
            // Dropping the sole sender after an explicit end distinguishes a
            // complete feed from a bridge failure, not success from failure.
            let _ = tx.try_send(Update::End);
        }
    }
}

/// Bounded display state. Only the consumer performs serialization or rendering.
#[derive(Debug)]
pub struct Feed {
    rx: Receiver<Update>,
    source: Producer,
    reader: Reader,
    names: Vec<String>,
    pub(crate) visits: BTreeMap<u64, Active>,
    pub(crate) paused: bool,
    pub(crate) ended: bool,
    pub(crate) incomplete: bool,
    pub(crate) page: Option<usize>,
}

/// Create one independent local pair with a fresh nonzero run alias.
///
/// Returns `None` for an incompatible compiled graph or invalid limits.
pub fn channel(run: u64, retention: usize) -> Option<(Recorder, Feed)> {
    use sha2::{Digest, Sha256};
    if Sha256::digest(SOURCE.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>()
        != REVIEWED
    {
        return None;
    }
    let program = sigil_lang::load(SOURCE).ok()?;
    let mut nodes = Vec::new();
    for (agent, def) in program.agents() {
        for (name, node) in &def.nodes {
            nodes.push((node.span.start, agent, name));
        }
    }
    nodes.sort_unstable();
    let mut names = Vec::new();
    let mut ids: BTreeMap<String, BTreeMap<String, u32>> = BTreeMap::new();
    for (_, agent, name) in nodes {
        names.push(format!("{agent}.{name}"));
        ids.entry(agent.clone())
            .or_default()
            .insert(name.clone(), names.len() as u32);
    }
    let mut edges = Vec::new();
    for (agent, def) in program.agents() {
        for edge in &def.edges {
            if let Target::Site(to) = &edge.target {
                edges.push([ids[agent][&edge.source.site], ids[agent][to]]);
            }
        }
    }
    let source = Producer::new(run, 1, (1..=names.len() as u32).collect(), edges, retention)?;
    let mut reader = Reader::new(run, 1, BODY, BATCH)?;
    if reader.receive(&source.snapshot(BODY)?) != Change::Replaced {
        return None;
    }
    let (tx, rx) = mpsc::sync_channel(QUEUE + 1);
    Some((
        Recorder { ids, tx: Some(tx) },
        Feed {
            rx,
            source,
            reader,
            names,
            visits: BTreeMap::new(),
            paused: false,
            ended: false,
            incomplete: false,
            page: None,
        },
    ))
}

impl Feed {
    pub(crate) fn name(&self, site: u32) -> &str {
        &self.names[site as usize - 1]
    }
    pub(crate) fn cursor(&self) -> u64 {
        self.reader.view().map_or(0, |v| v.through)
    }
    pub(crate) fn pending(&self) -> bool {
        !self.ended
            || !self.paused
                && self.cursor() < self.source.through()
                && self.reader.status() != Status::Disconnected
    }

    /// Collect a bounded prefix. Pausing stops display commits, not publication.
    pub fn poll(&mut self) {
        if !self.ended {
            for _ in 0..BATCH {
                match self.rx.try_recv() {
                    Ok(Update::End) => {
                        self.ended = true;
                        break;
                    }
                    Ok(Update::Visit(event)) if self.source.publish(event) => {}
                    Err(TryRecvError::Empty) => break,
                    _ => {
                        self.ended = true;
                        self.incomplete = true;
                        break;
                    }
                }
            }
        }
        if self.paused || self.reader.status() == Status::Disconnected {
            return;
        }
        if self.cursor() != self.source.through() && !self.commit() {
            self.reader.disconnect();
            self.incomplete = true;
            self.ended = true;
        }
        if self.ended
            && self.cursor() == self.source.through()
            && self.reader.view().is_some_and(|v| !v.active.is_empty())
        {
            self.incomplete = true;
        }
    }

    /// Inspect the last validated batch without consuming it or advancing a cursor.
    pub fn batch(&self) -> impl Iterator<Item = (u64, Active)> + '_ {
        self.reader.last_batch()
    }

    fn commit(&mut self) -> bool {
        let Some(frame) = self.source.read(self.cursor(), BATCH, BODY) else {
            return false;
        };
        match self.reader.receive(&frame) {
            Change::Applied => {
                for (_, event) in self.reader.last_batch() {
                    self.visits.insert(event.id, event);
                    if self.visits.len() > HISTORY {
                        self.visits.pop_first();
                        self.incomplete = true;
                    }
                }
            }
            Change::Gap => {
                self.incomplete = true;
                let Some(frame) = self.source.snapshot(BODY) else {
                    return false;
                };
                if self.reader.receive(&frame) != Change::Replaced {
                    return false;
                }
                self.visits
                    .clone_from(&self.reader.view().expect("committed snapshot").active);
                self.page = None;
            }
            _ => return false,
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::{State, channel};

    #[test]
    fn paused_reader_resyncs_from_a_gap_without_manufacturing_returns() {
        let (mut recorder, mut feed) = channel(7, 2).unwrap();
        recorder.record("Coder", "open", 1, State::Running);
        feed.poll();
        assert_eq!(feed.cursor(), 1);
        feed.paused = true;
        recorder.record("Coder", "open", 1, State::Returned);
        recorder.record("Coder", "turn", 2, State::Running);
        recorder.record("Coder", "turn", 2, State::Returned);
        recorder.record("Coder", "ask", 3, State::Running);
        feed.poll();
        assert_eq!(feed.source.through(), 5);
        assert_eq!(feed.cursor(), 1);
        assert_eq!(feed.visits[&1].phase, State::Running);
        feed.paused = false;
        feed.poll();
        assert_eq!(feed.cursor(), 5);
        assert!(feed.incomplete);
        assert_eq!(feed.visits.len(), 1);
        assert_eq!(feed.name(feed.visits[&3].site), "Coder.ask");
        recorder.record("Coder", "ask", 3, State::Failed);
        recorder.finish();
        feed.poll();
        assert_eq!(feed.visits[&3].phase, State::Failed);
        assert!(feed.incomplete && !feed.pending());
    }

    #[test]
    fn full_queue_terminates_observation_instead_of_sending_a_suffix() {
        let (mut recorder, mut feed) = channel(8, 512).unwrap();
        for id in 1..=4096 {
            recorder.record("Coder", "turn", id, State::Running);
            recorder.record("Coder", "turn", id, State::Returned);
        }
        assert!(recorder.tx.is_none());
        recorder.finish();
        for _ in 0..6 {
            feed.poll();
        }
        assert!(feed.incomplete && !feed.pending());
        assert_eq!(feed.cursor(), 513);
        assert_eq!(feed.visits.len(), 256);
        assert_eq!(feed.visits[&257].phase, State::Running);
    }

    #[test]
    fn unknown_site_drops_writer_without_exposing_names_or_any_following_update() {
        let (mut recorder, mut feed) = channel(9, 32).unwrap();
        recorder.record("Coder", "private-marker", 1, State::Running);
        recorder.record("Coder", "open", 2, State::Running);
        recorder.finish();
        feed.poll();
        assert!(feed.incomplete && !feed.pending());
        assert_eq!(feed.cursor(), 0);
        assert!(!format!("{feed:?}").contains("private-marker"));
    }

    #[test]
    fn unfinished_and_unauthorized_terminals_never_show_acceptance() {
        for terminal in [None, Some(State::Verified)] {
            let (mut recorder, mut feed) = channel(21, 8).unwrap();
            recorder.record("Coder", "ask", 1, State::Running);
            feed.poll();
            if let Some(phase) = terminal {
                recorder.record("Coder", "ask", 1, phase);
            }
            recorder.finish();
            feed.poll();
            assert!(feed.incomplete && !feed.pending());
            assert_eq!(feed.visits[&1].phase, State::Running);
        }
    }
}
