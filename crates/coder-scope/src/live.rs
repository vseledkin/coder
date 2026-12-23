//! Bounded structural feeds for a local demonstration or a dedicated terminal.

// Rust guideline compliant 2026-08-12

mod relay;
mod terminal;
pub use relay::{restore, run as relay};
use scope_window::packet::Totals;
pub(crate) use terminal::{Inbox, Incoming, listen};

use coder_observe::{
    producer::Producer,
    stream::{Active, Change, Reader, State, Status},
};
use sigil_lang::Target;
use std::{
    collections::{BTreeMap, BTreeSet},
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
    Visit(Active, Option<u64>, Option<u64>),
    Totals(Totals),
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
        self.send(agent, site, id, None, phase);
    }

    /// Record the synchronous interpreter frame, not an event sequence number.
    /// The local frame alias never enters an observation protocol v1 frame.
    pub fn dispatch(&mut self, agent: &str, site: &str, id: usize, frame: usize, phase: State) {
        self.send(agent, site, id, Some(frame as u64), phase);
    }

    fn send(&mut self, agent: &str, site: &str, id: usize, frame: Option<u64>, phase: State) {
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
        if tx.try_send(Update::Visit(event, frame, None)).is_err() {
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

/// An observed edge in the reviewed synchronous graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Link {
    /// The graph routed from a returned visit in this exact frame.
    Control(u64),
    /// A composite invoked its child's start site.
    Call(u64),
}

#[derive(Debug, Default)]
struct Topology {
    routes: BTreeSet<[u32; 2]>,
    calls: BTreeSet<[u32; 2]>,
    // The local sidecar is keyed by one-use activation ID. Consume it only
    // after the reader has accepted the complete matching start batch.
    staged: BTreeMap<u64, u64>,
    last: BTreeMap<u64, u64>,
    incoming: BTreeMap<u64, Link>,
}

impl Topology {
    fn admit(&mut self, v: Active, committed: &BTreeMap<u64, Active>) {
        let Some(frame) = self.staged.remove(&v.id) else {
            // An unframed event breaks continuity. Do not bridge across it.
            self.last.clear();
            return;
        };
        // Only Coder can call CompactContext in the reviewed graph. A
        // snapshot alone does not establish the current call stack.
        if frame != 0
            && (self.last.get(&0) != Some(&frame)
                || !committed
                    .get(&frame)
                    .is_some_and(|v| v.phase == State::Running))
        {
            self.last.remove(&frame);
            return;
        }
        let link = if let Some(previous) = self.last.insert(frame, v.id) {
            committed
                .get(&previous)
                .filter(|p| p.phase == State::Returned && self.routes.contains(&[p.site, v.site]))
                .map(|_| Link::Control(previous))
        } else {
            committed
                .get(&frame)
                .filter(|p| p.phase == State::Running && self.calls.contains(&[p.site, v.site]))
                .map(|_| Link::Call(frame))
        };
        if let Some(link) = link {
            self.incoming.insert(v.id, link);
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
    pub(crate) alias: Option<u64>,
    pub(crate) totals: Option<Totals>,
    pending_totals: Option<(u64, Totals)>,
    pub(crate) iterations: u64,
    staged_time: BTreeMap<u64, u64>,
    timing: BTreeMap<u64, (u64, Option<u64>)>,

    // Absolute dispatch offset of the first packet in this retained stream.
    offset: u64,
    pub(crate) retry_since: Option<std::time::Instant>,
    pub(crate) disconnected: bool,
    pub(crate) paused: bool,
    pub(crate) ended: bool,
    pub(crate) incomplete: bool,
    topology: Topology,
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
    let mut topology = Topology {
        routes: edges.iter().copied().collect(),
        ..Topology::default()
    };
    for (agent, def) in program.agents() {
        for (name, node) in &def.nodes {
            if let Some(child) = program.agents().get(&node.kind) {
                topology
                    .calls
                    .insert([ids[agent][name], ids[&node.kind][&child.start]]);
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
            alias: None,
            totals: None,
            pending_totals: None,
            iterations: 0,
            staged_time: BTreeMap::new(),
            timing: BTreeMap::new(),

            offset: 0,
            retry_since: None,
            disconnected: false,
            paused: false,
            ended: false,
            incomplete: false,
            topology,
        },
    ))
}

impl Feed {
    pub(crate) fn label(&self) -> String {
        format!("Live {:08x}", self.alias.unwrap_or_default() as u32)
    }
    // The nested child is current until it exits, then its caller is current
    // again. A retained running entry is not proof of liveness after EOF.
    pub(crate) fn active(&self) -> Option<&Active> {
        if self.paused || self.ended || self.disconnected {
            return None;
        }
        self.visits
            .values()
            .rev()
            .find(|v| v.phase == State::Running)
    }
    pub(crate) fn reconnecting(&self) -> bool {
        // Give the relay several automatic retries before offering manual repair.
        self.retry_since.is_some_and(|t| t.elapsed().as_secs() < 4)
    }
    pub(crate) fn status(&self) -> &'static str {
        if self.reconnecting() {
            "Reconnecting…"
        } else if self.disconnected {
            "Disconnected"
        } else if self.ended {
            "Closed"
        } else if self.paused {
            "Paused view"
        } else if self.active().is_some() {
            "Running"
        } else if self
            .visits
            .values()
            .next_back()
            .is_some_and(|v| v.phase == State::Failed)
        {
            "Dispatch failed"
        } else {
            "Connected"
        }
    }
    pub(crate) fn summary(&self) -> String {
        let Some(t) = self.totals else {
            return "Session totals · waiting for a settled turn".to_string();
        };
        let count = |n: Option<u64>| n.map_or_else(|| "?".to_owned(), |n| n.to_string());
        let price = t.usd.map_or_else(
            || "Cost unknown".to_owned(),
            |amount| format!("${amount:.6}{}", if t.plan { " at API prices" } else { "" }),
        );
        format!(
            "Session · {} {} · {} in · {} out · {} cache read · {} written · {price}",
            t.calls,
            if t.calls == 1 { "call" } else { "calls" },
            count(t.input),
            count(t.output),
            count(t.cached),
            count(t.written)
        )
    }
    pub(crate) fn name(&self, site: u32) -> &str {
        &self.names[site as usize - 1]
    }
    pub(crate) fn duration(&self, id: u64) -> Option<u64> {
        if self.visits.get(&id)?.phase == State::Running {
            return None;
        }
        let (start, end) = *self.timing.get(&id)?;
        end?.checked_sub(start)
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
                    Ok(Update::Totals(t)) => {
                        self.pending_totals = Some((self.source.through(), t));
                    }
                    Ok(Update::Visit(event, frame, micros)) if self.source.publish(event) => {
                        if let Some(t) = micros {
                            self.staged_time.insert(self.source.through(), t);
                            if self.staged_time.len() > 1024 {
                                self.staged_time.pop_first();
                            }
                        }
                        if event.phase == State::Running
                            && let Some(frame) = frame
                        {
                            self.topology.staged.insert(event.id, frame);
                            if self.topology.staged.len() > HISTORY {
                                self.topology.staged.pop_first();
                            }
                        }
                    }
                    Err(TryRecvError::Empty) => break,
                    _ => {
                        self.ended = true;
                        self.disconnected = true;
                        if self.alias.is_some() {
                            self.retry_since = Some(std::time::Instant::now());
                        } else {
                            self.incomplete = true;
                        }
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
            self.disconnected = true;
            self.incomplete = true;
            self.ended = true;
        }
        if let Some((through, t)) = self.pending_totals
            && self.cursor() >= through
        {
            self.totals = Some(t);
            self.pending_totals = None;
        }
        if self.ended
            && !self.disconnected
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

    /// Return the observed predecessor of a committed visit, if retained.
    pub fn incoming(&self, id: u64) -> Option<Link> {
        self.topology
            .incoming
            .get(&id)
            .copied()
            .filter(|link| match link {
                Link::Control(from) | Link::Call(from) => self.visits.contains_key(from),
            })
    }

    fn commit(&mut self) -> bool {
        let Some(frame) = self.source.read(self.cursor(), BATCH, BODY) else {
            return false;
        };
        match self.reader.receive(&frame) {
            Change::Applied => {
                for (seq, event) in self.reader.last_batch() {
                    if let Some(t) = self.staged_time.remove(&seq) {
                        if event.phase == State::Running {
                            self.timing.insert(event.id, (t, None));
                        } else if let Some(entry) = self.timing.get_mut(&event.id) {
                            entry.1 = Some(t);
                        }
                    }
                    // BeginTurn may exit exhausted. PrepareEdit is admitted once
                    // per actual outer iteration, independent of physical sends.
                    if event.phase == State::Running
                        && self.names[event.site as usize - 1] == "Coder.edit"
                    {
                        self.iterations += 1;
                    }
                    if event.phase == State::Running {
                        self.topology.admit(event, &self.visits);
                    } else {
                        // This composite can no longer admit children.
                        self.topology.last.remove(&event.id);
                    }
                    self.visits.insert(event.id, event);
                    if self.visits.len() > HISTORY {
                        if let Some((old, _)) = self.visits.pop_first() {
                            self.timing.remove(&old);
                            self.topology.incoming.remove(&old);
                            self.topology.last.remove(&old);
                        }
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
                self.timing.clear();
                self.staged_time.clear();
                self.topology.staged.clear();
                self.topology.incoming.clear();
                self.topology.last.clear();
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
    #[test]
    fn calls_branch_and_continuations_resume_the_caller_across_polls() {
        use super::Link;
        let (mut writer, mut feed) = channel(60, 32).unwrap();
        writer.dispatch("Coder", "gate", 1, 0, State::Running);
        writer.dispatch("Coder", "gate", 1, 0, State::Returned);
        writer.dispatch("Coder", "auto", 2, 0, State::Running);
        feed.poll();
        assert_eq!(feed.incoming(2), Some(Link::Control(1)));
        let before = crate::diagram::layout(&feed);
        feed.paused = true;
        writer.dispatch("CompactContext", "measure", 3, 2, State::Running);
        feed.poll();
        assert_eq!(feed.incoming(3), None);
        feed.paused = false;
        feed.poll();
        assert_eq!(feed.incoming(3), Some(Link::Call(2)));
        writer.dispatch("CompactContext", "measure", 3, 2, State::Returned);
        writer.dispatch("Coder", "auto", 2, 0, State::Returned);
        writer.dispatch("Coder", "recheck", 4, 0, State::Running);
        feed.poll();
        assert_eq!(feed.incoming(4), Some(Link::Control(2)));
        let now = crate::diagram::layout(&feed);
        for (id, pos) in before {
            assert_eq!(now[&id], pos);
        }
        assert_eq!(now[&3].x, now[&2].x);
        assert!(now[&3].y > now[&2].y);
        assert_eq!(now[&4].y, now[&2].y);
        for (id, p) in &now {
            for q in now.range(..id).map(|(_, p)| p) {
                assert!((p.x - q.x).abs() >= 220. || (p.y - q.y).abs() >= 70.);
            }
        }
    }

    #[test]
    fn a_gap_clears_links_even_when_a_composite_is_still_running() {
        let (mut writer, mut feed) = channel(61, 1).unwrap();
        writer.dispatch("Coder", "gate", 1, 0, State::Running);
        feed.poll();
        writer.dispatch("Coder", "gate", 1, 0, State::Returned);
        feed.poll();
        writer.dispatch("Coder", "auto", 2, 0, State::Running);
        feed.poll();
        assert!(feed.incoming(2).is_some());
        writer.dispatch("CompactContext", "measure", 3, 2, State::Running);
        writer.dispatch("CompactContext", "measure", 3, 2, State::Returned);
        feed.poll();
        assert!(feed.incomplete);
        assert_eq!(feed.visits.len(), 1);
        assert_eq!(feed.incoming(2), None);
        writer.dispatch("CompactContext", "measure", 4, 2, State::Running);
        feed.poll();
        assert_eq!(feed.incoming(4), None);
    }

    #[test]
    fn neither_visit_order_nor_unchecked_frame_ids_create_arrows() {
        for (src, dest, frame, terminal) in [
            ("open", "ask", 0, State::Returned),
            ("open", "turn", 0, State::Failed),
            ("open", "turn", 98, State::Returned),
        ] {
            let (mut writer, mut feed) = channel(62, 32).unwrap();
            writer.dispatch("Coder", src, 1, 0, State::Running);
            writer.dispatch("Coder", src, 1, 0, terminal);
            writer.dispatch("Coder", dest, 2, frame, State::Running);
            feed.poll();
            assert_eq!(feed.incoming(2), None);
        }
        let (mut writer, mut feed) = channel(63, 32).unwrap();
        writer.record("Coder", "open", 1, State::Running);
        writer.record("Coder", "open", 1, State::Returned);
        writer.record("Coder", "turn", 2, State::Running);
        feed.poll();
        assert_eq!(feed.incoming(2), None);
    }
}
