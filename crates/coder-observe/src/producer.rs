//! In-memory Scope v1 publication and framed responses for independent readers.
//! Only structural aliases and phases enter the ring. Authentication, negotiation,
//! and transport are outside this module.

// Rust guideline compliant 2026-08-12

use crate::stream::{Active, State};
use serde::Serialize;
use std::collections::{BTreeMap, VecDeque};
use std::io::{self, Write};

/// One immutable run graph, its current activations, and a bounded event suffix.
#[derive(Debug)]
pub struct Producer {
    run: u64,
    revision: u64,
    sites: Box<[u32]>,
    edges: Box<[[u32; 2]]>,
    active: BTreeMap<u64, Active>,
    max_id: u64,
    through: u64,
    capacity: usize,
    ring: VecDeque<Event>,
}

#[derive(Debug, Serialize)]
struct Event {
    seq: u64,
    #[serde(flatten)]
    entry: Active,
}

#[derive(Serialize)]
struct Response<'a> {
    v: u8,
    run: u64,
    revision: u64,
    #[serde(flatten)]
    body: Body<'a>,
}

#[derive(Serialize)]
#[serde(tag = "op")]
enum Body<'a> {
    #[serde(rename = "snapshot")]
    Snapshot {
        through: u64,
        max_id: u64,
        sites: &'a [u32],
        edges: &'a [[u32; 2]],
        active: Vec<&'a Active>,
        history_lost: bool,
    },
    #[serde(rename = "events.read")]
    Events {
        after: u64,
        next: u64,
        events: &'a [&'a Event],
    },
    #[serde(rename = "gap")]
    Gap { after: u64, through: u64 },
}

impl Producer {
    /// Creates an empty stream with room for 1 to 65,536 events.
    ///
    /// Returns `None` for an invalid identity, graph, or capacity.
    pub fn new(
        run: u64,
        revision: u64,
        mut sites: Vec<u32>,
        mut edges: Vec<[u32; 2]>,
        capacity: usize,
    ) -> Option<Self> {
        if run == 0
            || revision == 0
            || !(1..=65_536).contains(&capacity)
            || !(1..=10_000).contains(&sites.len())
            || edges.len() > 40_000
        {
            return None;
        }
        sites.sort_unstable();
        if sites[0] == 0
            || sites.windows(2).any(|pair| pair[0] == pair[1])
            || edges
                .iter()
                .flatten()
                .any(|site| sites.binary_search(site).is_err())
        {
            return None;
        }
        edges.sort_unstable();
        Some(Self {
            run,
            revision,
            sites: sites.into_boxed_slice(),
            edges: edges.into_boxed_slice(),
            active: BTreeMap::new(),
            max_id: 0,
            through: 0,
            capacity,
            ring: VecDeque::with_capacity(capacity),
        })
    }

    /// Returns the last published sequence, initially zero.
    pub fn through(&self) -> u64 {
        self.through
    }

    /// Publishes one transition into both the active projection and the ring.
    ///
    /// Returns `false` without mutation for invalid transitions or exhausted counters.
    #[must_use]
    pub fn publish(&mut self, entry: Active) -> bool {
        let Some(seq) = self.through.checked_add(1) else {
            return false;
        };
        if let Some(old) = self.active.get(&entry.id) {
            if old.site != entry.site || old.lane != entry.lane || old.phase == entry.phase {
                return false;
            }
        } else {
            if entry.id <= self.max_id
                || entry.phase != State::Running
                || entry.lane >= 128
                || self.sites.binary_search(&entry.site).is_err()
                || self.active.len() >= 4096
            {
                return false;
            }
            self.max_id = entry.id;
        }

        match entry.phase {
            State::Running | State::Waiting => {
                self.active.insert(entry.id, entry);
            }
            _ => {
                self.active.remove(&entry.id);
            }
        }
        if self.ring.len() == self.capacity {
            self.ring.pop_front();
        }
        self.ring.push_back(Event { seq, entry });
        self.through = seq;
        true
    }

    // Each successful publish appends exactly one event. The number evicted
    // is also the oldest exclusive cursor still served without a gap.
    fn evicted(&self) -> u64 {
        self.through - self.ring.len() as u64
    }

    /// Frames the complete projection at the current publication boundary.
    ///
    /// Returns `None` if the negotiated body limit is invalid or insufficient.
    pub fn snapshot(&self, max_bytes: usize) -> Option<Vec<u8>> {
        self.frame(
            Body::Snapshot {
                through: self.through,
                max_id: self.max_id,
                sites: &self.sites,
                edges: &self.edges,
                active: self.active.values().collect(),
                history_lost: self.evicted() != 0,
            },
            max_bytes,
        )
    }

    /// Frames the longest fitting prefix after an exclusive cursor without consuming events.
    ///
    /// Expired or future cursors yield a gap. Invalid v1 limits yield `None`.
    /// The four-byte length prefix does not count toward `max_bytes`.
    pub fn read(&self, after: u64, limit: usize, max_bytes: usize) -> Option<Vec<u8>> {
        if !(1..=256).contains(&limit) {
            return None;
        }
        let floor = self.evicted();
        if !(floor..=self.through).contains(&after) {
            return self.frame(
                Body::Gap {
                    after,
                    through: self.through,
                },
                max_bytes,
            );
        }
        let offset = usize::try_from(after - floor).ok()?;
        let events: Vec<_> = self.ring.range(offset..).take(limit).collect();
        let encode = |count: usize| {
            let events = &events[..count];
            self.frame(
                Body::Events {
                    after,
                    next: events.last().map_or(after, |event| event.seq),
                    events,
                },
                max_bytes,
            )
        };

        // Try the entire batch first. Adding an event strictly increases the
        // encoded size, including when `next` gains another decimal digit.
        let mut upper = events.len();
        if let Some(frame) = encode(upper) {
            return Some(frame);
        }
        let mut lower = 0_usize;
        let mut best = None;
        while lower < upper {
            let count = lower.midpoint(upper);
            if let Some(frame) = encode(count) {
                best = Some(frame);
                lower = count + 1;
            } else {
                upper = count;
            }
        }
        best
    }

    fn frame(&self, body: Body<'_>, max_bytes: usize) -> Option<Vec<u8>> {
        if !(4096..=1_048_576).contains(&max_bytes) {
            return None;
        }
        let response = Response {
            v: 1,
            run: self.run,
            revision: self.revision,
            body,
        };
        let mut frame = Frame {
            bytes: vec![0; 4],
            remaining: max_bytes,
        };
        serde_json::to_writer(&mut frame, &response).ok()?;
        let len = u32::try_from(frame.bytes.len() - 4).ok()?;
        frame.bytes[..4].copy_from_slice(&len.to_be_bytes());
        Some(frame.bytes)
    }
}

// Stop serialization at the body limit even for a large graph. A partial
// frame stays private and is discarded on failure.
struct Frame {
    bytes: Vec<u8>,
    remaining: usize,
}

impl Write for Frame {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() > self.remaining {
            return Err(io::ErrorKind::WriteZero.into());
        }
        self.bytes.extend_from_slice(buf);
        self.remaining -= buf.len();
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{Active, Producer, State};
    use crate::stream::{Change, Reader};
    use serde_json::{Value, json};

    fn producer(capacity: usize) -> Producer {
        Producer::new(7, 9, vec![2, 1], vec![[2, 2], [1, 2]], capacity).unwrap()
    }

    fn entry(id: u64, phase: State) -> Active {
        Active {
            id,
            site: 1,
            lane: 127,
            phase,
        }
    }

    fn body(frame: &[u8]) -> Value {
        let (prefix, bytes) = frame.split_first_chunk::<4>().unwrap();
        assert_eq!(u32::from_be_bytes(*prefix) as usize, bytes.len());
        serde_json::from_slice(bytes).unwrap()
    }

    #[test]
    fn snapshot_and_batches_reach_the_same_view() {
        let mut p = producer(8);
        assert!(p.publish(entry(5, State::Running)));
        let snapshot = p.snapshot(4096).unwrap();
        assert_eq!(body(&snapshot)["edges"], json!([[1, 2], [2, 2]]));
        assert!(p.publish(entry(5, State::Waiting)));
        assert!(p.publish(entry(8, State::Running)));
        assert!(p.publish(entry(5, State::Running)));
        assert!(p.publish(entry(5, State::Verified)));

        let mut reader = Reader::new(7, 9, 4096, 2).unwrap();
        assert_eq!(reader.receive(&snapshot), Change::Replaced);
        assert_eq!(reader.view().unwrap().through, 1);
        let first = p.read(1, 2, 4096).unwrap();
        assert_eq!(reader.receive(&first), Change::Applied);
        assert_eq!(reader.receive(&first), Change::Duplicate);
        assert_eq!(reader.view().unwrap().active[&5].phase, State::Waiting);
        assert_eq!(
            reader.receive(&p.read(3, 2, 4096).unwrap()),
            Change::Applied
        );
        assert_eq!(reader.view().unwrap().through, p.through());
        assert_eq!(reader.view().unwrap().max_id, 8);
        assert_eq!(reader.view().unwrap().active.len(), 1);
        let mut fresh = Reader::new(7, 9, 4096, 2).unwrap();
        assert_eq!(fresh.receive(&p.snapshot(4096).unwrap()), Change::Replaced);
        assert_eq!(reader.view(), fresh.view());
    }

    #[test]
    fn eviction_affects_only_readers_behind_the_retained_suffix() {
        let mut p = producer(2);
        let mut slow = Reader::new(7, 9, 4096, 2).unwrap();
        let mut fast = Reader::new(7, 9, 4096, 2).unwrap();
        assert_eq!(slow.receive(&p.snapshot(4096).unwrap()), Change::Replaced);
        assert!(p.publish(entry(1, State::Running)));
        assert_eq!(fast.receive(&p.snapshot(4096).unwrap()), Change::Replaced);
        assert!(p.publish(entry(1, State::Waiting)));
        assert_eq!(body(&p.snapshot(4096).unwrap())["history_lost"], false);
        assert!(p.publish(entry(1, State::Denied)));

        let suffix = p.read(1, 2, 4096).unwrap();
        assert_eq!(fast.receive(&suffix), Change::Applied);
        assert_eq!(fast.view().unwrap().through, 3);
        assert!(!fast.history_lost());
        assert_eq!(slow.receive(&p.read(0, 2, 4096).unwrap()), Change::Gap);
        assert_eq!(slow.view().unwrap().through, 0);
        let recovery = p.snapshot(4096).unwrap();
        assert_eq!(body(&recovery)["history_lost"], true);
        assert_eq!(slow.receive(&recovery), Change::Replaced);
        assert!(slow.history_lost());
        assert_eq!(slow.view(), fast.view());
        assert_eq!(p.read(1, 2, 4096).unwrap(), suffix);
        let empty = body(&p.read(3, 2, 4096).unwrap());
        assert_eq!(empty["next"], 3);
        assert_eq!(empty["events"], json!([]));
        assert_eq!(
            body(&p.read(u64::MAX, 2, 4096).unwrap()),
            json!({"v":1,"op":"gap","run":7,"revision":9,"after":u64::MAX,"through":3})
        );
    }

    #[test]
    fn byte_budget_excludes_prefix_and_never_splits_an_event_or_snapshot() {
        let mut p = producer(256);
        for id in 1..=256 {
            assert!(p.publish(entry(id, State::Running)));
        }
        let snapshot = p.snapshot(1_048_576).unwrap();
        let size = snapshot.len() - 4;
        assert_eq!(p.snapshot(size).unwrap(), snapshot);
        assert!(p.snapshot(size - 1).is_none());
        let hundred = p.read(0, 100, 1_048_576).unwrap();
        let budget = hundred.len() - 4;
        assert_eq!(p.read(0, 256, budget).unwrap(), hundred);
        let shorter = p.read(0, 256, budget - 1).unwrap();
        assert_eq!(body(&shorter)["next"], 99);
        assert_eq!(body(&shorter)["events"].as_array().unwrap().len(), 99);
        assert_eq!(body(&p.read(99, 1, 4096).unwrap())["next"], 100);
        assert!(p.read(0, 0, 4096).is_none());
        assert!(p.read(0, 257, 4096).is_none());
        assert!(p.read(0, 1, 4095).is_none());
        assert!(p.snapshot(1_048_577).is_none());
    }

    #[test]
    fn invalid_graphs_identities_and_capacities_are_rejected() {
        assert!(Producer::new(0, 1, vec![1], vec![], 1).is_none());
        assert!(Producer::new(1, 0, vec![1], vec![], 1).is_none());
        for sites in [vec![], vec![0], vec![1, 2, 1], (1..=10_001).collect()] {
            assert!(Producer::new(1, 1, sites, vec![], 1).is_none());
        }
        assert!(Producer::new(1, 1, vec![1], vec![[1, 2]], 1).is_none());
        assert!(Producer::new(1, 1, vec![1], vec![[1, 1]; 40_001], 1).is_none());
        assert!(Producer::new(1, 1, vec![1], vec![], 0).is_none());
        assert!(Producer::new(1, 1, vec![1], vec![], 65_537).is_none());
        assert_eq!(producer(65_536).through(), 0);
    }

    #[test]
    fn rejected_transitions_leave_the_projection_and_full_ring_intact() {
        let mut p = producer(1);
        let start = entry(3, State::Running);
        assert!(p.publish(start));
        let snapshot = p.snapshot(4096).unwrap();
        let batch = p.read(0, 1, 4096).unwrap();
        let wait = entry(3, State::Waiting);
        let next = entry(4, State::Running);
        for invalid in [
            start,
            Active { site: 2, ..wait },
            Active { lane: 0, ..wait },
            Active { lane: 128, ..next },
            Active { site: 3, ..next },
            entry(0, State::Running),
            entry(2, State::Running),
            entry(4, State::Waiting),
            entry(4, State::Failed),
        ] {
            assert!(!p.publish(invalid));
            assert_eq!(p.through(), 1);
            assert_eq!(p.snapshot(4096).unwrap(), snapshot);
            assert_eq!(p.read(0, 1, 4096).unwrap(), batch);
        }
        assert!(p.publish(wait));
        assert!(!p.publish(wait));
        assert!(p.publish(entry(3, State::Returned)));
        assert!(!p.publish(start));
        assert!(p.publish(next));
    }

    #[test]
    fn active_limit_blocks_only_new_starts() {
        let mut p = producer(1);
        for id in 1..=4096 {
            assert!(p.publish(entry(id, State::Running)));
        }
        assert!(!p.publish(entry(4097, State::Running)));
        assert!(p.publish(entry(1, State::Waiting)));
        assert!(p.publish(entry(1, State::Cancelled)));
        assert!(p.publish(entry(4097, State::Running)));
    }

    #[test]
    fn sequence_exhaustion_does_not_wrap_or_evict() {
        let mut p = producer(1);
        p.through = u64::MAX - 1;
        assert!(p.publish(entry(u64::MAX, State::Running)));
        assert!(!p.publish(entry(u64::MAX, State::Failed)));
        assert_eq!(p.through(), u64::MAX);
        let last = body(&p.read(u64::MAX - 1, 1, 4096).unwrap());
        assert_eq!(last["events"][0]["seq"], u64::MAX);
        let empty = body(&p.read(u64::MAX, 1, 4096).unwrap());
        assert_eq!(empty["next"], u64::MAX);
        assert_eq!(empty["events"], json!([]));
    }
}
