//! Offline v1 snapshot reader. Takes complete framed bytes after an external
//! trusted handshake. No transport, capability exchange or agent dependency.

// Rust guideline compliant 2026-08-12

use serde::{
    Deserialize, Deserializer,
    de::{IntoDeserializer, MapAccess, Visitor, value::MapAccessDeserializer},
};
use std::collections::{BTreeMap, BTreeSet};
use std::{fmt, marker::PhantomData};

// Deriving Deserialize for a named struct also accepts a positional array.
// Require a JSON object before handing the original map to the derived
// visitor. Going through serde_json::Value would lose duplicate keys.
#[derive(Debug, PartialEq, Eq)]
struct Named<T>(T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Named<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Object<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for Object<T> {
            type Value = Named<T>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("an object with named fields")
            }
            fn visit_map<M: MapAccess<'de>>(self, fields: M) -> Result<Self::Value, M::Error> {
                T::deserialize(MapAccessDeserializer::new(fields)).map(Named)
            }
        }
        d.deserialize_map(Object(PhantomData))
    }
}

fn phase<'de, D: Deserializer<'de>>(d: D) -> Result<State, D::Error> {
    State::deserialize(String::deserialize(d)?.into_deserializer())
}

/// Display synchronization, independent of agent execution or acceptance.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Disconnected,
    NeedSnapshot,
    Current,
}

/// Result of consuming one complete response.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Change {
    Replaced,
    Applied,
    Duplicate,
    Gap,
    Disconnected,
}

#[derive(Debug, Clone, Copy, Deserialize, serde::Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum State {
    Running,
    Waiting,
    Returned,
    Verified,
    Failed,
    Denied,
    Cancelled,
}

/// Structural activation aliases; no producer-supplied text.
#[derive(Debug, Clone, Copy, Deserialize, serde::Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Active {
    pub id: u64,
    pub site: u32,
    pub lane: u8,
    #[serde(deserialize_with = "phase")]
    pub phase: State,
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Event {
    seq: u64,
    id: u64,
    site: u32,
    lane: u8,
    #[serde(deserialize_with = "phase")]
    phase: State,
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "op", deny_unknown_fields)]
enum Response {
    #[serde(rename = "snapshot")]
    Snapshot {
        v: u8,
        run: u64,
        revision: u64,
        through: u64,
        max_id: u64,
        sites: Vec<u32>,
        edges: Vec<[u32; 2]>,
        active: Vec<Named<Active>>,
        history_lost: bool,
    },
    #[serde(rename = "events.read")]
    Events {
        v: u8,
        run: u64,
        revision: u64,
        after: u64,
        next: u64,
        events: Vec<Named<Event>>,
    },
    #[serde(rename = "gap")]
    Gap {
        v: u8,
        run: u64,
        revision: u64,
        after: u64,
        through: u64,
    },
}

impl Response {
    fn identity(&self) -> (u8, u64, u64) {
        match *self {
            Self::Snapshot {
                v, run, revision, ..
            }
            | Self::Events {
                v, run, revision, ..
            }
            | Self::Gap {
                v, run, revision, ..
            } => (v, run, revision),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Graph {
    sites: BTreeSet<u32>,
    edges: Vec<[u32; 2]>,
}

/// Last fully committed projection. It can be stale; consult [`Reader::status`].
#[derive(Debug, PartialEq, Eq)]
pub struct View {
    graph: Graph,
    pub through: u64,
    pub max_id: u64,
    pub active: BTreeMap<u64, Active>,
}

impl View {
    fn stage(&self, events: &[Named<Event>], next: u64) -> Option<(u64, BTreeMap<u64, Active>)> {
        let mut through = self.through;
        let mut max_id = self.max_id;
        let mut active = self.active.clone();
        for Named(e) in events {
            through = through.checked_add(1)?;
            if e.seq != through || !self.graph.sites.contains(&e.site) || e.lane >= 128 {
                return None;
            }
            let entry = Active {
                id: e.id,
                site: e.site,
                lane: e.lane,
                phase: e.phase,
            };
            if let Some(old) = active.get(&e.id) {
                if old.site != e.site || old.lane != e.lane || old.phase == e.phase {
                    return None;
                }
                match e.phase {
                    State::Running | State::Waiting => {
                        active.insert(e.id, entry);
                    }
                    _ => {
                        active.remove(&e.id);
                    }
                }
            } else if e.id > max_id && e.phase == State::Running && active.len() < 4096 {
                active.insert(e.id, entry);
                max_id = e.id;
            } else {
                return None;
            }
        }
        (through == next).then_some((max_id, active))
    }
}

/// A single reader bound to one authorized run and graph revision. Drop this
/// instance on restart. Retain it on same-identity reconnect only.
#[derive(Debug)]
pub struct Reader {
    run: u64,
    revision: u64,
    max_bytes: usize,
    max_events: usize,
    status: Status,
    lost: bool,
    floor: u64,
    view: Option<View>,
    last: Option<Response>,
}

impl Reader {
    /// Set validated handshake parameters. Does not authenticate the caller.
    pub fn new(run: u64, revision: u64, max_bytes: usize, max_events: usize) -> Option<Self> {
        if run == 0
            || revision == 0
            || !(4096..=1_048_576).contains(&max_bytes)
            || !(1..=256).contains(&max_events)
        {
            return None;
        }
        Some(Self {
            run,
            revision,
            max_bytes,
            max_events,
            status: Status::NeedSnapshot,
            lost: false,
            floor: 0,
            view: None,
            last: None,
        })
    }
    pub fn status(&self) -> Status {
        self.status
    }
    pub fn history_lost(&self) -> bool {
        self.lost
    }
    pub fn view(&self) -> Option<&View> {
        self.view.as_ref()
    }
    pub fn identity(&self) -> (u64, u64) {
        (self.run, self.revision)
    }

    /// Iterate only the last atomically committed batch, after `Change::Applied`.
    ///
    /// A duplicate does not replace this batch. Snapshots and gaps clear it.
    pub fn last_batch(&self) -> impl Iterator<Item = (u64, Active)> + '_ {
        let entries = match &self.last {
            Some(Response::Events { events, .. }) => events.as_slice(),
            _ => &[],
        };
        entries.iter().map(|Named(e)| {
            (
                e.seq,
                Active {
                    id: e.id,
                    site: e.site,
                    lane: e.lane,
                    phase: e.phase,
                },
            )
        })
    }

    /// Keep the last committed view for display, not as a live cursor.
    pub fn disconnect(&mut self) -> Change {
        self.status = Status::Disconnected;
        self.last = None;
        Change::Disconnected
    }

    /// Require a snapshot after reauthorization for the same identity and limits.
    pub fn reconnect(&mut self) {
        if self.status == Status::Disconnected {
            self.status = Status::NeedSnapshot;
        }
    }

    fn gap(&mut self) -> Change {
        self.status = Status::NeedSnapshot;
        self.lost = true;
        self.last = None;
        Change::Gap
    }

    /// Check the big-endian prefix before a future transport allocates a body.
    pub fn body_len(&self, prefix: [u8; 4]) -> Option<usize> {
        let len = u32::from_be_bytes(prefix) as usize;
        (1..=self.max_bytes).contains(&len).then_some(len)
    }

    fn decode(&self, frame: &[u8]) -> Option<Response> {
        let (prefix, body) = frame.split_first_chunk::<4>()?;
        if self.body_len(*prefix)? != body.len() {
            return None;
        }
        serde_json::from_slice(body).ok()
    }

    /// Consume exactly one frame. The reader has no mutation or execution API
    /// for the agent. Malformed frames and foreign identities fail closed.
    pub fn receive(&mut self, frame: &[u8]) -> Change {
        if self.status == Status::Disconnected {
            return Change::Disconnected;
        }
        let Some(response) = self.decode(frame) else {
            return self.disconnect();
        };
        if response.identity() != (1, self.run, self.revision) {
            return self.disconnect();
        }
        match response {
            Response::Snapshot {
                through,
                max_id,
                sites,
                edges,
                active,
                history_lost,
                ..
            } => {
                if self.status != Status::NeedSnapshot
                    || through < self.floor
                    || through < active.len() as u64
                    || (through == 0) != (max_id == 0)
                    || sites.is_empty()
                    || sites.len() > 10_000
                    || edges.len() > 40_000
                    || active.len() > 4096
                {
                    return self.disconnect();
                }
                let count = sites.len();
                let graph = Graph {
                    sites: sites.into_iter().collect(),
                    edges,
                };
                if graph.sites.len() != count
                    || graph.sites.contains(&0)
                    || graph
                        .edges
                        .iter()
                        .flatten()
                        .any(|site| !graph.sites.contains(site))
                {
                    return self.disconnect();
                }
                let mut entries = BTreeMap::new();
                for Named(entry) in active {
                    if entry.id == 0
                        || entry.id > max_id
                        || entry.lane >= 128
                        || !graph.sites.contains(&entry.site)
                        || !matches!(entry.phase, State::Running | State::Waiting)
                        || entries.insert(entry.id, entry).is_some()
                    {
                        return self.disconnect();
                    }
                }
                let staged = View {
                    graph,
                    through,
                    max_id,
                    active: entries,
                };
                if let Some(old) = &self.view {
                    if through < old.through
                        || max_id < old.max_id
                        || staged.graph != old.graph
                        || staged.active.values().any(|a| {
                            a.id <= old.max_id
                                && !old
                                    .active
                                    .get(&a.id)
                                    .is_some_and(|b| b.site == a.site && b.lane == a.lane)
                        })
                        || (through == old.through && &staged != old)
                    {
                        return self.disconnect();
                    }
                    self.lost |= through > old.through;
                }
                self.view = Some(staged);
                self.lost |= history_lost;
                self.status = Status::Current;
                Change::Replaced
            }
            Response::Events {
                after,
                next,
                ref events,
                ..
            } => {
                if self.status != Status::Current || events.len() > self.max_events {
                    return self.disconnect();
                }
                if self.last.as_ref() == Some(&response) {
                    return Change::Duplicate;
                }
                let Some(view) = &mut self.view else {
                    return self.disconnect();
                };
                if after != view.through {
                    return self.gap();
                }
                let Some((max_id, active)) = view.stage(events, next) else {
                    return self.gap();
                };
                view.active = active;
                view.max_id = max_id;
                view.through = next;
                self.last = Some(response);
                Change::Applied
            }
            Response::Gap { after, through, .. } => {
                if self.status == Status::Current
                    && self.view.as_ref().is_some_and(|v| v.through == after)
                {
                    self.floor = self.floor.max(through);
                    self.gap()
                } else {
                    self.disconnect()
                }
            }
        }
    }
}
