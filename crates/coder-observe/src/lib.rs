//! Bounded, structural replays for the offline Coder Scope prototype.
//!
//! Use [`Replay::decode`] for JSON or [`Replay::demo`] for synthetic data.
//! A cursor selects visits by start time, not by completion order.

// Rust guideline compliant 2026-08-12

pub mod producer;
pub mod stream;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

const VERSION: u32 = 1;
const MAX_BYTES: usize = 1024 * 1024;
const MAX_VISITS: usize = 4096;
const MAX_LANES: u32 = 128;
const MAX_TIME_MS: u64 = 24 * 60 * 60 * 1000;
const MAX_IDENTIFIER_BYTES: usize = 64;

/// State observed for a visit at a replay cursor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Phase {
    /// Work is in progress.
    Running,
    /// Work is blocked pending another event.
    Waiting,
    /// A result was returned without establishing task acceptance.
    Returned,
    /// Work failed.
    Failed,
    /// Work was canceled.
    Cancelled,
    /// Permission was denied.
    Denied,
    /// A check established acceptance.
    Verified,
}

/// One activation of a static program site.
///
/// For every measurement, `None` means unknown and `Some(0)` means measured zero.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Visit {
    /// Positive identity unique within this replay.
    pub id: u32,
    /// Static `Agent.node` identity within the replay revision.
    pub site: String,
    /// Zero-based activity lane.
    pub lane: u32,
    /// Direct predecessor IDs in dependency order, not completion order.
    pub parents: Vec<u32>,
    /// Preceding unsuccessful attempt on this lane, not a successful input.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub retry_of: Option<u32>,
    /// First visible millisecond relative to the replay origin.
    pub start: u64,
    /// Millisecond at which the recorded phase becomes visible.
    pub end: u64,
    /// Recorded state at `end`.
    pub phase: Phase,
    /// Total input tokens, including cache reads.
    pub input: Option<u64>,
    /// Input tokens read from cache.
    pub cached: Option<u64>,
    /// Generated output tokens.
    pub output: Option<u64>,
    /// Recorded cost in nano-units, never inferred from token counts.
    pub cost_nano: Option<u64>,
}

impl Visit {
    /// Return the visible phase without revealing an outcome before its end.
    pub fn at(&self, cursor: u64) -> Phase {
        if cursor < self.end {
            Phase::Running
        } else {
            self.phase
        }
    }
}

/// A start-ordered history tied to one program revision.
#[derive(Clone, Debug, Serialize)]
pub struct Replay {
    /// Observation schema version, currently 1.
    pub version: u32,
    /// Lowercase hexadecimal SHA-256 digest of the program bytes.
    pub revision: String,
    /// Visits in stable, nondecreasing start order.
    pub visits: Vec<Visit>,
}

fn identifier(name: &str) -> bool {
    name.len() <= MAX_IDENTIFIER_BYTES
        && name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

impl Replay {
    /// Decode and validate one JSON replay of at most 1 MiB.
    ///
    /// # Errors
    ///
    /// Rejects oversized input, malformed JSON, unknown fields and invalid histories.
    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Frame {
            version: u32,
            revision: String,
            visits: Vec<Visit>,
        }

        if bytes.len() > MAX_BYTES {
            return Err("replay exceeds byte limit".into());
        }
        // Do not echo untrusted field names or values in viewer diagnostics.
        let frame: Frame = serde_json::from_slice(bytes).map_err(|_| "invalid replay JSON")?;
        let replay = Self {
            version: frame.version,
            revision: frame.revision,
            visits: frame.visits,
        };
        replay.validate()?;
        Ok(replay)
    }

    /// Check structural bounds and causality without executing the program.
    ///
    /// Version 1 admits 1–4096 visits on lanes 0–127 within a 24-hour window.
    /// Each `Agent.node` component is an ASCII identifier of at most 64 bytes.
    /// Parents must start earlier and return or verify by the child's start.
    ///
    /// # Errors
    ///
    /// Rejects invalid revisions, unsupported versions, bad visits and inconsistent measurements.
    pub fn validate(&self) -> Result<(), String> {
        if self.version != VERSION {
            return Err("unsupported replay version".into());
        }
        if self.revision.len() != 64
            || !self
                .revision
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err("invalid replay revision".into());
        }
        if !(1..=MAX_VISITS).contains(&self.visits.len()) {
            return Err("invalid replay visit count".into());
        }

        let mut seen = BTreeMap::<u32, &Visit>::new();
        let mut last_start = 0;
        for visit in &self.visits {
            if visit.id == 0 || seen.contains_key(&visit.id) {
                return Err("invalid or duplicate visit ID".into());
            }
            if !visit
                .site
                .split_once('.')
                .is_some_and(|(agent, node)| identifier(agent) && identifier(node))
            {
                return Err("invalid visit site".into());
            }
            if visit.lane >= MAX_LANES {
                return Err("visit lane out of bounds".into());
            }
            if visit.start < last_start || visit.start > visit.end || visit.end > MAX_TIME_MS {
                return Err("invalid visit timing or order".into());
            }
            if let Some(cached) = visit.cached
                && visit.input.is_none_or(|input| cached > input)
            {
                return Err("cache reads require sufficient known input".into());
            }

            // Only earlier visits are candidates, so even zero-time edges cannot form cycles.
            let mut parents = BTreeSet::new();
            for id in &visit.parents {
                let Some(parent) = seen.get(id) else {
                    return Err("missing or forward parent reference".into());
                };
                if !parents.insert(*id) {
                    return Err("duplicate parent reference".into());
                }
                if parent.start >= visit.start
                    || parent.end > visit.start
                    || !matches!(parent.phase, Phase::Returned | Phase::Verified)
                {
                    return Err("parent has not successfully completed".into());
                }
            }
            if let Some(id) = visit.retry_of {
                let Some(prev) = seen.get(&id) else {
                    return Err("missing retry target".into());
                };
                if prev.site != visit.site
                    || prev.lane != visit.lane
                    || prev.end > visit.start
                    || prev.start >= visit.start
                    || !matches!(prev.phase, Phase::Denied | Phase::Failed | Phase::Cancelled)
                {
                    return Err("invalid retry target".into());
                }
            }
            seen.insert(visit.id, visit);
            last_start = visit.start;
        }
        Ok(())
    }

    /// Return the latest visit end in milliseconds, regardless of start order.
    pub fn duration(&self) -> u64 {
        self.visits.iter().map(|v| v.end).max().unwrap_or(0)
    }

    /// Iterate over visits started by the cursor, including simultaneous starts.
    pub fn visible(&self, cursor: u64) -> impl Iterator<Item = &Visit> {
        self.visits.iter().take_while(move |v| v.start <= cursor)
    }

    /// Illustrate a waiting sibling and a canceled retry after denial. No join
    /// consumes a failed attempt, and unreported token counts stay unknown.
    pub fn interrupted() -> Self {
        let mut r = Self::demo(false);
        r.visits.truncate(3);
        for v in &mut r.visits[1..] {
            v.input = None;
            v.cached = None;
            v.output = None;
        }
        r.visits[1].phase = Phase::Denied;
        r.visits[1].end = 800;
        r.visits[2].phase = Phase::Waiting;
        r.visits.push(Visit {
            id: 4,
            retry_of: Some(2),
            start: 1000,
            end: 1800,
            phase: Phase::Cancelled,
            ..r.visits[1].clone()
        });
        r
    }

    /// Build the synthetic Brief mockup with a passing or failing validator.
    ///
    /// The fixture identifies the revision only; this is not a checked Teams execution.
    pub fn demo(failed: bool) -> Self {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let digest = Sha256::digest(include_bytes!("../../../benchmarks/sigil/brief.sgl"));
        let mut revision = String::with_capacity(64);
        for &byte in digest.iter() {
            revision.push(char::from(HEX[usize::from(byte >> 4)]));
            revision.push(char::from(HEX[usize::from(byte & 15)]));
        }

        let verdict = if failed {
            Phase::Failed
        } else {
            Phase::Verified
        };
        let visits = [
            (1, "read", 0, vec![], 0, 300, Phase::Returned),
            (2, "analyze", 1, vec![1], 400, 2100, Phase::Returned),
            (3, "analyze", 2, vec![1], 400, 1300, Phase::Returned),
            (4, "join", 0, vec![2, 3], 2200, 2500, Phase::Returned),
            (5, "write", 0, vec![4], 2600, 3600, Phase::Returned),
            (6, "validate", 0, vec![5], 3700, 4200, verdict),
        ]
        .into_iter()
        .map(|(id, node, lane, parents, start, end, phase)| Visit {
            id,
            site: format!("Brief.{node}"),
            lane,
            parents,
            retry_of: None,
            start,
            end,
            phase,
            input: (node == "analyze").then_some(40),
            cached: (node == "analyze").then_some(8),
            output: (node == "analyze").then_some(2),
            cost_nano: None,
        })
        .collect();
        Self {
            version: VERSION,
            revision,
            visits,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{MAX_BYTES, MAX_LANES, MAX_TIME_MS, Phase, Replay};

    #[test]
    fn analysts_finish_in_reverse_but_join_in_input_order() {
        let replay = Replay::demo(false);
        let bytes = serde_json::to_vec(&replay).unwrap();
        let replay = Replay::decode(&bytes).unwrap();
        assert_eq!(replay.duration(), 4200);
        assert_eq!(replay.visible(399).count(), 1);
        assert_eq!(replay.visible(400).count(), 3);
        let analysts: Vec<_> = replay
            .visible(1300)
            .filter(|v| v.site == "Brief.analyze")
            .map(|v| (v.id, v.lane, v.at(1300)))
            .collect();
        assert_eq!(analysts, [(2, 1, Phase::Running), (3, 2, Phase::Returned)]);
        let join = replay.visible(2200).last().unwrap();
        assert_eq!(join.parents, [2, 3]);
        assert_eq!(join.at(2200), Phase::Running);
        let writer = replay.visible(3000).last().unwrap();
        assert_eq!(writer.site, "Brief.write");
        assert_eq!(writer.at(3600), Phase::Returned);
    }

    #[test]
    fn retry_requires_a_finished_unsuccessful_attempt_on_the_same_lane() {
        let r = Replay::interrupted();
        r.validate().unwrap();
        assert_eq!(r.visible(999).count(), 3);
        assert_eq!(r.visible(1000).last().unwrap().at(1000), Phase::Running);
        for id in [1, 3, 4, 5] {
            let mut bad = r.clone();
            bad.visits[3].retry_of = Some(id);
            assert!(bad.validate().is_err());
        }
        let mut bad = r.clone();
        bad.visits[3].lane = 2;
        assert!(bad.validate().is_err());
        let mut bad = r.clone();
        bad.visits[3].start = 799;
        assert!(bad.validate().is_err());
        let mut bad = r;
        bad.visits[1].phase = Phase::Returned;
        assert!(bad.validate().is_err());
    }

    #[test]
    fn failure_changes_only_the_final_outcome() {
        let passed = Replay::demo(false);
        let mut failed = Replay::demo(true);
        failed.validate().unwrap();
        let validator = failed.visits.last_mut().unwrap();
        assert_eq!(validator.at(4199), Phase::Running);
        assert_eq!(validator.at(4200), Phase::Failed);
        validator.phase = Phase::Verified;
        assert_eq!(
            serde_json::to_vec(&passed).unwrap(),
            serde_json::to_vec(&failed).unwrap()
        );
    }

    #[test]
    fn missing_and_null_measurements_are_not_measured_zero() {
        let mut json = serde_json::to_value(Replay::demo(false)).unwrap();
        json["visits"][0].as_object_mut().unwrap().remove("input");
        json["visits"][0]["output"] = 0.into();
        let replay = Replay::decode(&serde_json::to_vec(&json).unwrap()).unwrap();
        let read = &replay.visits[0];
        assert_eq!(
            (read.input, read.cached, read.output),
            (None, None, Some(0))
        );
        for v in &replay.visits[1..3] {
            assert_eq!((v.input, v.cached, v.output), (Some(40), Some(8), Some(2)));
            assert_eq!(v.cost_nano, None);
        }
    }

    #[test]
    fn decode_rejects_extra_fields_and_oversized_valid_json() {
        let mut json = serde_json::to_value(Replay::demo(false)).unwrap();
        json["unexpected"] = true.into();
        let error = Replay::decode(&serde_json::to_vec(&json).unwrap()).unwrap_err();
        assert!(!error.contains("unexpected"));
        json.as_object_mut().unwrap().remove("unexpected");
        json["visits"][1]["payload"] = true.into();
        assert!(Replay::decode(&serde_json::to_vec(&json).unwrap()).is_err());

        let mut bytes = serde_json::to_vec(&Replay::demo(false)).unwrap();
        bytes.resize(MAX_BYTES + 1, b' ');
        assert!(Replay::decode(&bytes).is_err());
    }

    fn rejects(change: impl FnOnce(&mut Replay)) {
        let mut replay = Replay::demo(false);
        change(&mut replay);
        assert!(replay.validate().is_err());
        assert!(Replay::decode(&serde_json::to_vec(&replay).unwrap()).is_err());
    }

    #[test]
    fn rejects_invalid_identity_timing_and_telemetry() {
        rejects(|r| r.version = 2);
        rejects(|r| r.revision = "f".repeat(63));
        rejects(|r| r.revision = "A".repeat(64));
        rejects(|r| r.revision = "g".repeat(64));
        for site in ["Brief", "a.b.c", ".b", "a.", "1a.b", "a.b c", "a./b", "a.é"] {
            rejects(|r| r.visits[0].site = site.into());
        }
        rejects(|r| r.visits[5].id = 0);
        rejects(|r| r.visits[5].id = 1);
        rejects(|r| r.visits[0].lane = MAX_LANES);
        rejects(|r| r.visits[2].start = 399);
        rejects(|r| r.visits[1].end = 399);
        rejects(|r| r.visits[5].end = MAX_TIME_MS + 1);
        rejects(|r| r.visits[1].cached = Some(41));
        rejects(|r| r.visits[1].input = None);
    }

    #[test]
    fn every_parent_must_have_succeeded_by_start() {
        for id in [0, 2, 4, 5, 99] {
            rejects(|r| r.visits[3].parents[1] = id);
        }
        rejects(|r| r.visits[1].end = 2201);
        rejects(|r| {
            r.visits[1].end = 400;
            r.visits[2].parents = vec![2];
        });
        for phase in [
            Phase::Running,
            Phase::Waiting,
            Phase::Failed,
            Phase::Cancelled,
            Phase::Denied,
        ] {
            rejects(|r| r.visits[2].phase = phase);
        }
        let mut replay = Replay::demo(false);
        replay.visits[1].phase = Phase::Verified;
        replay.visits[1].end = 2200;
        replay.validate().unwrap();
        replay.visits.truncate(3);
        assert_eq!(replay.duration(), 2200);
    }
}
