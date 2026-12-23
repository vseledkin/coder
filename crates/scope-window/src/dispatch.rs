//! Fixed records for the push-only child viewer, separate from the v1 reader protocol.
//!
//! Decode each record with [`Message::decode`], then use one [`Validator`] per
//! stream. The validator checks synchronous nesting, not catalog edges or which
//! root sites may call a child.

// Rust guideline compliant 2026-08-12

// The pinned catalog numbers root aliases first, followed by child aliases.
const LAST_ROOT: u32 = 31;
const LAST_SITE: u32 = 42;

/// A visit's entry or terminal outcome.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Phase {
    /// Enter the site.
    Running,
    /// Leave the site successfully.
    Returned,
    /// Leave the site after a failure.
    Failed,
}

/// One notification about a synchronous visit.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub struct Visit {
    /// Pinned catalog alias, from 1 through 42.
    pub site: u32,
    /// Consecutive identifier assigned on entry, starting at 1.
    pub id: u64,
    /// Zero for a root, otherwise the active root's identifier.
    pub frame: u64,
    /// Entry or outcome for this identifier.
    pub phase: Phase,
}

impl Visit {
    fn valid_fields(self) -> bool {
        // A strictly earlier unsigned frame also rules out identifier zero.
        (1..=LAST_SITE).contains(&self.site) && self.frame < self.id
    }
}

/// A single fixed-width viewer record.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Message {
    /// An entry or outcome.
    Visit(Visit),
    /// Explicit end of the stream.
    End,
}

impl Message {
    /// Encodes the supplied fields without validating the stream.
    ///
    /// A phase byte precedes big-endian site, ID, and frame fields (4, 8, 8
    /// bytes). Only the end marker uses the all-zero record.
    #[must_use]
    pub fn encode(self) -> [u8; 21] {
        let mut bytes = [0; 21];
        if let Self::Visit(visit) = self {
            bytes[0] = match visit.phase {
                Phase::Running => 1,
                Phase::Returned => 2,
                Phase::Failed => 3,
            };
            bytes[1..5].copy_from_slice(&visit.site.to_be_bytes());
            bytes[5..13].copy_from_slice(&visit.id.to_be_bytes());
            bytes[13..].copy_from_slice(&visit.frame.to_be_bytes());
        }
        bytes
    }

    /// Decodes one record, returning `None` for malformed tags or fields.
    ///
    /// Use [`Validator::accept`] to check site roles, ordering, and nesting.
    #[must_use]
    pub fn decode(bytes: [u8; 21]) -> Option<Self> {
        let phase = match bytes[0] {
            0 if bytes == [0; 21] => return Some(Self::End),
            1 => Phase::Running,
            2 => Phase::Returned,
            3 => Phase::Failed,
            _ => return None,
        };
        let visit = Visit {
            site: u32::from_be_bytes(bytes[1..5].try_into().ok()?),
            id: u64::from_be_bytes(bytes[5..13].try_into().ok()?),
            frame: u64::from_be_bytes(bytes[13..].try_into().ok()?),
            phase,
        };
        visit.valid_fields().then_some(Self::Visit(visit))
    }
}

/// Tracks one stream with at most one root and one active child.
#[derive(Default, Debug)]
pub struct Validator {
    last_id: u64,
    root: Option<Visit>,
    child: Option<Visit>,
    ended: bool,
}

impl Validator {
    pub(crate) fn after(last_id: u64) -> Self {
        Self {
            last_id,
            ..Self::default()
        }
    }

    /// Accepts the next message or returns `false` without changing state.
    ///
    /// Entries consume consecutive IDs. Outcomes must close the innermost
    /// visit exactly. An end marker requires no active visits and is final.
    #[must_use]
    pub fn accept(&mut self, msg: Message) -> bool {
        if self.ended {
            return false;
        }
        match msg {
            Message::End => {
                self.ended = self.root.is_none() && self.child.is_none();
                self.ended
            }
            Message::Visit(visit) if !visit.valid_fields() => false,
            Message::Visit(visit) if visit.phase == Phase::Running => self.start(visit),
            Message::Visit(visit) => self.finish(visit),
        }
    }

    fn start(&mut self, visit: Visit) -> bool {
        if self.last_id.checked_add(1) != Some(visit.id) || self.child.is_some() {
            return false;
        }
        match self.root {
            None if visit.site <= LAST_ROOT && visit.frame == 0 => self.root = Some(visit),
            Some(root) if visit.site > LAST_ROOT && visit.frame == root.id => {
                self.child = Some(visit);
            }
            _ => return false,
        }
        self.last_id = visit.id;
        true
    }

    fn finish(&mut self, visit: Visit) -> bool {
        let top = if self.child.is_some() {
            &mut self.child
        } else {
            &mut self.root
        };
        let entry = Visit {
            phase: Phase::Running,
            ..visit
        };
        if *top != Some(entry) {
            return false;
        }
        *top = None;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::Phase::{Failed, Returned, Running};
    use super::{Message, Phase, Validator, Visit};

    fn event(site: u32, id: u64, frame: u64, phase: Phase) -> Message {
        Message::Visit(Visit {
            site,
            id,
            frame,
            phase,
        })
    }

    #[test]
    fn wire_layout_and_phase_tags_are_fixed() {
        for (tag, phase) in [(1, Running), (2, Returned), (3, Failed)] {
            let msg = event(42, 0x1112_1314_1516_1718, 0x0102_0304_0506_0708, phase);
            let bytes = [
                tag, 0, 0, 0, 42, 17, 18, 19, 20, 21, 22, 23, 24, 1, 2, 3, 4, 5, 6, 7, 8,
            ];
            assert_eq!(msg.encode(), bytes);
            assert_eq!(Message::decode(bytes), Some(msg));
        }
        assert_eq!(Message::End.encode(), [0; 21]);
        assert_eq!(Message::decode([0; 21]), Some(Message::End));
    }

    #[test]
    fn rejects_unknown_tags_and_noncanonical_end_records() {
        let mut bytes = event(1, 1, 0, Running).encode();
        for tag in 4..=u8::MAX {
            bytes[0] = tag;
            assert_eq!(Message::decode(bytes), None);
        }
        for offset in 1..21 {
            let mut dirty_end = [0; 21];
            dirty_end[offset] = 1;
            assert_eq!(Message::decode(dirty_end), None);
        }
    }

    #[test]
    fn checks_field_boundaries_in_every_phase() {
        for phase in [Running, Returned, Failed] {
            let largest = event(42, u64::MAX, u64::MAX - 1, phase);
            for msg in [event(1, 1, 0, phase), largest] {
                assert_eq!(Message::decode(msg.encode()), Some(msg));
            }
            for msg in [
                event(0, 1, 0, phase),
                event(43, 1, 0, phase),
                event(u32::MAX, 1, 0, phase),
                event(1, 0, 0, phase),
                event(32, 2, 2, phase),
                event(32, 2, 3, phase),
            ] {
                assert_eq!(Message::decode(msg.encode()), None, "{msg:?}");
            }
        }
    }

    #[test]
    fn sequential_children_share_the_root_and_ids_continue_across_roots() {
        let mut validator = Validator::default();
        for msg in [
            event(31, 1, 0, Running),
            event(32, 2, 1, Running),
            event(32, 2, 1, Returned),
            event(42, 3, 1, Running),
            event(42, 3, 1, Failed),
            event(31, 1, 0, Failed),
            event(1, 4, 0, Running),
            event(1, 4, 0, Returned),
            Message::End,
        ] {
            assert!(validator.accept(msg), "{msg:?}");
        }
        assert!(!validator.accept(event(1, 5, 0, Running)));
    }

    #[test]
    fn invalid_entries_do_not_consume_ids_or_replace_the_root() {
        let mut validator = Validator::default();
        for msg in [
            event(1, 1, 0, Returned),
            event(1, 2, 0, Running),
            event(0, 1, 0, Running),
            event(32, 1, 0, Running),
        ] {
            assert!(!validator.accept(msg), "{msg:?}");
        }
        assert!(validator.accept(event(7, 1, 0, Running)));
        assert!(validator.accept(event(7, 1, 0, Returned)));
        assert!(!validator.accept(event(7, 1, 0, Running)));
        assert!(!validator.accept(event(32, 2, 1, Running)));
        assert!(!validator.accept(event(7, 2, 1, Running)));
        assert!(validator.accept(event(7, 2, 0, Running)));
        for msg in [
            Message::End,
            event(1, 3, 0, Running),
            event(31, 3, 2, Running),
            event(32, 3, 0, Running),
            event(32, 3, 1, Running),
            event(43, 3, 2, Running),
            event(32, 4, 2, Running),
        ] {
            assert!(!validator.accept(msg), "{msg:?}");
        }
        assert!(validator.accept(event(32, 3, 2, Running)));
        assert!(validator.accept(event(32, 3, 2, Returned)));
        assert!(validator.accept(event(7, 2, 0, Returned)));
        assert!(validator.accept(Message::End));
    }

    #[test]
    fn rejects_crossings_deeper_nesting_and_inexact_finishes_without_popping() {
        let mut validator = Validator::default();
        assert!(validator.accept(event(1, 1, 0, Running)));
        assert!(validator.accept(event(32, 2, 1, Running)));
        for msg in [
            Message::End,
            event(1, 1, 0, Failed),
            event(33, 3, 1, Running),
            event(33, 3, 2, Running),
            event(33, 2, 1, Returned),
            event(32, 3, 1, Failed),
            event(32, 2, 0, Returned),
        ] {
            assert!(!validator.accept(msg), "{msg:?}");
        }
        assert!(validator.accept(event(32, 2, 1, Failed)));
        assert!(!validator.accept(event(32, 2, 1, Returned)));
        assert!(!validator.accept(event(2, 1, 0, Failed)));
        assert!(validator.accept(event(1, 1, 0, Returned)));
        assert!(!validator.accept(event(1, 1, 0, Returned)));
        assert!(validator.accept(event(1, 3, 0, Running)));
    }

    #[test]
    fn end_is_final_even_for_an_empty_stream() {
        let mut validator = Validator::default();
        assert!(validator.accept(Message::End));
        assert!(!validator.accept(Message::End));
        for phase in [Running, Returned, Failed] {
            assert!(!validator.accept(event(1, 1, 0, phase)));
        }
    }

    #[test]
    fn final_id_can_finish_but_never_wraps() {
        let mut validator = Validator {
            last_id: u64::MAX - 1,
            ..Validator::default()
        };
        assert!(validator.accept(event(1, u64::MAX, 0, Running)));
        assert!(validator.accept(event(1, u64::MAX, 0, Returned)));
        for id in [0, 1, u64::MAX] {
            assert!(!validator.accept(event(1, id, 0, Running)));
        }
        assert!(validator.accept(Message::End));
    }
}
