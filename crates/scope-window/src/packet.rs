//! Fixed-width, push-only records for the Scope v2 terminal stream.
//!
//! Decode each 64-byte record with [`Packet::decode`], then check ordering
//! with one [`Stream`] per observation. No record carries a command.

// Rust guideline compliant 2026-08-12

use crate::dispatch::{Message, Phase, Validator, Visit};
use std::io;

// Tags 0 through 3 belong to dispatch. Totals use five presence bits in
// payload order, followed by the plan flag. All words are big-endian.
const TOTALS: u8 = 4;
const PLAN: u8 = 1 << 5;

/// Cumulative session measurements, with unknown values distinct from measured zeros.
#[derive(Default, Clone, Copy, Debug, PartialEq)]
pub struct Totals {
    /// Number of calls observed.
    pub calls: u64,
    /// Total input tokens, including cache reads and writes.
    pub input: Option<u64>,
    /// Total output tokens.
    pub output: Option<u64>,
    /// Input tokens read from cache.
    pub cached: Option<u64>,
    /// Input tokens written to cache.
    pub written: Option<u64>,
    /// Dollar amount supplied by the meter, never inferred from counts.
    pub usd: Option<f64>,
    /// Plan flag supplied by the meter.
    pub plan: bool,
}

impl Totals {
    fn valid(self) -> bool {
        // Only positive zero is canonical on the wire.
        if self
            .usd
            .is_some_and(|v| !v.is_finite() || v.is_sign_negative())
        {
            return false;
        }
        match (self.input, self.output) {
            (None, None) => self.cached.is_none() && self.written.is_none(),
            // Sum only the known contributions for this lower bound.
            (Some(input), Some(_)) => self
                .cached
                .unwrap_or(0)
                .checked_add(self.written.unwrap_or(0))
                .is_some_and(|known| known <= input),
            _ => false,
        }
    }
}

/// One terminal stream record.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Packet {
    /// Dispatch notification and microseconds since observation started.
    Visit(Visit, u64),
    /// Cumulative snapshot between visits.
    Totals(Totals),
    /// Explicit, final end marker.
    End,
}

impl Packet {
    /// Encodes one canonical record, returning `None` for invalid fields.
    #[must_use]
    pub fn encode(self) -> Option<[u8; 64]> {
        let mut bytes = [0; 64];
        match self {
            Self::Visit(visit, micros) => {
                let header = Message::Visit(visit).encode();
                // Dispatch's encoder is unchecked; reuse its decoder's field checks.
                Message::decode(header)?;
                bytes[..21].copy_from_slice(&header);
                bytes[21..29].copy_from_slice(&micros.to_be_bytes());
            }
            Self::Totals(t) => {
                if !t.valid() {
                    return None;
                }
                bytes[0] = TOTALS;
                bytes[1] = if t.plan { PLAN } else { 0 };
                bytes[2..10].copy_from_slice(&t.calls.to_be_bytes());
                let fields = [
                    t.input,
                    t.output,
                    t.cached,
                    t.written,
                    t.usd.map(f64::to_bits),
                ];
                for (bit, field) in fields.into_iter().enumerate() {
                    if let Some(value) = field {
                        bytes[1] |= 1 << bit;
                        let offset = 10 + bit * 8;
                        bytes[offset..offset + 8].copy_from_slice(&value.to_be_bytes());
                    }
                }
            }
            Self::End => bytes[..21].copy_from_slice(&Message::End.encode()),
        }
        Some(bytes)
    }

    /// Decodes a record, rejecting malformed fields and noncanonical bytes.
    #[must_use]
    pub fn decode(bytes: [u8; 64]) -> Option<Self> {
        let packet = if bytes[0] == TOTALS {
            let flags = bytes[1];
            let words: [[u8; 8]; 6] = bytes[2..50].as_chunks::<8>().0.try_into().ok()?;
            let [calls, input, output, cached, written, usd] = words.map(u64::from_be_bytes);
            Self::Totals(Totals {
                calls,
                input: (flags & 1 != 0).then_some(input),
                output: (flags & 2 != 0).then_some(output),
                cached: (flags & 4 != 0).then_some(cached),
                written: (flags & 8 != 0).then_some(written),
                usd: (flags & 16 != 0).then_some(f64::from_bits(usd)),
                plan: flags & PLAN != 0,
            })
        } else {
            match Message::decode(bytes[..21].try_into().ok()?)? {
                Message::Visit(visit) => {
                    Self::Visit(visit, u64::from_be_bytes(bytes[21..29].try_into().ok()?))
                }
                Message::End => Self::End,
            }
        };
        // Also checks reserved flags, absent payloads, and all padding.
        (packet.encode()? == bytes).then_some(packet)
    }
}

/// Validates the order of packets for a single observation.
#[derive(Default, Debug)]
pub struct Stream {
    visits: Validator,
    last_micros: u64,
    calls: u64,
    // Snapshots are blocked while a root is active and permanently after End.
    totals_blocked: bool,
}

impl Stream {
    /// Initialize only at a trusted idle boundary following an omitted prefix.
    #[must_use]
    pub fn after(last_id: u64) -> Self {
        Self {
            visits: Validator::after(last_id),
            ..Self::default()
        }
    }

    /// Accepts one packet or returns `false` without changing state.
    #[must_use]
    pub fn accept(&mut self, packet: Packet) -> bool {
        match packet {
            Packet::Visit(visit, micros) => {
                if micros < self.last_micros || !self.visits.accept(Message::Visit(visit)) {
                    return false;
                }
                self.last_micros = micros;
                if visit.frame == 0 {
                    self.totals_blocked = visit.phase == Phase::Running;
                }
            }
            Packet::Totals(t) => {
                if self.totals_blocked || t.calls < self.calls || !t.valid() {
                    return false;
                }
                self.calls = t.calls;
            }
            Packet::End => {
                if !self.visits.accept(Message::End) {
                    return false;
                }
                self.totals_blocked = true;
            }
        }
        true
    }
}

// Drop only complete roots; a retained child never loses its caller.
const LIMIT: usize = 2048;

/// A bounded replay window of validated packets, starting at an idle boundary.
#[derive(Debug, Default)]
pub struct History {
    base: u64,
    records: std::collections::VecDeque<Packet>,
}
impl History {
    /// Start after an authenticated, omitted prefix.
    #[must_use]
    pub fn after(base: u64) -> Self {
        Self {
            base,
            records: Default::default(),
        }
    }

    /// Last visit ID omitted from this replay.
    #[must_use]
    pub fn base(&self) -> u64 {
        self.base
    }

    /// Iterate over retained records in wire order.
    pub fn records(&self) -> impl ExactSizeIterator<Item = Packet> + '_ {
        self.records.iter().copied()
    }

    /// Add one ordered, validated packet, evicting whole root groups.
    ///
    /// # Errors
    /// Returns invalid data if an open group exceeds the bounded window.
    pub fn push(&mut self, packet: Packet) -> io::Result<()> {
        self.records.push_back(packet);
        while self.records.len() > LIMIT {
            // A group starts at idle. Trim through its root return, remembering
            // every allocated ID (including nested calls) for the next reader.
            loop {
                match self.records.pop_front().ok_or(io::ErrorKind::InvalidData)? {
                    Packet::Visit(v, _) if v.phase == Phase::Running => self.base = v.id,
                    Packet::Visit(v, _) if v.frame != 0 => (),
                    _ => break,
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::Phase::{Failed, Returned, Running};
    use super::{Message, Packet, Stream, Totals, Visit};

    const ROOT: Visit = Visit {
        site: 7,
        id: 1,
        frame: 0,
        phase: Running,
    };
    const CHILD: Visit = Visit {
        site: 32,
        id: 2,
        frame: 1,
        phase: Running,
    };

    fn snapshot(calls: u64) -> Packet {
        Packet::Totals(Totals {
            calls,
            ..Totals::default()
        })
    }

    #[test]
    fn dispatch_prefix_and_elapsed_time_are_fixed() {
        for phase in [Running, Returned, Failed] {
            let visit = Visit { phase, ..CHILD };
            let packet = Packet::Visit(visit, 0x0102_0304_0506_0708);
            let mut bytes = [0; 64];
            bytes[..21].copy_from_slice(&Message::Visit(visit).encode());
            bytes[21..29].copy_from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]);
            assert_eq!(packet.encode(), Some(bytes));
            assert_eq!(Packet::decode(bytes), Some(packet));
        }
        assert_eq!(Packet::End.encode(), Some([0; 64]));
        assert_eq!(Packet::decode([0; 64]), Some(Packet::End));
        let invalid = Visit { id: 0, ..ROOT };
        assert_eq!(Packet::Visit(invalid, 0).encode(), None);
        let mut bytes = [0; 64];
        bytes[..21].copy_from_slice(&Message::Visit(invalid).encode());
        assert_eq!(Packet::decode(bytes), None);
    }

    #[test]
    fn totals_use_big_endian_words_and_preserve_unknowns() {
        let packet = Packet::Totals(Totals {
            calls: 0x0102_0304_0506_0708,
            input: Some(13),
            output: Some(0),
            cached: Some(5),
            written: Some(8),
            usd: Some(1.5),
            plan: true,
        });
        let mut bytes = [0; 64];
        bytes[..10].copy_from_slice(&[4, 63, 1, 2, 3, 4, 5, 6, 7, 8]);
        bytes[17] = 13;
        bytes[33] = 5;
        bytes[41] = 8;
        bytes[42..44].copy_from_slice(&[0x3f, 0xf8]);
        assert_eq!(packet.encode(), Some(bytes));
        assert_eq!(Packet::decode(bytes), Some(packet));
        bytes[17] = 12;
        assert_eq!(Packet::decode(bytes), None);

        for flags in 0..=u8::MAX {
            let mut bytes = [0; 64];
            bytes[0] = 4;
            bytes[1] = flags;
            let expected = (flags < 64 && matches!(flags & 15, 0 | 3 | 7 | 11 | 15)).then_some(
                Packet::Totals(Totals {
                    calls: 0,
                    input: (flags & 1 != 0).then_some(0),
                    output: (flags & 2 != 0).then_some(0),
                    cached: (flags & 4 != 0).then_some(0),
                    written: (flags & 8 != 0).then_some(0),
                    usd: (flags & 16 != 0).then_some(0.0),
                    plan: flags & 32 != 0,
                }),
            );
            assert_eq!(Packet::decode(bytes), expected, "flags {flags}");
        }
    }

    #[test]
    fn rejects_unknown_tags_padding_and_payloads_for_absent_values() {
        for tag in 5..=u8::MAX {
            let mut bytes = [0; 64];
            bytes[0] = tag;
            assert_eq!(Packet::decode(bytes), None);
        }
        for (packet, start) in [
            (Packet::End, 1),
            (Packet::Visit(ROOT, 0), 29),
            (snapshot(0), 10),
        ] {
            for offset in start..64 {
                let mut bytes = packet.encode().unwrap();
                bytes[offset] = 1;
                assert_eq!(Packet::decode(bytes), None, "{packet:?} byte {offset}");
            }
        }
    }

    #[test]
    fn invalid_measurements_never_advance_the_call_count() {
        let mut stream = Stream::default();
        let unknown = Totals {
            calls: 10,
            ..Totals::default()
        };
        for (input, output, cached, written) in [
            (None, Some(0), None, None),
            (Some(5), None, None, None),
            (None, None, Some(0), None),
            (None, None, None, Some(0)),
            (Some(5), Some(0), Some(6), None),
            (Some(5), Some(0), None, Some(6)),
            (Some(u64::MAX), Some(0), Some(u64::MAX), Some(1)),
        ] {
            let packet = Packet::Totals(Totals {
                input,
                output,
                cached,
                written,
                ..unknown
            });
            assert_eq!(packet.encode(), None);
            assert!(!stream.accept(packet));
        }
        for usd in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -1.0, -0.0] {
            let packet = Packet::Totals(Totals {
                usd: Some(usd),
                ..unknown
            });
            assert_eq!(packet.encode(), None);
            assert!(!stream.accept(packet));
            let mut bytes = snapshot(10).encode().unwrap();
            bytes[1] = 16;
            bytes[42..50].copy_from_slice(&usd.to_be_bytes());
            assert_eq!(Packet::decode(bytes), None);
        }
        assert!(stream.accept(snapshot(0)));
    }

    #[test]
    fn rejection_preserves_time_nesting_ids_and_snapshot_boundaries() {
        let mut stream = Stream::default();
        let root_exit = Visit {
            phase: Returned,
            ..ROOT
        };
        let child_exit = Visit {
            phase: Failed,
            ..CHILD
        };
        assert!(stream.accept(snapshot(0)));
        assert!(stream.accept(Packet::Visit(ROOT, 4)));
        assert!(!stream.accept(snapshot(10)));
        assert!(!stream.accept(Packet::Visit(CHILD, 3)));
        assert!(stream.accept(Packet::Visit(CHILD, 4)));
        assert!(!stream.accept(Packet::Visit(root_exit, 100)));
        assert!(!stream.accept(Packet::End));
        assert!(stream.accept(Packet::Visit(child_exit, 5)));
        assert!(!stream.accept(snapshot(10)));
        assert!(!stream.accept(Packet::Visit(root_exit, 4)));
        assert!(stream.accept(Packet::Visit(root_exit, 5)));
        assert!(stream.accept(snapshot(2)));
        assert!(!stream.accept(snapshot(1)));
        // The rejected snapshot cannot lower the threshold for a retry.
        assert!(!stream.accept(snapshot(1)));
        assert!(stream.accept(snapshot(2)));
        let next = Visit { id: 3, ..ROOT };
        assert!(!stream.accept(Packet::Visit(next, 0)));
        assert!(stream.accept(Packet::End));
        assert!(!stream.accept(Packet::Visit(next, 6)));
        assert!(!stream.accept(snapshot(3)));
        assert!(!stream.accept(Packet::End));
    }
}

#[test]
fn telemetry_receipt() {
    let t = |calls, input, output, cached, written| {
        Packet::Totals(Totals {
            calls,
            input,
            output,
            cached,
            written,
            ..Totals::default()
        })
    };
    let v = |id, frame, phase, us| {
        Packet::Visit(
            Visit {
                id,
                frame,
                phase,
                site: if frame == 0 { 7 } else { 32 },
            },
            us,
        )
    };
    use Phase::{Returned, Running};
    let trace = [
        t(0, None, None, None, None),
        v(1, 0, Running, 100),
        t(1, Some(40), Some(2), Some(8), Some(0)),
        v(2, 1, Running, 99),
        v(2, 1, Running, 103),
        v(2, 1, Returned, 105),
        v(1, 0, Returned, 110),
        t(1, Some(40), Some(2), Some(0), Some(0)),
        t(2, Some(40), Some(2), Some(30), Some(11)),
        t(0, None, None, None, None),
        t(2, None, None, Some(0), None),
        t(2, Some(40), None, None, None),
        t(2, Some(40), Some(2), Some(8), Some(0)),
        v(3, 0, Running, 109),
        v(3, 0, Running, 110),
        Packet::End,
        v(3, 0, Returned, 120),
        t(3, Some(40), Some(2), None, None),
        Packet::End,
        v(4, 0, Running, 121),
        t(3, Some(40), Some(2), Some(8), Some(0)),
    ];
    let mut stream = Stream::default();
    let rows: Vec<_> = trace
        .into_iter()
        .enumerate()
        .map(|(i, p)| {
            [
                i + 1,
                usize::from(
                    p.encode()
                        .and_then(Packet::decode)
                        .is_some_and(|q| stream.accept(q)),
                ),
            ]
        })
        .collect();
    assert_eq!(rows[18], [19, 1]);
    if let Some(dir) = std::env::var_os("SCOPE_TEST_RECEIPTS") {
        let file =
            std::fs::File::create_new(std::path::Path::new(&dir).join("scopeTelemetry.json"))
                .unwrap();
        serde_json::to_writer(file, &rows).unwrap();
    }
}
