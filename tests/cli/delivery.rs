//! Exercise delivery authority in the interpreter, independently of CLI journal replay.

// Rust guideline compliant 2026-08-12

use sigil_runtime::text::{self, Action, Adapter, Observation, VisitPhase};

const GRAPH: &str = include_str!("../../benchmarks/sigil/coder.sgl");

#[derive(Default)]
struct Host {
    skip: bool,
    sends: u64,
    deliveries: u64,
    callbacks: Vec<u64>,
}

impl Adapter for Host {
    fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
        Ok(match action {
            Action::AutomaticGate => Observation::Skip,
            Action::Decode => Observation::Final,
            Action::Finish => Observation::Answer("answer".into()),
            Action::Begin => {
                self.callbacks.push(3);
                Observation::Ready
            }
            Action::Send { .. } => {
                self.sends += 1;
                self.callbacks.push(4);
                Observation::Ready
            }
            Action::FinishView => {
                self.callbacks.push(1);
                Observation::Ready
            }
            Action::DeliverNext => {
                self.deliveries += 1;
                self.callbacks.push(2);
                if self.skip {
                    Observation::Skip
                } else {
                    Observation::Delivered
                }
            }
            _ => Observation::Ready,
        })
    }
}

#[test]
fn interpreter_delivery_window() {
    let early = GRAPH.replace(
        "finish.final      -> final",
        "finish.final -> queue when host.turn_limit < 3\n    finish.final -> final otherwise",
    );
    let revoke = GRAPH.replace(
        "node queue",
        "node smaller : BeginTurn { session = open.session, limit = 1 }\n    node queue",
    ).replace("final.ready       -> queue", "final.ready -> smaller\n    smaller.ready -> fail Unexpected\n    smaller.exhausted -> queue");
    let stale = GRAPH
        .replace(
            "node queue",
            "node other : OpenSession { task = input.task }\n    node queue",
        )
        .replace(
            "final.ready       -> queue",
            "final.ready -> other\n    other.ready -> queue",
        )
        .replace(
            "DeliverNext { session = open.session }",
            "DeliverNext { session = other.session }",
        );
    let mut rows = Vec::new();
    for (case, source) in [
        GRAPH.into(),
        GRAPH.into(),
        GRAPH.into(),
        early,
        GRAPH.replace("queue.delivered   -> turn", "queue.delivered -> queue"),
        GRAPH.replace("queue.delivered   -> turn", "queue.delivered -> ask"),
        GRAPH.replace(
            "final.ready       -> queue",
            "final.ready -> final when host.turn_limit < 3\n    final.ready -> queue otherwise",
        ),
        revoke,
        stale,
    ]
    .into_iter()
    .enumerate()
    {
        let program = sigil_lang::load(&source).unwrap_or_else(|e| panic!("case {case}: {e:?}"));
        let mut host = Host {
            skip: case == 2,
            ..Host::default()
        };
        let mut visits = Vec::new();
        let report = text::execute_observed(
            &program,
            "Coder",
            "begin".into(),
            if case == 1 { 1 } else { 2 },
            &mut host,
            &mut |agent, site, id, frame, phase| {
                visits.push((agent.to_owned(), site.to_owned(), id, frame, phase));
            },
        );
        // Check outside the observer: a callback panic disables notifications.
        assert_eq!(
            report.exit(),
            if case < 3 { "success" } else { "SG103" },
            "case {case}"
        );
        let mut row = vec![
            case as u64,
            u64::from(report.exit() == "success"),
            host.sends,
            host.deliveries,
        ];
        assert!(!visits.is_empty());
        let (pairs, incomplete) = visits.as_chunks::<2>();
        assert!(incomplete.is_empty(), "incomplete visit notification pair");
        for (index, pair) in pairs.iter().enumerate() {
            let (agent, site, id, frame, phase) = &pair[0];
            assert_eq!(
                (agent.as_str(), *id, *frame, *phase),
                ("Coder", index + 1, 0, VisitPhase::Running)
            );
            let (name, end, number, caller, status) = &pair[1];
            assert_eq!((name, end, number, caller), (agent, site, id, frame));
            assert_ne!(*status, VisitPhase::Running);
            let code = match site.as_str() {
                "final" => 1,
                "queue" => 2,
                "turn" => 3,
                "ask" => 4,
                "smaller" => 5,
                "other" => 6,
                _ => continue,
            };
            row.extend([code, *id as u64, u64::from(*status == VisitPhase::Returned)]);
        }
        row.push(0);
        row.extend(host.callbacks);
        rows.push(row);
    }
    super::design::observe("deliveryWindow.json", &rows);
}
