// Rust guideline compliant 2026-08-12

use crate::text::{self, Action, Adapter, Observation, VisitPhase};
use crate::{Input, Reply, Script, execute, execute_observed};
use VisitPhase::{Failed, Returned, Running};

const NESTED: &str = include_str!("../../../benchmarks/sigil/nested-retry.sgl");

fn input() -> Input {
    Input::Prompt("task".into())
}

fn script(answer: bool) -> Script {
    Script {
        grants: vec!["model".into()],
        turn_limit: 1,
        replies: answer.then_some(Reply::Answer).into_iter().collect(),
        ..Script::default()
    }
}

#[test]
fn nested_visits_close_inside_out_without_changing_scripted_reports() {
    let program = sigil_lang::load(NESTED).unwrap();
    let entry = Some("NestedRetry");
    for (answer, exit, terminal) in [
        (true, "success", Returned),
        (false, "ScriptExhausted", Failed),
    ] {
        let plain = execute(&program, entry, input(), script(answer));
        let mut events = Vec::new();
        let observed = execute_observed(
            &program,
            entry,
            input(),
            script(answer),
            &mut |agent, site, id, frame, phase| {
                events.push((format!("{agent}.{site}"), id, frame, phase));
            },
        );
        assert_eq!(observed.exit(), exit);
        assert_eq!(
            serde_json::to_vec(&observed).unwrap(),
            serde_json::to_vec(&plain).unwrap()
        );
        let mut expected = vec![
            ("NestedRetry.open", 1, 0, Running),
            ("NestedRetry.open", 1, 0, Returned),
            ("NestedRetry.turn", 2, 0, Running),
            ("NestedRetry.turn", 2, 0, Returned),
            ("NestedRetry.invoke", 3, 0, Running),
            ("Fetch.view", 4, 3, Running),
            ("Fetch.view", 4, 3, Returned),
            ("Fetch.request", 5, 3, Running),
            ("RequestText.ask", 6, 5, Running),
            ("RequestText.ask", 6, 5, terminal),
            ("Fetch.request", 5, 3, terminal),
            ("NestedRetry.invoke", 3, 0, terminal),
        ];
        if answer {
            expected.extend([
                ("NestedRetry.classify", 7, 0, Running),
                ("NestedRetry.classify", 7, 0, Returned),
                ("NestedRetry.finish", 8, 0, Running),
                ("NestedRetry.finish", 8, 0, Returned),
            ]);
        }
        let actual: Vec<_> = events
            .iter()
            .map(|(name, id, frame, phase)| (name.as_str(), *id, *frame, *phase))
            .collect();
        assert_eq!(actual, expected);
    }
}

#[test]
fn observer_panic_does_not_interrupt_scripted_execution() {
    let program = sigil_lang::load(NESTED).unwrap();
    let entry = Some("NestedRetry");
    let plain = execute(&program, entry, input(), script(true));
    let mut calls = 0;
    let report = execute_observed(
        &program,
        entry,
        input(),
        script(true),
        &mut |_, _, _, _, _| {
            calls += 1;
            panic!("observer unavailable");
        },
    );
    assert_eq!(calls, 1);
    assert_eq!(
        serde_json::to_vec(&report).unwrap(),
        serde_json::to_vec(&plain).unwrap()
    );
}

#[test]
fn adapter_notifications_bracket_dispatch_and_cannot_replace_its_error() {
    use std::cell::RefCell;
    struct Host<'a>(&'a RefCell<Vec<Option<VisitPhase>>>);
    impl Adapter for Host<'_> {
        fn perform(&mut self, _: Action<'_>) -> Result<Observation, &'static str> {
            self.0.borrow_mut().push(None);
            Err("OpenFailed")
        }
    }

    let program = sigil_lang::load(NESTED).unwrap();
    for (panic_on_visit, expected) in [
        (false, vec![Some(Running), None, Some(Failed)]),
        (true, vec![Some(Running), None]),
    ] {
        let events = RefCell::new(Vec::new());
        let report = text::execute_observed(
            &program,
            "NestedRetry",
            "task".into(),
            1,
            &mut Host(&events),
            &mut |_, _, _, _, phase| {
                events.borrow_mut().push(Some(phase));
                assert!(!panic_on_visit, "observer unavailable");
            },
        );
        assert_eq!(report.exit(), "OpenFailed");
        assert_eq!(report.visits[0].outcome, "failed");
        assert_eq!(events.into_inner(), expected);
    }
}

// Observe bound arguments and both sides of the original dispatch, including
// errors. Only this test arms the per-Run observer; no global or thread state.
pub(crate) mod handles {
    use crate::{
        Fields, Frame, Host, Input, Profile, Script, Value,
        text::{Action, Adapter, Observation, SummaryOp, ToolGrant},
    };
    use std::{cell::Cell, rc::Rc};

    const GRAPH: &str = include_str!("../../../benchmarks/sigil/coder.sgl");
    const KINDS: [&str; 7] = [
        "OpenSession",
        "BeginTurn",
        "Prepare",
        "SendAttempt",
        "FinishTurn",
        "FinishView",
        "DeliverNext",
    ];

    pub(crate) struct Trace {
        case: u64,
        callback: Rc<Cell<Option<u64>>>,
        rows: Vec<Vec<u64>>,
    }
    pub(crate) struct Cut {
        row: Vec<u64>,
        owner: Option<usize>,
        prior: u64,
    }

    fn relation<T: Eq>(value: Option<T>, reference: Option<T>) -> u64 {
        if value.is_none() {
            0
        } else if value == reference {
            1
        } else {
            2
        }
    }
    fn state(h: &Host<'_>, owner: Option<usize>) -> [u64; 4] {
        [
            relation(h.active, owner),
            relation(h.pending_view, Some(h.turns)),
            relation(h.pending_delivery, owner),
            relation(
                (h.delivered_through != 0).then_some(h.delivered_through),
                Some(h.turns),
            ),
        ]
    }
    impl Trace {
        pub(crate) fn before(
            &self,
            id: usize,
            node: &sigil_lang::Node,
            frame: &Frame<'_>,
            args: &Fields<'_>,
            h: &Host<'_>,
        ) -> Option<Cut> {
            let op = KINDS.iter().position(|&k| k == node.kind)? as u64 + 1;
            let owner = match frame.0.get("open").and_then(|p| p.get("session")) {
                Some(Value::Session(s)) => Some(*s),
                None if id == 1 => None,
                _ => panic!("lost open.session"),
            };
            // Use the actual selected producer port, including the foreign
            // session or earlier view in a challenged graph.
            let mut bindings = [0; 4];
            for (&name, v) in args {
                if !matches!(name, "turn" | "view" | "session") {
                    continue;
                }
                let sigil_lang::Expr::Port(port) = &node.bindings[name] else {
                    panic!("expected port")
                };
                match (v, frame.read(port).unwrap()) {
                    (Value::Session(i), Value::Session(j)) if i == j => {
                        bindings[0] = relation(Some(*i), owner)
                    }
                    (Value::Turn(t), Value::Turn(u)) if t == u => {
                        bindings[1] = relation(Some(*t), Some(h.turns))
                    }
                    (Value::View(t, i), Value::View(u, j)) if (t, i) == (u, j) => {
                        bindings[2] = relation(Some(*t), Some(h.turns));
                        bindings[3] = relation(Some(*i), Some(h.views));
                    }
                    _ => panic!("port identity changed"),
                }
            }
            let prior = match op {
                1 => h.blanks.len() as u64,
                2 => h.turns,
                3 => h.views as u64,
                4 => h.calls as u64,
                _ => 0,
            };
            assert!(self.callback.replace(Some(0)).is_none());
            let mut row = vec![self.case, id as u64, op, 0, 0];
            row.extend(bindings);
            row.push(u64::from(op == 7 && h.turns < h.turn_limit));
            row.extend(state(h, owner));
            if let Some(last) = self.rows.last() {
                assert_eq!(last[14..18], row[10..14], "state changed between cuts");
            }
            Some(Cut { row, owner, prior })
        }

        pub(crate) fn after(
            &mut self,
            cut: Cut,
            h: &Host<'_>,
            result: &Result<(&str, Fields<'_>), &str>,
        ) {
            let Cut {
                mut row,
                owner,
                prior,
            } = cut;
            let op = row[2];
            let ports = match result {
                Ok((label, p)) => {
                    row[3] = match *label {
                        "ready" => 1,
                        "returned" => 2,
                        "final" => 3,
                        "delivered" => 4,
                        "done" => 5,
                        _ => panic!("unexpected label"),
                    };
                    Some(p)
                }
                Err("SG103") => {
                    row[3] = 103;
                    None
                }
                Err(_) => panic!("unexpected rejection"),
            };
            row[4] = self.callback.take().unwrap();
            row.extend(state(h, owner));
            let bound = match (op, ports) {
                (_, None) => false,
                (1, Some(p)) => {
                    matches!(p["session"],Value::Session(s) if s as u64 == prior && h.blanks.len()==s+1 && Some(s)!=owner)
                }
                (2, Some(p)) => {
                    matches!(p["current"],Value::Turn(t) if t==prior+1 && t==h.turns && h.active==owner)
                }
                (3, Some(p)) => {
                    matches!(p["view"],Value::View(t,i) if t==h.turns && i==h.views && i as u64==prior+1)
                }
                (4, Some(p)) => {
                    matches!(p["attempt"],Value::MainAttempt(t,i,None) if t==h.turns && i==h.calls && i as u64==prior+1)
                }
                (5, Some(p)) => matches!(p["answer"],Value::Answer(t,_) if t==h.turns),
                (_, Some(p)) => {
                    assert!(p.is_empty());
                    false
                }
            };
            row.push(bound.into());
            assert_eq!(bound, op <= 5 && ports.is_some());
            assert_eq!(
                row[4],
                if ports.is_none() || (op == 7 && row[9] == 0) {
                    0
                } else {
                    op
                }
            );
            assert_eq!(row.len(), 19);
            self.rows.push(row);
        }
    }

    #[derive(Default)]
    struct Goal {
        callback: Rc<Cell<Option<u64>>>,
        sends: usize,
        tools: u8,
    }
    impl Adapter for Goal {
        fn tool_grant(&self) -> ToolGrant {
            ToolGrant::Goal
        }
        fn perform(&mut self, action: Action<'_>) -> crate::Step<Observation> {
            use Observation::*;
            let (tag, answer) = match action {
                Action::Open("") => (1, Ready),
                Action::Begin => (2, Ready),
                Action::Prepare => (3, Ready),
                Action::Send {
                    grant: ToolGrant::Goal,
                } => {
                    self.sends += 1;
                    assert!(self.sends <= 2);
                    (4, Ready)
                }
                Action::Finish if self.sends == 1 => (5, Answer("progress".into())),
                Action::Finish if self.tools == 2 => (5, GoalStopped("complete".into())),
                Action::FinishView => (6, Ready),
                Action::DeliverNext if self.sends == 1 => (7, Delivered),
                Action::DeliverNext if self.tools == 2 => (7, Skip),
                Action::Summary(SummaryOp::Measure) => (0, Blocked),
                Action::Decode if self.sends == 1 => (0, Final),
                Action::Decode if self.sends == 2 => (0, Tools),
                Action::Reserve {
                    grant: ToolGrant::Goal,
                } if self.sends == 2 && self.tools == 0 => {
                    self.tools = 1;
                    (0, Ready)
                }
                Action::Perform {
                    grant: ToolGrant::Goal,
                } if self.tools == 1 => {
                    self.tools = 2;
                    (0, Ready)
                }
                Action::PrepareEdit
                | Action::CheckCost
                | Action::DrainSteering { .. }
                | Action::AutomaticGate
                | Action::BeforeRequest
                | Action::ProjectionGuard
                | Action::DrainContinuations
                | Action::Accept => (0, Ready),
                _ => panic!("unexpected action or grant"),
            };
            // Arm only inside a sampled primitive. A stray unselected action
            // there must not be confused with no callback on a rejection.
            if let Some(prior) = self.callback.get() {
                assert_eq!(prior, 0);
                assert_ne!(tag, 0);
                self.callback.set(Some(tag));
            }
            Ok(answer)
        }
    }

    fn source(case: u64) -> String {
        let mut s = GRAPH.to_owned();
        let mut edit = |from: &str, to: &str| {
            assert_eq!(s.matches(from).count(), 1);
            s = s.replacen(from, to, 1);
        };
        const FINAL: &str = "final.ready       -> queue";
        const NEXT: &str = "queue.delivered   -> turn";
        match case {
            0 | 1 => (),
            2 => edit(
                "finish.final      -> final",
                "finish.final -> queue when host.turn_limit < 3\n    finish.final -> final otherwise",
            ),
            3 => edit(
                FINAL,
                "final.ready -> final when host.turn_limit < 3\n    final.ready -> queue otherwise",
            ),
            4 => edit(NEXT, "queue.delivered -> queue"),
            5 => edit(NEXT, "queue.delivered -> ask"),
            6 | 7 => {
                edit(
                    "node queue",
                    "node other : OpenSession { task = input.task }\n    node queue",
                );
                edit(FINAL, "final.ready -> other\n    other.ready -> queue");
                if case == 6 {
                    edit(
                        "DeliverNext { session = open.session }",
                        "DeliverNext { session = other.session }",
                    );
                }
            }
            8 | 9 => {
                edit(
                    "node fit ",
                    "node again : Prepare { turn = turn.current, policy = host.context_policy }\n    node fit ",
                );
                edit(
                    "context.ready     -> fit",
                    "context.ready -> again\n    again.ready -> fit",
                );
                assert_eq!(s.matches("view = context.view").count(), 5);
                s = s.replace("view = context.view", "view = again.view");
                if case == 8 {
                    let fresh = "SendAttempt { turn = turn.current, view = again.view,";
                    assert_eq!(s.matches(fresh).count(), 1);
                    s = s.replace(
                        fresh,
                        "SendAttempt { turn = turn.current, view = context.view,",
                    );
                }
            }
            _ => unreachable!(),
        }
        s
    }

    #[test]
    fn private_handles() {
        let mut rows = Vec::new();
        for (case, count) in [13, 7, 6, 7, 8, 8, 8, 15, 5, 15].into_iter().enumerate() {
            let case = case as u64;
            let program = sigil_lang::load(&source(case)).unwrap();
            let turns = match case {
                1 => 1,
                2 | 3 => 2,
                _ => 3,
            };
            let script = Script {
                profile: Profile::Full,
                grants: vec!["model".into()],
                turn_limit: u64::from(turns),
                activation_limit: 128 * turns as usize,
                ..Script::default()
            };
            let mut goal = Goal::default();
            let callback = goal.callback.clone();
            let mut trace = None;
            let report = crate::with_host(&program, script, Some(&mut goal), None, |run| {
                run.handles = Some(Trace {
                    case,
                    callback,
                    rows: Vec::new(),
                });
                let result = run.start(Some("Coder"), Input::Prompt(String::new()));
                trace = run.handles.take();
                result
            });
            let trace = trace.unwrap();
            // A second run of the ordinary, unarmed entry must agree exactly.
            let plain = crate::text::execute(
                &program,
                "Coder",
                String::new(),
                turns,
                &mut Goal::default(),
            );
            assert!(serde_json::to_vec(&report).unwrap() == serde_json::to_vec(&plain).unwrap());
            let success = matches!(case, 0 | 1 | 7 | 9);
            assert_eq!(report.exit(), if success { "success" } else { "SG103" });
            assert_eq!(report.succeeded(), success);
            assert_eq!(report.calls, goal.sends);
            assert_eq!(
                goal.sends,
                match case {
                    0 | 7 | 9 => 2,
                    8 => 0,
                    _ => 1,
                }
            );
            assert_eq!(trace.rows.len(), count);
            assert!(trace.callback.get().is_none());
            for r in &trace.rows {
                let visit = &report.visits[r[1] as usize - 1];
                assert_eq!(
                    (visit.id as u64, visit.frame, visit.agent),
                    (r[1], 0, "Coder")
                );
                assert_eq!(
                    program.agents()["Coder"].nodes[visit.site].kind,
                    KINDS[r[2] as usize - 1]
                );
                assert_eq!(
                    visit.outcome,
                    ["failed", "ready", "returned", "final", "delivered", "done"]
                        [if r[3] == 103 { 0 } else { r[3] as usize }]
                );
                // Active, pending view, pending delivery, delivered-through.
                let (pre, post) = (&r[10..14], &r[14..18]);
                if r[2] != 2 && r[3] != 4 {
                    assert_eq!(pre[3], post[3]);
                }
                match r[2] {
                    1 => assert_eq!(pre, post),
                    2 => {
                        assert_eq!(r[5], 1);
                        assert_eq!(pre[..3], [0, 0, 0]);
                        assert_eq!(post[..3], [1, 0, 0]);
                        assert!(matches!((pre[3], post[3]), (0, 0) | (1, 2)));
                    }
                    3 => assert_eq!((r[6], pre[0]), (1, 1)),
                    4 => {
                        assert_eq!(r[6..8], [1, 1]);
                        assert_eq!(r[8], if case == 8 { 2 } else { 1 });
                        assert_eq!(pre[0], u64::from(case != 5 || r[3] != 103));
                    }
                    5 => {
                        assert_eq!(pre[..3], [1, 0, 0]);
                        assert_eq!(post[..3], [0, 1, 1]);
                    }
                    6 => {
                        assert_eq!(r[6..9], [1, 1, 1]);
                        assert_eq!(pre[..3], [0, u64::from(r[3] != 103), 1]);
                        assert_eq!(post[..3], [0, 0, 1]);
                    }
                    7 => {
                        let early = u64::from(case == 2);
                        assert_eq!(r[5], if case == 6 { 2 } else { 1 });
                        assert_eq!(pre[..3], [0, early, u64::from(pre[3] != 1)]);
                        assert_eq!(post[..3], [0, early, early]);
                        if r[3] == 4 {
                            assert_eq!((pre[3], post[3]), (0, 1));
                        }
                    }
                    _ => unreachable!(),
                }
            }
            let last = trace.rows.last().unwrap();
            assert_eq!(last[1] as usize, report.visits.len());
            assert_eq!(last[3], if success { 5 } else { 103 });
            rows.extend(trace.rows);
        }
        if let Some(root) = std::env::var_os("SIGIL_TEST_RECEIPTS") {
            assert!(!root.is_empty());
            let path = std::path::PathBuf::from(root).join("privateHandles.json");
            let file = std::fs::File::create_new(path).unwrap();
            serde_json::to_writer(file, &rows).unwrap();
        }
    }
}

/// A goal that always continues can use every admitted turn. The last one
/// returns its answer instead of failing at the visit ceiling.
#[test]
fn endless_goal_reaches_the_largest_turn_bound() {
    struct Host(u32);
    impl Adapter for Host {
        fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
            Ok(match action {
                Action::Begin => {
                    self.0 += 1;
                    Observation::Ready
                }
                Action::AutomaticGate => Observation::Skip,
                Action::Decode => Observation::Final,
                Action::Finish => Observation::Answer("progress".into()),
                Action::DeliverNext => Observation::Delivered,
                _ => Observation::Ready,
            })
        }
    }

    let program = sigil_lang::load(include_str!("../../../benchmarks/sigil/coder.sgl")).unwrap();
    // One opening visit, then 16 per continuation.
    for (turns, visits) in [(512, 8_193), (text::MAX_TURNS, 1_048_577)] {
        let mut host = Host(0);
        let report = text::execute(&program, "Coder", "task".into(), turns, &mut host);
        assert_eq!(
            (report.exit(), host.0, report.visits.len()),
            ("success", turns, visits)
        );
    }
}

// True interpreter fuel, independent of the three-turn allowance. The
// adapter never sees the limit, visit IDs or observer state as control inputs.
const MIXED_GRAPH: &str = include_str!("../../../benchmarks/sigil/coder.sgl");
const MIXED_SITES: &[&str] = &[
    "open", "turn", "edit", "budget", "drain", "gate", "auto", "measure", "recheck", "progress",
    "context", "fit", "ask", "prior", "decode", "accept", "classify", "finish", "tail", "final",
    "queue", "reserve", "tools",
];
const MIXED_LABELS: &[&str] = &[
    "ready",
    "allowed",
    "skip",
    "returned",
    "drained",
    "valid",
    "final",
    "delivered",
    "done",
    "failed",
    "probe",
    "fits",
    "tools",
    "durable",
    "completed",
];

fn mixed_code(names: &[&str], name: &str) -> u64 {
    names
        .iter()
        .position(|&s| s == name)
        .map_or(0, |i| i as u64 + 1)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MixedMark {
    Visit(usize, usize, u64, u64, VisitPhase),
    Enter(u64),
    Accepted { delivered: bool },
}

// The adapter API carries no payload or batch length. Script exactly one
// goal completion and require its ordered reservation and performance.
#[derive(Debug, PartialEq, Eq)]
enum MixedUpdate {
    Absent,
    Decoded,
    Reserved,
    Performed,
    Settled,
}

struct MixedAdapter<'a> {
    log: &'a std::cell::RefCell<Vec<MixedMark>>,
    sends: usize,
    update: MixedUpdate,
}

impl Adapter for MixedAdapter<'_> {
    fn tool_grant(&self) -> text::ToolGrant {
        text::ToolGrant::Goal
    }

    fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
        // Use DeliveryProbe action IDs, plus measure, reserve and perform.
        let code = match &action {
            Action::Open("") => 1,
            Action::Begin => 2,
            Action::PrepareEdit => 3,
            Action::CheckCost => 4,
            Action::DrainSteering { first } => {
                assert_eq!(*first, self.sends == 0);
                5
            }
            Action::AutomaticGate => 6,
            Action::BeforeRequest => 7,
            Action::Prepare => 8,
            Action::ProjectionGuard => 9,
            Action::Send {
                grant: text::ToolGrant::Goal,
            } => 10,
            Action::DrainContinuations => 11,
            Action::Decode => 12,
            Action::Accept => 13,
            Action::Finish => 14,
            Action::FinishView => 15,
            Action::DeliverNext => 16,
            Action::Summary(text::SummaryOp::Measure) => 17,
            Action::Reserve {
                grant: text::ToolGrant::Goal,
            } => 18,
            Action::Perform {
                grant: text::ToolGrant::Goal,
            } => 19,
            _ => panic!("unexpected mixed action or grant"),
        };

        self.log.borrow_mut().push(MixedMark::Enter(code));
        let observation = match action {
            Action::Summary(text::SummaryOp::Measure) => Observation::Blocked,
            Action::Send { .. } => {
                self.sends += 1;
                assert!(self.sends <= 2);
                Observation::Ready
            }
            Action::Decode if self.sends == 1 => Observation::Final,
            Action::Decode => {
                assert_eq!(self.sends, 2);
                assert_eq!(self.update, MixedUpdate::Absent);
                self.update = MixedUpdate::Decoded;
                Observation::Tools
            }
            Action::Reserve { .. } => {
                assert_eq!(self.update, MixedUpdate::Decoded);
                self.update = MixedUpdate::Reserved;
                Observation::Ready
            }
            Action::Perform { .. } => {
                assert_eq!(self.update, MixedUpdate::Reserved);
                self.update = MixedUpdate::Performed;
                Observation::Ready
            }
            Action::Finish if self.sends == 1 => Observation::Answer("progress".into()),
            Action::Finish => {
                assert_eq!(self.sends, 2);
                assert_eq!(self.update, MixedUpdate::Performed);
                self.update = MixedUpdate::Settled;
                Observation::GoalStopped("complete".into())
            }
            Action::DeliverNext if self.sends == 1 => Observation::Delivered,
            Action::DeliverNext => {
                assert_eq!(self.update, MixedUpdate::Settled);
                Observation::Skip
            }
            _ => Observation::Ready,
        };
        self.log.borrow_mut().push(MixedMark::Accepted {
            delivered: matches!(observation, Observation::Delivered),
        });
        Ok(observation)
    }
}

fn mixed_run<'a>(
    program: &'a sigil_lang::Program,
    cap: usize,
    observe: bool,
) -> (crate::Report<'a>, Vec<MixedMark>) {
    let log = std::cell::RefCell::new(Vec::with_capacity(160));
    let mut host = MixedAdapter {
        log: &log,
        sends: 0,
        update: MixedUpdate::Absent,
    };
    let mut observer = |agent: &str, site: &str, id: usize, frame: usize, phase: VisitPhase| {
        // The observer is passive. Validate completeness after execution since
        // an unwinding observer would disable notifications, not dispatch.
        let agent = mixed_code(&["Coder", "CompactContext"], agent);
        let site = mixed_code(MIXED_SITES, site);
        log.borrow_mut()
            .push(MixedMark::Visit(id, frame, agent, site, phase));
    };
    let script = Script {
        profile: crate::Profile::Full,
        grants: vec!["model".into()],
        turn_limit: 3,
        activation_limit: cap,
        ..Script::default()
    };
    let report = crate::with_host(
        program,
        script,
        Some(&mut host),
        if observe { Some(&mut observer) } else { None },
        |run| {
            let result = run.start(Some("Coder"), Input::Prompt(String::new()));
            // Inspect the actual host before with_host consumes it. In particular
            // stopping before queue does not take pending_delivery.
            let h = &run.host;
            assert_eq!(h.blanks.len(), usize::from(cap > 0));
            assert_eq!(h.turns, u64::from(cap >= 2) + u64::from(cap >= 21));
            assert_eq!(h.turn_limit, if cap >= 2 { 3 } else { 0 });
            assert_eq!(h.views, usize::from(cap >= 11) + usize::from(cap >= 30));
            assert_eq!(h.active, matches!(cap, 2..=17 | 21..=38).then_some(0));
            assert_eq!(h.pending_view, matches!(cap, 18 | 39).then_some(h.turns));
            assert_eq!(
                h.pending_delivery,
                matches!(cap, 18..=19 | 39..=40).then_some(0)
            );
            assert_eq!(h.delivered_through, u64::from(cap >= 20));
            result
        },
    );
    assert_eq!(host.sends, report.calls);
    assert_eq!(
        host.update,
        match cap {
            0..=33 => MixedUpdate::Absent,
            34..=36 => MixedUpdate::Decoded,
            37 => MixedUpdate::Reserved,
            38 => MixedUpdate::Performed,
            _ => MixedUpdate::Settled,
        }
    );
    (report, log.into_inner())
}

// Expected sites, labels and host actions are assertions, never the receipt.
fn mixed_path() -> Vec<(&'static str, &'static str, u64)> {
    let mut path = vec![("open", "ready", 1)];
    for second in [false, true] {
        path.extend([
            ("turn", "ready", 2),
            ("edit", "ready", 3),
            ("budget", "allowed", 4),
            ("drain", "ready", 5),
            ("gate", "probe", 6),
            ("auto", "done", 0),
            ("measure", "fits", 17),
            ("recheck", "allowed", 4),
            ("progress", "ready", 7),
            ("context", "ready", 8),
            ("fit", "ready", 9),
            ("ask", "returned", 10),
            ("prior", "drained", 11),
            ("decode", "valid", 12),
            ("accept", "ready", 13),
        ]);
        if second {
            path.extend([
                ("classify", "tools", 0),
                ("reserve", "durable", 18),
                ("tools", "completed", 19),
            ]);
        } else {
            path.push(("classify", "final", 0));
        }
        path.extend([
            ("finish", "final", 14),
            ("final", "ready", 15),
            ("queue", if second { "done" } else { "delivered" }, 16),
        ]);
    }
    path
}

fn mixed_runtime_row(program: &sigil_lang::Program, cap: usize) -> Vec<u64> {
    use MixedMark::{Accepted, Enter, Visit};
    let (report, log) = mixed_run(program, cap, true);
    let (plain, actions) = mixed_run(program, cap, false);
    assert_eq!(
        serde_json::to_vec(&report).unwrap(),
        serde_json::to_vec(&plain).unwrap()
    );
    assert!(
        log.iter()
            .copied()
            .filter(|m| !matches!(m, Visit(..)))
            .eq(actions)
    );
    let exit = match report.exit() {
        "success" => 0_u64,
        "ActivationLimit" => 1,
        other => panic!("unexpected mixed exit {other} at cap {cap}"),
    };
    let path = mixed_path();
    assert_eq!(path.len(), 41);
    assert_eq!(exit, u64::from(cap < path.len()));
    assert_eq!(report.succeeded(), exit == 0);
    assert_eq!(report.output.is_some(), report.succeeded());
    if let Some(output) = &report.output {
        assert_eq!(output.len(), 1);
        assert!(matches!(output.get("answer"), Some(crate::Scalar::Text(s)) if s == "complete"));
    }
    let summary = report.summary.as_ref().unwrap();
    assert_eq!(
        serde_json::to_value(summary).unwrap(),
        serde_json::json!({"sent": 0, "reported": 0, "archives": 0})
    );
    let n = report.visits.len();
    assert_eq!(n, path.len().min(cap));

    // Join actual observer brackets and adapter entries/returns. A child must
    // finish before its parent. No event belongs to an unallocated visit.
    let mut stack = Vec::new();
    let mut started = 0;
    let mut failed = None;
    let mut pending = None;
    let mut by_id = vec![(0_u64, false); n];
    let (mut attempts, mut accepted, mut delivered, mut late) = (0_u64, 0_u64, 0_u64, 0_u64);
    for event in log {
        match event {
            Visit(id, frame, agent, site, phase) => {
                assert!(pending.is_none());
                let v = &report.visits[id - 1];
                assert_eq!((v.id, v.frame), (id, frame));
                assert_ne!(agent, 0);
                assert_ne!(site, 0);
                assert_eq!(mixed_code(&["Coder", "CompactContext"], v.agent), agent);
                assert_eq!(mixed_code(MIXED_SITES, v.site), site);
                match phase {
                    Running => {
                        started += 1;
                        assert_eq!(id, started);
                        assert_eq!(frame, stack.last().copied().unwrap_or(0));
                        stack.push(id);
                    }
                    Returned | Failed => {
                        assert_eq!(stack.pop(), Some(id));
                        assert_eq!(phase == Failed, v.outcome == "failed");
                        if phase == Failed {
                            assert!(failed.replace((id as u64, site)).is_none());
                        }
                    }
                }
            }
            Enter(code) => {
                let id = *stack.last().expect("action outside visit");
                attempts += 1;
                late += u64::from(id > cap || failed.is_some());
                assert_eq!(by_id[id - 1].0, 0);
                assert!(pending.replace((id, code)).is_none());
            }
            Accepted { delivered: more } => {
                let (id, code) = pending.take().expect("missing adapter entry");
                assert_eq!(stack.last(), Some(&id));
                assert_eq!(more, report.visits[id - 1].outcome == "delivered");
                by_id[id - 1] = (code, true);
                accepted += 1;
                delivered += u64::from(more);
            }
        }
    }
    assert!(started == n && stack.is_empty() && pending.is_none());
    // A refused child is absent. Its already admitted parent unwinds.
    let nested = matches!(cap, 7 | 26);
    assert_eq!(failed, nested.then_some((cap as u64, 7)));
    assert_eq!(late, 0);
    assert_eq!(attempts, accepted);
    let count = |code| by_id.iter().filter(|&&a| a == (code, true)).count() as u64;
    let calls = report.calls as u64;
    assert_eq!(calls, count(10));
    let reached = |id: usize| u64::from(cap >= id);
    assert_eq!(calls, reached(13) + reached(32));
    assert_eq!(count(14), reached(18) + reached(39));
    assert_eq!(count(15), reached(19) + reached(40));
    assert_eq!(count(16), reached(20) + reached(41));
    assert_eq!(delivered, reached(20));
    assert_eq!((count(18), count(19)), (reached(37), reached(38)));
    let (failed_id, failed_site) = failed.unwrap_or_default();
    let mut row = vec![
        cap as u64,
        exit,
        u64::from(report.output.is_some()),
        calls,
        n as u64,
        failed_id,
        failed_site,
        attempts,
        accepted,
        count(10),
        count(14),
        count(15),
        count(16),
        delivered,
        count(18),
        count(19),
        late,
    ];
    for (i, v) in report.visits.iter().enumerate() {
        let (action, ok) = by_id[i];
        assert_eq!(v.id, i + 1);
        assert_eq!(
            (v.site, v.outcome, action),
            if nested && v.id == cap {
                ("auto", "failed", 0)
            } else {
                path[i]
            },
            "cap={cap}, visit={}",
            v.id
        );
        assert_eq!(ok, action != 0);
        if v.site == "measure" {
            assert_eq!((v.agent, v.frame), ("CompactContext", v.id - 1));
            assert_eq!(report.visits[i - 1].site, "auto");
        } else {
            assert_eq!((v.agent, v.frame), ("Coder", 0));
        }
        let label = mixed_code(MIXED_LABELS, v.outcome);
        assert_ne!(label, 0);
        row.extend([
            v.id as u64,
            mixed_code(MIXED_SITES, v.site),
            v.frame as u64,
            label,
            action,
            u64::from(ok),
        ]);
    }
    assert_eq!(row.len(), 17 + 6 * n);
    row
}

#[test]
fn mixed_runtime() {
    let program = sigil_lang::load(MIXED_GRAPH).unwrap();
    let rows: Vec<_> = (0..=41)
        .chain([384])
        .map(|cap| mixed_runtime_row(&program, cap))
        .collect();
    let full = rows.last().unwrap();
    assert_eq!(rows[41][1..], full[1..]);
    // A refused visit has no ID or callback. Identify the omitted operation
    // by the first differing position in the observed positive control.
    for row in &rows[..41] {
        let mut prefix = full[17..row.len()].to_vec();
        if matches!(row[0], 7 | 26) {
            let parent = prefix.last_chunk_mut::<6>().unwrap();
            assert_eq!(parent[1], 7);
            parent[3] = mixed_code(MIXED_LABELS, "failed");
        }
        assert_eq!(row[17..], prefix);
        let next = &full[row.len()..row.len() + 6];
        assert_eq!(next[0], row[0] + 1);
        let (site, _, action) = mixed_path()[row[0] as usize];
        assert_eq!((next[1], next[4]), (mixed_code(MIXED_SITES, site), action));
    }
    if let Some(root) = std::env::var_os("SIGIL_TEST_RECEIPTS") {
        use std::io::Write;
        assert!(!root.is_empty(), "empty receipt directory");
        let bytes = serde_json::to_vec(&rows).unwrap();
        let path = std::path::PathBuf::from(root).join("mixedRuntime.json");
        let mut file = std::fs::File::create_new(path).expect("exclusive mixed runtime receipt");
        file.write_all(&bytes).expect("write mixed runtime receipt");
    }
}

// Independent private control, NOT the CLI run. Stop on either side of the
// second FinishView, then let DeliverNext consume the authorization and fail.
#[test]
fn late_delivery_error() {
    struct Late(usize);
    impl Adapter for Late {
        fn tool_grant(&self) -> text::ToolGrant {
            text::ToolGrant::Goal
        }
        fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
            use Observation::*;
            Ok(match action {
                Action::Open("")
                | Action::Begin
                | Action::PrepareEdit
                | Action::CheckCost
                | Action::DrainSteering { .. }
                | Action::AutomaticGate
                | Action::BeforeRequest
                | Action::Prepare
                | Action::ProjectionGuard
                | Action::Send {
                    grant: text::ToolGrant::Goal,
                }
                | Action::DrainContinuations
                | Action::Accept
                | Action::FinishView => Ready,
                Action::Summary(text::SummaryOp::Measure) => Blocked,
                Action::Decode => Final,
                Action::Finish => Answer("progress".into()),
                Action::DeliverNext => {
                    self.0 += 1;
                    if self.0 == 2 {
                        return Err("LoopbackFailure");
                    }
                    Delivered
                }
                _ => panic!("unexpected action"),
            })
        }
    }
    let program = sigil_lang::load(MIXED_GRAPH).unwrap();
    for cap in [37, 38, 39] {
        let mut adapter = Late(0);
        let script = Script {
            profile: crate::Profile::Full,
            grants: vec!["model".into()],
            turn_limit: 3,
            activation_limit: cap,
            ..Script::default()
        };
        let report = crate::with_host(&program, script, Some(&mut adapter), None, |run| {
            let result = run.start(Some("Coder"), Input::Prompt(String::new()));
            let h = &run.host;
            assert_eq!(
                (h.turns, h.turn_limit, h.views, h.calls, h.active),
                (2, 3, 2, 2, None)
            );
            assert_eq!(h.pending_view, (cap == 37).then_some(2));
            assert_eq!(h.pending_delivery, (cap < 39).then_some(0));
            assert_eq!(h.delivered_through, 1);
            result
        });
        assert_eq!(
            report.exit(),
            if cap == 39 {
                "LoopbackFailure"
            } else {
                "ActivationLimit"
            }
        );
        assert_eq!(report.visits.len(), cap);
        assert_eq!(adapter.0, 1 + usize::from(cap == 39));
        let v = report.visits.last().unwrap();
        assert_eq!(
            (v.site, v.outcome),
            [("finish", "final"), ("final", "ready"), ("queue", "failed")][cap - 37]
        );
    }
}
