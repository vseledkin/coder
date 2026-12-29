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

// Expected paths are assertions only. Receipt fields come from the report and
// notifications, not these paths. A script cannot deliver an additional prompt:
// take the real cutoff -> more -> tail edge to reach the second BeginTurn.
fn activation_path(case: u64) -> Vec<(&'static str, &'static str)> {
    let begin = [
        ("turn", "ready"),
        ("edit", "ready"),
        ("budget", "allowed"),
        ("drain", "ready"),
        ("gate", "probe"),
        ("auto", "done"),
    ];
    let prepare = [
        ("recheck", "allowed"),
        ("progress", "ready"),
        ("context", "ready"),
        ("fit", "ready"),
    ];
    let receive = [
        ("ask", "returned"),
        ("prior", "drained"),
        ("decode", "valid"),
        ("accept", "ready"),
    ];
    let mut path = vec![("open", "ready")];
    path.extend(begin);
    if case == 3 {
        path.extend([
            ("measure", "required"),
            ("plan", "ready"),
            ("check", "clear"),
            ("chunk", "available"),
            ("admit", "ready"),
            ("send", "returned"),
            ("settle", "reported"),
            ("append", "valid"),
            ("chunk", "complete"),
            ("validate", "ready"),
            ("commit", "saved"),
        ]);
    } else {
        path.push(("measure", "fits"));
        path.extend(prepare);
        path.extend(receive);
        path.extend([
            ("classify", "cutoff"),
            ("finish", "more"),
            ("tail", "ready"),
        ]);
        if case == 1 {
            path.push(("turn", "exhausted"));
            return path;
        }
        path.extend(begin);
        path.push(("measure", "fits"));
    }
    path.extend(prepare);
    if case == 2 {
        path.push(("ask", "failed"));
        return path;
    }
    path.extend(receive);
    path.extend([
        ("classify", "final"),
        ("finish", "final"),
        ("final", "ready"),
        ("queue", "done"),
    ]);
    path
}

fn activation_row(program: &sigil_lang::Program, case: u64, turns: u64, cap: usize) -> Vec<u64> {
    use serde_json::json;
    use sigil_runtime::{Input, Script};

    const AGENTS: &[&str] = &["Coder", "CompactContext"];
    const SITES: &[&str] = &[
        "open", "turn", "edit", "budget", "drain", "gate", "auto", "measure", "recheck",
        "progress", "context", "fit", "ask", "prior", "decode", "accept", "classify", "finish",
        "tail", "final", "queue", "plan", "check", "chunk", "admit", "send", "settle", "append",
        "validate", "commit",
    ];
    const OUTCOMES: &[&str] = &[
        "ready",
        "allowed",
        "probe",
        "done",
        "fits",
        "returned",
        "drained",
        "valid",
        "cutoff",
        "more",
        "final",
        "exhausted",
        "failed",
        "required",
        "clear",
        "available",
        "reported",
        "complete",
        "saved",
    ];
    let code = |names: &[&str], name: &str| {
        names
            .iter()
            .position(|&s| s == name)
            .map_or(0, |i| i as u64 + 1)
    };
    let mut host = json!({"profile":"full", "grants":["model"], "turn_limit":turns,
        "activation_limit":cap, "replies":["cutoff", "answer"]});
    if case == 2 {
        host["replies"] = json!(["cutoff"]);
    } else if case == 3 {
        host["replies"] = json!(["answer"]);
        host["summary"] = json!({"over_limit":true, "projection_fits":false, "parts":["ok"],
            "smaller":true, "transcript_matches":true});
    }
    let script = || serde_json::from_value::<Script>(host.clone()).unwrap();
    let input = || Input::Prompt("test".into());
    let mut events = Vec::with_capacity(2 * cap);
    let observed = sigil_runtime::execute_observed(
        program,
        Some("Coder"),
        input(),
        script(),
        &mut |agent, site, id, frame, phase| {
            events.push((id, frame, code(AGENTS, agent), code(SITES, site), phase));
        },
    );
    // An unwinding callback disables observation, not execution. Compare the
    // complete report against the same script without an observer as well.
    let plain = sigil_runtime::execute(program, Some("Coder"), input(), script());
    let report = serde_json::to_value(&observed).unwrap();
    assert_eq!(report, serde_json::to_value(plain).unwrap());
    let path = activation_path(case);
    let expected = if cap < path.len() {
        "ActivationLimit"
    } else {
        match case {
            1 => "TurnLimit",
            2 => "ScriptExhausted",
            _ => "success",
        }
    };
    assert_eq!(observed.exit(), expected, "case={case}, cap={cap}");
    assert_eq!(report["exit"], observed.exit());
    let exit = match observed.exit() {
        "success" => 0,
        "TurnLimit" => 2,
        "ActivationLimit" => 4,
        "ScriptExhausted" => 5,
        other => panic!("unknown exit {other}"),
    };
    let answer = report.get("output");
    assert_eq!(answer.is_some(), observed.succeeded());
    assert_eq!(
        answer.cloned(),
        (exit == 0).then(|| json!({"answer":"answer"}))
    );
    let visits = report["visits"].as_array().unwrap();
    let n = visits.len();
    assert_eq!(n, cap.min(path.len()), "case={case}, cap={cap}");
    assert_eq!(events.len(), 2 * n);

    // Match by run-wide ID, not adjacent pairs. Record absolute close ordinals
    // so an auto returning before its child cannot hide in report start order.
    let mut stack = Vec::new();
    let mut starts = 0;
    let mut ends = vec![0; n];
    for (index, (id, frame, agent, site, phase)) in events.into_iter().enumerate() {
        let v = &visits[id - 1];
        assert_eq!(v["id"], id);
        assert_eq!(v["frame"], frame);
        assert_ne!(agent, 0);
        assert_ne!(site, 0);
        assert_eq!(agent, code(AGENTS, v["agent"].as_str().unwrap()));
        assert_eq!(site, code(SITES, v["site"].as_str().unwrap()));
        if phase == VisitPhase::Running {
            starts += 1;
            assert_eq!(id, starts);
            assert_eq!(frame, stack.last().copied().unwrap_or(0));
            stack.push(id);
        } else {
            assert_eq!(stack.pop(), Some(id));
            assert_eq!(phase == VisitPhase::Failed, v["outcome"] == "failed");
            ends[id - 1] = index as u64 + 1;
        }
    }
    assert!(stack.is_empty() && starts == n);
    let calls = report["calls"].as_u64().unwrap();
    let summary = &report["summary"];
    let sent = summary["sent"].as_u64().unwrap();
    let reported = summary["reported"].as_u64().unwrap();
    let archives = summary["archives"].as_u64().unwrap();
    let mut row = vec![
        case,
        turns,
        cap as u64,
        exit,
        calls,
        u64::from(answer.is_some()),
        sent,
        reported,
        archives,
        n as u64,
    ];
    let child_return = if case == 3 {
        ("commit", "saved")
    } else {
        ("measure", "fits")
    };
    for (index, v) in visits.iter().enumerate() {
        let id = v["id"].as_u64().unwrap();
        let frame = v["frame"].as_u64().unwrap();
        let agent = v["agent"].as_str().unwrap();
        let site = v["site"].as_str().unwrap();
        let outcome = v["outcome"].as_str().unwrap();
        let (name, mut label) = path[index];
        // The parent was admitted even when there was no fuel to enter its
        // first (or next) child site. No child visit is allocated on denial.
        if name == "auto" && !path[index + 1..n].contains(&child_return) {
            label = "failed";
        }
        assert_eq!(
            (site, outcome),
            (name, label),
            "case={case}, cap={cap}, id={id}"
        );
        assert!(program.agents()[agent].nodes.contains_key(site));
        if program.agents()["CompactContext"].nodes.contains_key(name) {
            assert_eq!(agent, "CompactContext");
            assert_ne!(frame, 0);
            assert_eq!(visits[frame as usize - 1]["site"], "auto");
        } else {
            assert_eq!((agent, frame), ("Coder", 0));
        }
        let label_id = code(OUTCOMES, outcome);
        assert_ne!(label_id, 0);
        row.extend([
            id,
            code(AGENTS, agent),
            code(SITES, site),
            frame,
            label_id,
            ends[index],
        ]);
    }
    let count = |site: &str, outcome: &str| {
        visits
            .iter()
            .filter(|v| v["site"] == site && v["outcome"] == outcome)
            .count() as u64
    };
    assert_eq!(calls, count("ask", "returned"));
    assert_eq!(sent, count("send", "returned"));
    assert_eq!(reported, count("settle", "reported"));
    assert_eq!(archives, count("commit", "saved"));
    assert_eq!(row.len(), 10 + 6 * n);
    row
}

#[test]
fn full_activation_limit() {
    use sha2::{Digest, Sha256};

    // Same graph as the session admission pin, without a wrapper or edge edit.
    let revision: String = Sha256::digest(GRAPH.as_bytes())
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    assert_eq!(
        revision,
        "784672e17ee79902d5e4301810698b7fdc01a54714b2275c6db0aa1f7ef11e2c"
    );
    let program = sigil_lang::load(GRAPH).unwrap();
    let schedules: &[(u64, u64, &[usize])] = &[
        (
            0,
            2,
            &[
                0, 6, 7, 8, 12, 13, 17, 18, 19, 20, 25, 26, 30, 31, 35, 36, 37, 38, 39,
            ],
        ),
        (1, 1, &[19, 20, 38]),
        (2, 2, &[30, 31]),
        (3, 1, &[8, 12, 13, 14, 17, 18, 30]),
    ];
    let mut rows = Vec::new();
    for &(case, turns, caps) in schedules {
        for &cap in caps {
            rows.push(activation_row(&program, case, turns, cap));
        }
    }
    assert_eq!(rows.len(), 31);
    super::design::observe("fullActivationLimit.json", &rows);
}

// Keep deliveryWindow unchanged. A shared, synchronous trace distinguishes a
// failed visit from a rejection after the adapter has already been invoked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeliveryMark {
    Visit(usize, u64, VisitPhase),
    Perform(u64),
}

struct DeliveryProbe<'a> {
    host: Host,
    log: &'a std::cell::RefCell<Vec<DeliveryMark>>,
}

impl Adapter for DeliveryProbe<'_> {
    fn tool_grant(&self) -> text::ToolGrant {
        self.host.tool_grant()
    }

    fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
        let code = match &action {
            Action::Open(_) => 1,
            Action::Begin => 2,
            Action::PrepareEdit => 3,
            Action::CheckCost => 4,
            Action::DrainSteering { first } => {
                assert_eq!(*first, self.host.sends == 0);
                5
            }
            Action::AutomaticGate => 6,
            Action::BeforeRequest => 7,
            Action::Prepare => 8,
            Action::ProjectionGuard => 9,
            Action::Send { grant } => {
                assert_eq!(*grant, text::ToolGrant::Denied);
                10
            }
            Action::DrainContinuations => 11,
            Action::Decode => 12,
            Action::Accept => 13,
            Action::Finish => 14,
            Action::FinishView => 15,
            Action::DeliverNext => 16,
            _ => panic!("unexpected adapter action"),
        };
        self.log.borrow_mut().push(DeliveryMark::Perform(code));
        self.host.perform(action)
    }
}

fn delivery_variant(case: u64) -> String {
    let edit = |source: &str, from: &str, to: &str| {
        assert_eq!(source.matches(from).count(), 1, "stale anchor {from}");
        source.replacen(from, to, 1)
    };
    match case {
        0 => GRAPH.to_owned(),
        5 => edit(GRAPH, "queue.delivered   -> turn", "queue.delivered -> ask"),
        6 => edit(
            GRAPH,
            "final.ready       -> queue",
            "final.ready -> final when host.turn_limit < 3\n    final.ready -> queue otherwise",
        ),
        8 | 9 => {
            let opened = edit(
                GRAPH,
                "node queue",
                "node other : OpenSession { task = input.task }\n    node queue",
            );
            let control = edit(
                &opened,
                "final.ready       -> queue",
                "final.ready -> other\n    other.ready -> queue",
            );
            if case == 9 {
                control
            } else {
                edit(
                    &control,
                    "DeliverNext { session = open.session }",
                    "DeliverNext { session = other.session }",
                )
            }
        }
        10 | 11 => {
            let prepared = edit(
                GRAPH,
                "node fit ",
                "node again : Prepare { turn = turn.current, policy = host.context_policy }\n    node fit ",
            );
            let twice = edit(
                &prepared,
                "context.ready     -> fit",
                "context.ready -> again\n    again.ready -> fit",
            );
            // All five consumers see the new view in the positive control.
            // Vary just the guard; no new BeginTurn separates the two views.
            assert_eq!(twice.matches("view = context.view").count(), 5);
            let control = twice.replace("view = context.view", "view = again.view");
            if case == 11 {
                control
            } else {
                edit(
                    &control,
                    "ProjectionGuard { view = again.view,",
                    "ProjectionGuard { view = context.view,",
                )
            }
        }
        _ => panic!("unknown delivery case"),
    }
}

// Assertions only: (site, report outcome, adapter action or none). Numbers in
// the receipt are read back from actual visits and the interleaved trace.
fn delivery_schedule(case: u64) -> Vec<(&'static str, &'static str, u64)> {
    let mut path = vec![("open", "ready", 1)];
    for turn in 1..=2 {
        path.extend([
            ("turn", "ready", 2),
            ("edit", "ready", 3),
            ("budget", "allowed", 4),
            ("drain", "ready", 5),
            ("gate", "skip", 6),
            ("progress", "ready", 7),
            ("context", "ready", 8),
        ]);
        if matches!(case, 10 | 11) {
            path.push(("again", "ready", 8));
        }
        if case == 10 {
            path.push(("fit", "failed", 0));
            break;
        }
        path.extend([
            ("fit", "ready", 9),
            ("ask", "returned", 10),
            ("prior", "drained", 11),
            ("decode", "valid", 12),
            ("accept", "ready", 13),
            ("classify", "final", 0),
            ("finish", "final", 14),
            ("final", "ready", 15),
        ]);
        if case == 6 {
            path.push(("final", "failed", 0));
            break;
        }
        if matches!(case, 8 | 9) {
            path.push(("other", "ready", 1));
        }
        if case == 8 {
            path.push(("queue", "failed", 0));
            break;
        }
        if turn == 2 {
            path.push(("queue", "done", 0));
        } else {
            path.push(("queue", "delivered", 16));
            if case == 5 {
                path.push(("ask", "failed", 0));
                break;
            }
        }
    }
    path
}

fn delivery_failure_row(case: u64) -> Vec<u64> {
    use DeliveryMark::{Perform, Visit};
    use VisitPhase::{Failed, Returned, Running};

    const SITES: &[&str] = &[
        "open", "turn", "edit", "budget", "drain", "gate", "progress", "context", "fit", "ask",
        "prior", "decode", "accept", "classify", "finish", "final", "queue", "other", "again",
    ];
    const LABELS: &[&str] = &[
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
    ];
    let alias = |names: &[&str], value: &str| {
        names
            .iter()
            .position(|&name| name == value)
            .map_or(0, |i| i as u64 + 1)
    };
    let source = delivery_variant(case);
    // A loader error (even SG103) is not an interpreter refusal.
    let program = sigil_lang::load(&source).unwrap_or_else(|e| panic!("case {case}: {e:?}"));
    // Verify the loaded producers independently of runtime SG103. The observer
    // cannot see the private session/view values themselves.
    let nodes = &program.agents()["Coder"].nodes;
    let binding = |site: &str, key: &str, owner: &str, port: &str| {
        let sigil_lang::Expr::Port(source) = &nodes[site].bindings[key] else {
            panic!("expected a port at {site}.{key}");
        };
        assert_eq!((source.site.as_str(), source.name.as_str()), (owner, port));
    };
    binding("turn", "session", "open", "session");
    binding(
        "queue",
        "session",
        if case == 8 { "other" } else { "open" },
        "session",
    );
    binding("context", "turn", "turn", "current");
    if matches!(case, 10 | 11) {
        binding("again", "turn", "turn", "current");
        binding(
            "fit",
            "view",
            if case == 10 { "context" } else { "again" },
            "view",
        );
        for consumer in ["ask", "accept", "tail", "final"] {
            binding(consumer, "view", "again", "view");
        }
    }
    let log = std::cell::RefCell::new(Vec::with_capacity(110));
    let mut probe = DeliveryProbe {
        host: Host::default(),
        log: &log,
    };
    let report = text::execute_observed(
        &program,
        "Coder",
        "begin".into(),
        2,
        &mut probe,
        &mut |agent, site, id, frame, phase| {
            // Zero rejects unexpected agents, frames or sites outside the
            // observer. Panics inside it can disable further notifications.
            let code = if agent == "Coder" && frame == 0 {
                alias(SITES, site)
            } else {
                0
            };
            log.borrow_mut().push(Visit(id, code, phase));
        },
    );
    let exit = match report.exit() {
        "success" => 0,
        "SG103" => 103,
        other => panic!("unexpected exit {other} in case {case}"),
    };
    let data = serde_json::to_value(&report).unwrap();
    assert_eq!(data["exit"], report.exit());
    let output = data.get("output");
    assert_eq!(output.is_some(), report.succeeded());
    assert_eq!(
        output.cloned(),
        (exit == 0).then(|| serde_json::json!({"answer":"answer"}))
    );
    let visits = data["visits"].as_array().unwrap();
    let calls = data["calls"].as_u64().unwrap();
    let log = log.borrow();
    let (failed_id, failed_site, late) = log
        .iter()
        .enumerate()
        .find_map(|(index, &event)| {
            if let Visit(id, site, Failed) = event {
                Some((id as u64, site, (log.len() - index - 1) as u64))
            } else {
                None
            }
        })
        .unwrap_or_default();
    let expected = match case {
        0 | 9 | 11 => (0, 0, 0),
        5 => (103, 18, 10), // ask after delivery, without a second Begin
        6 => (103, 17, 16), // duplicate final
        8 => (103, 18, 17), // queue using other.session
        10 => (103, 10, 9), // stale view at fit
        _ => unreachable!(),
    };
    assert_eq!((exit, failed_id, failed_site), expected, "case={case}");
    assert_eq!(late, 0);
    let actions: Vec<_> = log
        .iter()
        .filter_map(|&mark| match mark {
            Perform(code) => Some(code),
            Visit(..) => None,
        })
        .collect();
    let count = |code: u64| actions.iter().filter(|&&a| a == code).count() as u64;
    assert_eq!(calls, probe.host.sends);
    assert_eq!(count(10), probe.host.sends);
    assert_eq!(count(16), probe.host.deliveries);
    let legacy: &[u64] = match case {
        5 => &[3, 4, 1, 2],
        6 | 8 => &[3, 4, 1],
        10 => &[3],
        _ => &[3, 4, 1, 2, 3, 4, 1],
    };
    assert_eq!(probe.host.callbacks.as_slice(), legacy);
    let mut row = vec![
        case,
        exit,
        u64::from(output.is_some()),
        calls,
        visits.len() as u64,
        failed_id,
        failed_site,
        actions.len() as u64,
        count(10),
        count(16),
        count(15),
        late,
    ];
    let path = delivery_schedule(case);
    assert_eq!(visits.len(), path.len());
    let mut marks = log.iter().copied();
    for (i, v) in visits.iter().enumerate() {
        let id = v["id"].as_u64().unwrap();
        let site = v["site"].as_str().unwrap();
        let outcome = v["outcome"].as_str().unwrap();
        let code = alias(SITES, site);
        let label = alias(LABELS, outcome);
        assert_ne!(code, 0);
        assert_ne!(label, 0);
        assert_eq!(id, i as u64 + 1);
        assert_eq!(v["agent"], "Coder");
        assert_eq!(v["frame"], 0);
        assert_eq!(marks.next(), Some(Visit(i + 1, code, Running)));
        let (action, end) = match marks.next() {
            Some(Perform(a)) => (a, marks.next()),
            close => (0, close),
        };
        let phase = if outcome == "failed" {
            Failed
        } else {
            Returned
        };
        assert_eq!(end, Some(Visit(i + 1, code, phase)));
        assert_eq!((site, outcome, action), path[i], "case={case}, id={id}");
        row.extend([id, code, label, action]);
    }
    assert_eq!(marks.next(), None);
    assert_eq!(row.len(), 12 + 4 * visits.len());
    row
}

#[test]
fn delivery_failure_sites() {
    let rows: Vec<_> = [0, 5, 6, 8, 9, 10, 11]
        .into_iter()
        .map(delivery_failure_row)
        .collect();
    super::design::observe("deliveryFailureSites.json", &rows);
}
