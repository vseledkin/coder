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
