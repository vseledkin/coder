//! Check that a goal stays visible beside the input at every terminal width.

// Rust guideline compliant 2026-08-12

use super::{Screen, astra_budget, draw, lines};
use crate::{
    auth::Store,
    goal::{Goal, Status},
};

const OBJECTIVE: &str = "Check the parser\nand its tests";

/// The state and text columns used by a goal on the rule above the input.
fn observed(rule: &str) -> [usize; 3] {
    let chars: Vec<_> = rule.chars().collect();
    let text = rule.trim_matches('─').trim();
    let (title, detail) = match text.match_indices(" · ").nth(1) {
        Some((at, _)) => text.split_at(at),
        None => (text, ""),
    };
    [chars.len(), title.chars().count(), detail.chars().count()]
}

#[test]
fn goal_stays_above_the_input_at_every_width() {
    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().into());
    let (_, mut session) = super::attachments::new_session(&store);
    let mut screen = Screen::default();
    // Fill the footer: its optional hints used to hide the goal here.
    screen.status.model = "a-long-model-name · high".into();
    screen.status.shell_dir = Some(home.path().into());
    screen.status.cost = Some("$0.95".into());
    screen.status.ratio = Some("93%".into());
    screen.status.budget = Some(astra_budget(10_000));

    let mut rows = vec![];
    for (i, status) in [
        Status::Active,
        Status::Paused,
        Status::Blocked,
        Status::UsageLimited,
        Status::BudgetLimited,
        Status::Complete,
    ]
    .into_iter()
    .enumerate()
    {
        let mut goal = Goal::new(OBJECTIVE, None).unwrap();
        goal.status = status;
        session.goal = Some(goal);
        screen.status.live = Some(Box::new(crate::console::Live::new(&session)));
        for width in [12, 24, 32, 40, 80, 120] {
            // The slash menu replaces the footer but not this rule.
            for input in ["", "/"] {
                screen.set_input(input.into());
                let frame = lines(&draw(&mut screen, width, 24));
                let rule = frame
                    .iter()
                    .find(|row| row.starts_with("── Goal"))
                    .unwrap_or_else(|| panic!("no goal at {width}: {frame:#?}"));
                if !rule.contains(status.label()) {
                    assert!(!rule.contains(" · "), "objective without state: {rule}");
                }
                if width >= 32 {
                    assert!(
                        rule.contains(&format!("Goal · {}", status.label())),
                        "{rule}"
                    );
                }
                if width >= 80 {
                    assert!(
                        rule.contains(" · Check the parser and its tests "),
                        "{rule}"
                    );
                }
                let [cells, title, detail] = observed(rule);
                rows.push([i, usize::from(width), cells, title, detail]);
            }
        }
    }
    crate::receipts::observe("goalRule.json", &rows);

    session.goal = None;
    screen.status.live = Some(Box::new(crate::console::Live::new(&session)));
    screen.set_input(String::new());
    assert!(
        !lines(&draw(&mut screen, 80, 24))
            .join("\n")
            .contains("Goal")
    );
}
