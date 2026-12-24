//! Observe real card clicks and inspect the text painted in the right panel.

// Rust guideline compliant 2026-08-12

use super::*;
use crate::Desktop;
use coder_observe::stream::State::{Returned, Running};
use egui::{Context, Event, Pos2, Rect};

fn frame(ctx: &Context, d: &mut Desktop, events: Vec<Event>) -> Vec<(String, Pos2)> {
    let input = egui::RawInput {
        screen_rect: Some(Rect::from_min_size(Pos2::ZERO, vec2(1400., 820.))),
        events,
        ..Default::default()
    };
    let mut output = ctx.run_ui(input, |ui| d.draw(ui));
    output.textures_delta.clear();
    output
        .shapes
        .iter()
        .filter_map(|s| match &s.shape {
            egui::Shape::Text(t) => {
                Some((t.galley.text().to_owned(), t.pos + t.galley.size() * 0.5))
            }
            _ => None,
        })
        .collect()
}

fn click(ctx: &Context, d: &mut Desktop, pos: Pos2) {
    for pressed in [true, false] {
        frame(
            ctx,
            d,
            vec![
                Event::PointerMoved(pos),
                Event::PointerButton {
                    pos,
                    button: egui::PointerButton::Primary,
                    pressed,
                    modifiers: egui::Modifiers::NONE,
                },
            ],
        );
    }
    frame(ctx, d, vec![]);
}

fn inspect(ctx: &Context, d: &mut Desktop) -> Vec<String> {
    frame(ctx, d, vec![])
        .into_iter()
        .filter(|(_, pos)| pos.x > 1116.)
        .map(|(s, _)| s)
        .collect()
}

#[test]
fn inspect_exact_retry_and_its_consumers() {
    let (mut writer, feed) = live::channel(1, 128).unwrap();
    for (i, site) in [
        "context", "fit", "ask", "reason", "context", "fit", "ask", "prior", "decode",
    ]
    .into_iter()
    .enumerate()
    {
        for phase in [Running, Returned] {
            writer.dispatch("Coder", site, i + 1, 0, phase);
        }
    }
    let mut d = Desktop::new(vec![feed]);
    let ctx = Context::default();
    for _ in 0..3 {
        frame(&ctx, &mut d, vec![]);
    }
    let mut rows = vec![];
    for (visit, producer, uses) in [(3, 1, vec![4]), (7, 5, vec![8, 9])] {
        let label = format!("#{visit}  Returned");
        let text = frame(&ctx, &mut d, vec![]);
        let pos = text
            .iter()
            .find(|(s, _)| *s == label)
            .unwrap_or_else(|| panic!("{text:?}"))
            .1;
        click(&ctx, &mut d, pos);
        let panel = inspect(&ctx, &mut d);
        assert!(panel.contains(&format!("Visit #{visit}")), "{panel:?}");
        let source = panel
            .iter()
            .find_map(|s| {
                s.strip_suffix("  Coder.context")?
                    .strip_prefix('#')?
                    .parse::<u64>()
                    .ok()
            })
            .unwrap();
        let observed: Vec<_> = panel
            .iter()
            .skip_while(|s| *s != "Observed uses")
            .take_while(|s| *s != "Execution flow")
            .filter_map(|s| s.strip_prefix('#')?.split_once(' ')?.0.parse::<u64>().ok())
            .collect();
        assert_eq!(source, producer);
        assert_eq!(observed, uses);
        let mut row = vec![d.runs[0].visit.unwrap(), source];
        row.extend(observed);
        rows.push(row);
    }
    let toggle = ctx
        .read_response(Id::unique("scope-inspector-toggle"))
        .unwrap()
        .rect
        .center();
    click(&ctx, &mut d, toggle);
    assert!(
        !frame(&ctx, &mut d, vec![])
            .iter()
            .any(|(s, _)| s == "Inspector")
    );
    click(&ctx, &mut d, toggle);
    assert!(inspect(&ctx, &mut d).contains(&"Visit #7".into()));
    let card = frame(&ctx, &mut d, vec![])
        .into_iter()
        .find(|(s, pos)| s == "SendAttempt" && pos.x < 450.)
        .unwrap();
    click(&ctx, &mut d, card.1);
    let panel = inspect(&ctx, &mut d);
    let line = panel
        .iter()
        .find_map(|s| s.strip_prefix("coder.sgl:")?.parse::<u64>().ok())
        .unwrap();
    assert!(
        panel.contains(
            &live::SOURCE
                .lines()
                .nth(line as usize - 1)
                .unwrap()
                .trim()
                .to_owned()
        )
    );
    assert!(panel.iter().any(|s| s.contains("ask.badReasoning")));
    assert!(d.runs[0].visit.is_none());
    rows.push(vec![0, line]);
    if let Some(dir) = std::env::var_os("SCOPE_TEST_RECEIPTS") {
        let path = std::path::Path::new(&dir).join("scopeInspector.json");
        serde_json::to_writer(std::fs::File::create_new(path).unwrap(), &rows).unwrap();
    }
}

#[test]
fn do_not_cross_calls_or_missing_links() {
    let (mut writer, mut feed) = live::channel(1, 128).unwrap();
    writer.dispatch("Coder", "gate", 1, 0, Running);
    writer.dispatch("Coder", "gate", 1, 0, Returned);
    writer.dispatch("Coder", "auto", 2, 0, Running);
    for phase in [Running, Returned] {
        writer.dispatch("CompactContext", "measure", 3, 2, phase);
    }
    writer.dispatch("Coder", "auto", 2, 0, Returned);
    writer.dispatch("Coder", "recheck", 4, 0, Running);
    writer.dispatch("Coder", "recheck", 4, 0, Returned);
    writer.record("Coder", "context", 5, Running);
    writer.record("Coder", "context", 5, Returned);
    writer.dispatch("Coder", "fit", 6, 0, Running);
    feed.poll();
    assert_eq!(producer(&feed, 3, "input"), Some(2));
    assert_eq!(producer(&feed, 3, "gate"), None);
    assert_eq!(producer(&feed, 4, "measure"), None);
    assert_eq!(producer(&feed, 4, "gate"), Some(1));
    assert_eq!(producer(&feed, 6, "context"), None);
}

#[test]
fn selected_visit_updates_only_on_committed_evidence() {
    let (mut writer, feed) = live::channel(1, 128).unwrap();
    let mut d = Desktop::new(vec![feed]);
    let ctx = Context::default();
    writer.dispatch("Coder", "ask", 1, 0, Running);
    d.runs[0].locate("Coder.ask".into(), 1);
    for _ in 0..2 {
        frame(&ctx, &mut d, vec![]);
    }
    assert!(inspect(&ctx, &mut d).contains(&"Running".into()));
    d.runs[0].feed.as_mut().unwrap().paused = true;
    writer.dispatch("Coder", "ask", 1, 0, Returned);
    writer.dispatch("Coder", "prior", 2, 0, Running);
    let paused = inspect(&ctx, &mut d);
    assert!(paused.contains(&"Running".into()));
    assert!(!paused.iter().any(|s| s.contains("Coder.prior")));
    d.runs[0].feed.as_mut().unwrap().paused = false;
    let resumed = inspect(&ctx, &mut d);
    assert!(resumed.contains(&"Returned".into()));
    assert!(resumed.contains(&"#2  Coder.prior".into()));
    d.runs[0].feed.as_mut().unwrap().visits.remove(&1);
    let expired = inspect(&ctx, &mut d);
    assert!(expired.contains(&"Visit no longer in retained history.".into()));
    assert!(!expired.contains(&"Input artifacts".into()));
}

#[test]
fn inspect_every_bundled_declaration_and_exit() {
    for example in [Example::Coder, Example::Loop, Example::Pass] {
        let scope = Scope::new(example);
        for graph in scope.defs.graphs.values() {
            for node in &graph.sites {
                let (_, line, text) = source(example, node).unwrap();
                let code = text.lines().nth(line - 1).unwrap().trim();
                if node.exit {
                    assert!(code.contains("->"));
                    continue;
                }
                let name = node.name.split_once('.').unwrap().1;
                assert!(code.starts_with("node ") && code.ends_with('}'));
                assert_eq!(code.split_whitespace().nth(1), Some(name));
                for &route in &node.routes {
                    assert!(
                        text.lines()
                            .nth(route - 1)
                            .unwrap()
                            .trim()
                            .starts_with(&format!("{name}."))
                    );
                }
            }
        }
    }
}
