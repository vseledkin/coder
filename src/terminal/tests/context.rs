//! Exercise the actual terminal buffer with resolved model and compaction settings.

// Rust guideline compliant 2026-08-12

use super::{Modifier, Screen, draw, lines};
use crate::{auth::Store, compaction::Policy, terminal::theme::blend, usage::Meter};
use serde_json::json;

// Exercise the on-disk path used after opening /model and starting a new
// session. A pre-fix cache already holds the Codex default as a generic limit.
fn discovered_windows(store: &Store, model: &str) -> Vec<(u64, Meter)> {
    use crate::{auth::codex, catalog, config};

    let route = config::Route {
        model: model.into(),
        provider: config::RESPONSES.into(),
        mode: "codex".into(),
        base: codex::BASE.into(),
        key: None,
        effort: "high".into(),
        gateway: json!(null),
    };
    let gateway = config::Route {
        mode: "api_key".into(),
        base: "https://example.invalid".into(),
        ..route.clone()
    };
    let empty = json!({});
    let codex_meter = || Meter::for_route(store, &route, &empty);
    let old = json!({"models":{(model):{"context_window":272000}}});
    store
        .write("models.json", old.to_string().as_bytes())
        .unwrap();
    let mut cases = vec![(872_000, codex_meter())];
    let offer = json!({"slug":model,"context_window":272000,"max_context_window":872000});
    catalog::discovered(
        store,
        &crate::transport::model_scope(store, &route),
        &[offer],
    )
    .unwrap();
    cases.push((872_000, codex_meter()));
    cases.push((
        128_000,
        Meter::for_route(store, &route, &json!({"context_window":128000})),
    ));
    catalog::discovered(
        store,
        &crate::transport::model_scope(store, &gateway),
        &[json!({"id":model,"context_window":512000})],
    )
    .unwrap();
    cases.push((872_000, codex_meter()));
    let fallback = json!({"slug":model,"context_window":500000,"max_context_window":0});
    catalog::discovered(
        store,
        &crate::transport::model_scope(store, &route),
        &[fallback],
    )
    .unwrap();
    cases.push((872_000, codex_meter()));
    cases.push((512_000, Meter::for_route(store, &gateway, &empty)));
    cases
}

#[test]
fn ruler_window_matrix() {
    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().to_owned());
    let model = "gpt-6.3-astra";
    let mut rows = vec![];
    let mut issues = vec![];
    // Window, threshold, reserve, retained history and current input.
    type Case = (u64, Option<u64>, Option<u64>, Option<u64>, u64);
    let cases: &[Case] = &[
        (1_050_000, None, None, None, 0),
        (1_050_000, Some(50_000), None, None, 809),
        (1_050_000, Some(520_000), None, None, 300_000),
        (1_050_000, Some(800_000), Some(32_768), None, 750_000),
        (1_050_000, None, Some(0), None, 272_000),
        (1_050_000, None, None, None, 272_001),
        (1_050_000, None, Some(64_000), None, 180_000),
        (8192, None, None, None, 2048),
        (128_000, None, None, None, 120_000),
        (272_000, None, None, None, 40_000),
        (273_000, None, None, None, 128_000),
        (512_000, None, None, None, 64_000),
        (2_000_000, None, None, None, 123_000),
        (8192, Some(3000), Some(512), Some(2999), 2000),
        (8192, Some(3000), Some(512), Some(3000), 0),
        (8192, None, Some(8192), None, 0),
        (8192, Some(8193), None, None, 0),
        (1_050_000, None, Some(272_000), None, 0),
    ];
    let configured = cases.iter().map(|&case| {
        (
            case,
            Meter::new(&store, model, &json!({"context_window":case.0})),
        )
    });
    let discovered = discovered_windows(&store, model)
        .into_iter()
        .map(|(window, meter)| ((window, None, None, None, 0), meter));
    for (i, ((window, threshold, reserve, keep, used), meter)) in
        configured.chain(discovered).enumerate()
    {
        assert_eq!(meter.meta()["context_window"], window, "case {i}");
        let mut cfg = json!({});
        for (key, setting) in [
            ("threshold_tokens", threshold),
            ("reserve_tokens", reserve),
            ("keep_recent_tokens", keep),
        ] {
            if let Some(n) = setting {
                cfg[key] = json!(n);
            }
        }
        let result = Policy::resolve(&cfg, "openai-responses", model, &meter);
        assert_eq!(result.is_ok(), !(14..18).contains(&i), "case {i}");
        let Ok(policy) = result else {
            rows.push(vec![i as u64]);
            continue;
        };
        let b = policy.budget(used).unwrap();
        let mut screen = Screen::default();
        screen.status.budget = Some(b);
        screen.status.price_break = meter.price_break();
        let p = screen.theme;
        for width in [40, 80, 121] {
            let buf = draw(&mut screen, width, 24);
            let labels = &lines(&buf)[22];
            let track = &buf.content[21 * width as usize..22 * width as usize];
            let end = track.iter().rposition(|c| c.symbol() == "▏").unwrap();
            let track = &track[4..end];
            let n = track.len();
            let marker = track.iter().position(|c| c.symbol() == "▏").unwrap_or(0);
            let red = track
                .iter()
                .position(|c| {
                    [0.18, 0.30]
                        .iter()
                        .any(|&alpha| c.bg == blend(p.band, p.err, alpha))
                })
                .unwrap_or(n);
            let shaded = |x: usize| {
                [p.ok, p.err, p.dim]
                    .iter()
                    .any(|&ink| track[x].bg == blend(p.band, ink, 0.30))
            };
            let start = (0..n).find(|&x| shaded(x)).unwrap_or(n);
            let stop = (start..n).find(|&x| !shaded(x)).unwrap_or(n);
            let filled = track
                .iter()
                .take_while(|c| [p.accent, p.warning, p.critical].contains(&c.fg))
                .count();
            rows.push(vec![
                i as u64,
                width as u64,
                b.limit,
                b.reserve,
                n as u64,
                marker as u64,
                red as u64,
                start as u64,
                stop as u64,
                filled as u64,
            ]);
            let label = labels.split_once(" res").map(|(prefix, tail)| {
                let x = prefix
                    .rfind(' ')
                    .map_or(0, |j| prefix[..=j].chars().count());
                x..prefix.chars().count() + if tail.starts_with("erve") { 8 } else { 4 }
            });
            if label.is_some_and(|span| span.start >= 4 + stop || span.end <= 4 + start)
                || labels.contains(" res") != (b.reserve > 0)
                || (width >= 80 && !labels.contains(" used ("))
                || (width >= 80 && window > 272000 && !labels.contains("2×"))
            {
                issues.push(format!(
                    "case {i} width {width} reserve {}..{}: {labels}",
                    4 + start,
                    4 + stop
                ));
            }
            assert!(
                buf.content[22 * width as usize..23 * width as usize]
                    .iter()
                    .all(|c| !c.modifier.contains(Modifier::BOLD))
            );
        }
    }
    assert!(issues.is_empty(), "{}", issues.join("\n"));
    crate::receipts::observe("windowRuler.json", &rows);
}
