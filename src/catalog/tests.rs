//! Exercise every effort subset through the same cache and route as a model switch.

// Rust guideline compliant 2026-08-12

use super::*;
use std::{fs, path::PathBuf};

#[test]
fn effort_selection_matrix() {
    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().to_owned());
    let mut route = Route {
        provider: crate::config::RESPONSES.into(),
        base: "https://local.invalid".into(),
        model: "model".into(),
        effort: String::new(),
        mode: "none".into(),
        key: None,
        gateway: Value::Null,
    };
    let mut rows = Vec::new();
    for mask in 0..64 {
        let offered: Vec<_> = LEVELS
            .into_iter()
            .enumerate()
            .filter_map(|(i, level)| (mask & (1 << i) != 0).then_some(level))
            .collect();
        let cache = json!({"efforts":{"local.invalid":{"model":offered.join(" ")}}});
        fs::write(home.path().join("models.json"), cache.to_string()).unwrap();
        let mut row = Vec::new();
        for want in LEVELS {
            route.effort = want.into();
            fit(&store, &mut route);
            let result = route.effort.as_str();
            if offered.contains(&want) || offered.is_empty() {
                assert_eq!(result, want);
            } else {
                assert!(offered.contains(&result));
            }
            row.push(LEVELS.iter().position(|v| *v == result).unwrap());
        }
        rows.push(row);
    }
    if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
        fs::write(
            PathBuf::from(dir).join("effort.json"),
            serde_json::to_vec(&rows).unwrap(),
        )
        .unwrap();
    }
}
