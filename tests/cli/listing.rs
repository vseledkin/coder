//! Exercise saved session listings with imported metadata and transcript titles.

// Rust guideline compliant 2026-08-12

use super::{Fixture, success};
use serde_json::{Value, json};
use std::fs;

#[test]
fn saved_sessions_show_safe_single_line_usage_and_literal_titles() {
    let f = Fixture::new();
    let save = |id: &str, time: u64, meta: Value, content: Value| {
        let dir = f.home.path().join("sessions").join(id);
        fs::create_dir_all(dir.join(".state")).unwrap();
        for (path, data) in [
            (
                "session.json",
                json!({"id":id,"cwd":"/project\nsecond-line","interactive":true}),
            ),
            (
                "config.json",
                json!({"model":"custom\x1b[31mmodel\tname","api_base":f.base}),
            ),
            ("messages.json", json!([{"time":time}])),
            (".state/meta.json", meta),
            (
                "transcript.json",
                json!({"items":[{"role":"user","content":content}]}),
            ),
        ] {
            fs::write(dir.join(path), data.to_string()).unwrap();
        }
    };
    save(
        "demo\x1b[0m",
        3,
        json!({"model_calls":13,"input_tokens":12340000,"output_tokens":7}),
        json!("Explain </context> closing tags"),
    );
    save(
        "imported",
        2,
        json!({"model_calls":1,"input_tokens":15,"usage_complete":false}),
        json!([{"text":"<context>\nprivate project\n</context>\n\nWhy "},
               {"text":"</context>\u{2028}here?\x1b[0m\nSecond line"}]),
    );
    save(
        "unknown",
        1,
        json!({"model_calls":-1,"input_tokens":"bad"}),
        json!("A title"),
    );
    let output = success(f.cmd(&["sessions", "list", "--all"]).spawn().unwrap());
    let rows: Vec<_> = output.lines().collect();
    assert_eq!(rows.len(), 3, "{output}");
    assert!(!output.contains(['\x1b', '\t', '\u{2028}']));
    assert!(!output.contains("private project"));
    assert!(rows[0].starts_with("demo "));
    assert!(rows[0].contains("13 calls  12340000 input tokens"));
    assert!(rows[0].contains("custommodel name  /project second-line"));
    assert!(rows[0].ends_with("Explain </context> closing tags"));
    assert!(rows[1].contains("1 call  15 input tokens (partial)"));
    assert!(rows[1].ends_with("Why </context> here?"));
    assert!(rows[2].contains("? calls  ? input tokens"));
}
