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

#[test]
fn archived_sessions_remain_manageable_without_usable_model_settings() {
    for config in [None, Some("{}"), Some("not JSON")] {
        let f = Fixture::new();
        let root = f.home.path();
        let dir = root.join("sessions/archived");
        fs::create_dir_all(dir.join("log")).unwrap();
        fs::create_dir_all(dir.join(".state")).unwrap();
        let transcript = json!({"items":[{"role":"user","content":"saved question"}]});
        for (name, value) in [
            (
                "session.json",
                json!({"id":"archived","cwd":root.canonicalize().unwrap(),"title":"Original"}),
            ),
            ("messages.json", json!([{"time":123}])),
            ("transcript.json", transcript.clone()),
            (
                "log/journal.jsonl",
                json!({"kind":"user","text":"saved question"}),
            ),
        ] {
            fs::write(dir.join(name), value.to_string()).unwrap();
        }
        if let Some(raw) = config {
            fs::write(dir.join("config.json"), raw).unwrap();
        }
        fs::write(dir.join(".state/meta.json"), "{").unwrap();
        let run = |args: &[&str]| success(f.cmd(args).spawn().unwrap());
        assert!(run(&["sessions", "list"]).contains("archived "));
        run(&["sessions", "rename", "arch", "Recovered"]);
        for ext in ["md", "html", "json"] {
            let out = format!("copy.{ext}");
            run(&["sessions", "export", "arch", "-o", &out]);
            let data = fs::read_to_string(root.join(out)).unwrap();
            assert!(data.contains("saved question"));
            if ext == "json" {
                assert_eq!(serde_json::from_str::<Value>(&data).unwrap(), transcript);
            } else {
                assert!(data.contains("Recovered"));
            }
        }
        // Restore valid accounting metadata to isolate the route check.
        fs::write(dir.join(".state/meta.json"), "{}").unwrap();
        let failed = f
            .cmd(&["--resume", "arch", "-p", "must not run"])
            .output()
            .unwrap();
        assert!(!failed.status.success());
        assert!(f.server.try_recv().unwrap().is_none());
        assert_eq!(
            fs::read_to_string(dir.join("config.json")).ok().as_deref(),
            config
        );
        run(&["sessions", "rm", "arch", "--yes"]);
        assert!(!dir.exists());
        assert_eq!(f.read("trash/archived/session.json")["title"], "Recovered");
    }
}

#[test]
fn markdown_keeps_shared_commands_and_fence_lines_literal() {
    use pulldown_cmark::{Event, Parser, Tag, TagEnd};
    let f = Fixture::new();
    let dir = f.home.path().join("sessions/saved");
    fs::create_dir_all(dir.join("log")).unwrap();
    fs::create_dir_all(dir.join(".state")).unwrap();
    fs::write(
        dir.join("session.json"),
        json!({"id":"saved","cwd":f.home.path()}).to_string(),
    )
    .unwrap();
    fs::write(dir.join("config.json"), r#"{"model":"custom"}"#).unwrap();
    fs::write(dir.join(".state/meta.json"), r#"{"model_calls":1}"#).unwrap();
    let ticks = "`".repeat(4);
    let shared = format!("shared text\n{ticks}\n# shared heading");
    let result = format!("tool output\n{ticks}\n# output heading");
    let journal = [
        json!({"kind":"user","context_only":true,"text":shared}),
        json!({"kind":"tool_call","tool":"bash","args":{"command":"cat sample"}}),
        json!({"kind":"tool_result","tool":"bash","result":result}),
        json!({"kind":"tool_call","tool":"apply_patch","args":{"patch":"+ patch line\n- old"}}),
        json!({"kind":"tool_call","tool":"finish","args":{"summary":"Legacy summary"}}),
        json!({"kind":"assistant","text":"A real reply"}),
    ];
    fs::write(
        dir.join("log/journal.jsonl"),
        journal
            .iter()
            .map(Value::to_string)
            .collect::<Vec<_>>()
            .join("\n"),
    )
    .unwrap();
    let exported = success(f.cmd(&["sessions", "export", "saved"]).spawn().unwrap());
    let mut blocks = Vec::<String>::new();
    let mut code = false;
    let mut prose = String::new();
    for event in Parser::new(&exported) {
        match event {
            Event::Start(Tag::CodeBlock(_)) => {
                code = true;
                blocks.push(String::new());
            }
            Event::End(TagEnd::CodeBlock) => code = false,
            Event::Text(value) if code => blocks.last_mut().unwrap().push_str(&value),
            Event::Text(value) => prose.push_str(&value),
            _ => (),
        }
    }
    assert_eq!(
        blocks,
        [
            format!("{shared}\n"),
            format!("$ cat sample\n{result}\n"),
            "+ patch line\n- old\n".into()
        ]
    );
    for value in ["Legacy summary", "A real reply", "1 model calls"] {
        assert!(prose.contains(value), "{prose}");
    }
}
