//! Compare a real terminal session, its HTTP history and saved turns with Lean.

// Rust guideline compliant 2026-08-12

use super::{
    Fixture, body,
    design::observe,
    reply,
    runtime::{PNG, session},
    terminal::Terminal,
    text,
};
use base64::{Engine, engine::general_purpose::STANDARD};
use serde_json::{Value, json};
use std::{fs, io::Write};

const ANSWERS: [&str; 5] = [
    "",
    "Hello from Coder",
    "Visible partial reply",
    "Continuing now",
    "Welcome back",
];

// Parse actual messages. Unknown content, extra parts and changed image bytes
// must never collapse to the same observation as the original input.
fn messages(items: &Value, prompts: &[String]) -> Vec<u64> {
    let items = items.as_array().unwrap();
    let mut row = vec![items.len() as u64];
    for item in items {
        let parts = item["content"].as_array().unwrap();
        let value = parts[0]["text"].as_str().unwrap();
        let triple = match item["role"].as_str().unwrap() {
            "user" => {
                let prompt = value.split_once("</context>\n\n").map_or(value, |(_, p)| p);
                let id = prompts
                    .iter()
                    .position(|s| s == prompt)
                    .unwrap_or_else(|| panic!("unexpected user message {prompt:?}"));
                assert!(id > 0);
                assert_eq!(parts[0]["type"], "input_text");
                let image = match parts.as_slice() {
                    [_] => 0,
                    [_, image] => {
                        assert_eq!(image["type"], "input_image");
                        assert_eq!(image["image_url"], format!("data:image/png;base64,{PNG}"));
                        1
                    }
                    _ => panic!("unexpected user parts {parts:?}"),
                };
                [1, id as u64, image]
            }
            "assistant" => {
                assert_eq!(parts.len(), 1);
                assert_eq!(parts[0]["type"], "output_text");
                let id = ANSWERS
                    .iter()
                    .position(|s| *s == value)
                    .unwrap_or_else(|| panic!("unexpected assistant message {value:?}"));
                [2, id as u64, 0]
            }
            "developer" => {
                assert_eq!(parts.len(), 1);
                assert_eq!(value, "[harness] the user interrupted your previous turn.");
                [3, 0, 0]
            }
            _ => panic!("unexpected message {item}"),
        };
        row.extend(triple);
    }
    row
}

#[test]
fn screenshot_interruption_and_resume() {
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    fs::write(
        root.join("config.json"),
        json!({
            "api_base":f.base,"session_titles":"off","mid_turn_steering":false,"status_line":false,
            "projects":{(root.to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let path = root.join("Screenshot 2026-12-13 at 13.25.12.png");
    let prompts = [
        String::new(),
        "hey".into(),
        format!("explain @\"{}\" this part of ui", path.display()),
        "continue the review".into(),
        "what did we discuss?".into(),
    ];
    let scenarios: Vec<[Vec<u64>; 2]> =
        serde_json::from_str(include_str!("../terminal-scenarios.json")).unwrap();
    assert!(!scenarios.is_empty());
    let mut rows = vec![];
    let mut t = Terminal::sized(&f, &["--allow-bash"], 32, 120);
    t.wait("Ask anything");
    let mut saved = None;
    for [input, expected] in scenarios {
        let [restart, typed, image, response, queued] = input[..] else {
            panic!("invalid terminal step {input:?}")
        };
        if restart == 1 {
            t.finish();
            t = Terminal::sized(&f, &["--allow-bash", "-c"], 32, 120);
            t.wait("Ask anything");
        }
        match (typed, image) {
            (0, 0) => t.send("\r"), // Press Enter on the recovered draft without retyping.
            (2, 1) => {
                fs::write(&path, STANDARD.decode(PNG).unwrap()).unwrap();
                let escaped = path.to_str().unwrap().replace(' ', "\\ ");
                t.send(&format!("explain \x1b[200~{escaped} \x1b[201~"));
                t.wait("@[Image #1]");
                fs::write(&path, b"replacement").unwrap();
                t.send("this part of ui\r");
            }
            (n, 0) => t.send(&format!("{}\r", prompts[n as usize])),
            _ => panic!("unsupported drop {input:?}"),
        }
        let mut req = f.request("/responses");
        let request = body(&mut req);
        let wire = messages(&request["input"], &prompts);
        t.wait("esc to interrupt");
        let answer = ANSWERS[response as usize];
        if queued == 0 {
            reply(req, 200, text(answer));
            t.wait(answer);
            t.wait("shortcuts");
        } else {
            let mut stream = req.into_writer();
            let packet =
                json!({"type":"response.output_text.delta","delta":format!("{answer}\n\n")});
            let chunk = format!("data: {packet}\n\n");
            write!(stream,"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{chunk}\r\n",chunk.len()).unwrap();
            stream.flush().unwrap();
            t.wait(answer);
            t.send(&format!("{}\r", prompts[queued as usize]));
            t.wait("take back");
            t.send("\x03");
            t.wait_for("back in the input", "take back");
            t.wait(&prompts[queued as usize]);
            drop(stream);
        }
        let dir = session(&f);
        assert_eq!(&dir, saved.get_or_insert_with(|| dir.clone()));
        assert_eq!(fs::read_dir(root.join("sessions")).unwrap().count(), 1);
        let read = |file: &str| {
            serde_json::from_slice::<Value>(&fs::read(dir.join(file)).unwrap()).unwrap()
        };
        let meta = read(".state/meta.json");
        let disk = messages(&read("transcript.json")["items"], &prompts);
        // The transcript still contains the earlier restoration notice. Read
        // the live composer itself, then verify the submitted draft on the wire.
        let screen = t.visible();
        let draft = screen
            .lines()
            .rev()
            .find_map(|line| line.strip_prefix("› "))
            .unwrap_or_else(|| panic!("missing composer {screen}"))
            .trim_end();
        let restored = if draft.starts_with("Ask anything") {
            0
        } else {
            prompts
                .iter()
                .position(|s| s == draft)
                .unwrap_or_else(|| panic!("unexpected draft {draft:?}"))
        };
        let mut row = vec![meta["model_calls"].as_u64().unwrap(), restored as u64];
        row.extend(wire);
        row.extend(disk);
        assert_eq!(row, expected, "terminal step {input:?}");
        rows.push(row);
    }
    t.finish();
    assert!(f.server.try_recv().unwrap().is_none());
    observe("terminalJourney.json", &rows);
}
