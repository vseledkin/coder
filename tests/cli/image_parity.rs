//! Check image storage and replay through real session boundaries.

// Rust guideline compliant 2026-08-12

use super::{Fixture, acp::Peer, body, reply, success, text};
use base64::{Engine, engine::general_purpose::STANDARD};
use serde_json::{Value, json};
use std::{
    fs,
    os::unix::fs::{PermissionsExt, symlink},
};

fn new_session(f: &Fixture) -> (Peer, String) {
    let mut peer = Peer::start(f.cmd(&["acp", "--api-base", &f.base]));
    peer.send(
        2,
        "session/new",
        json!({"cwd":f.home.path(),"mcpServers":[]}),
    );
    let sid = peer.until(2)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_string();
    (peer, sid)
}

fn image(mime: &str, bytes: &[u8]) -> Value {
    json!({"type":"image","mimeType":mime,"data":STANDARD.encode(bytes)})
}

#[test]
fn padded_screenshot_drop_captures_bytes_before_the_source_changes() {
    let f = Fixture::new();
    let original = b"\x89PNG\r\n\x1a\noriginal";
    fs::write(
        f.home.path().join("config.json"),
        json!({"session_titles":"off","image_max_bytes":original.len().to_string()}).to_string(),
    )
    .unwrap();
    let screenshot = f
        .home
        .path()
        .join("Screenshot 2026 at 11.27.50\u{202f}AM.png");
    fs::write(&screenshot, original).unwrap();
    fs::write(
        f.home.path().join("large.png"),
        b"\x89PNG\r\n\x1a\noversized",
    )
    .unwrap();
    let mut t = super::terminal::Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("explain \x1b[200~  Screenshot\\ 2026\\ at\\ 11.27.50\\ AM.png \r\n\x1b[201~");
    t.wait("explain @[Image #1]");
    fs::write(&screenshot, b"\x89PNG\r\n\x1a\nreplacement").unwrap();
    t.send("and large.png\r");
    let mut req = f.request("/responses");
    let data = body(&mut req);
    let parts = &data["input"][0]["content"];
    assert_eq!(parts.as_array().unwrap().len(), 2);
    assert_eq!(
        parts[1]["image_url"],
        format!("data:image/png;base64,{}", STANDARD.encode(original))
    );
    reply(req, 200, text("received"));
    t.wait("received");
    t.finish();
}

#[test]
fn attachment_numbers_survive_deletion_and_format_changes() {
    let f = Fixture::new();
    let (mut peer, sid) = new_session(&f);
    let folder = f.home.path().join("sessions").join(&sid).join("images");
    let mut send = |id, parts: Vec<Value>| {
        peer.send(
            id,
            "session/prompt",
            json!({"sessionId":sid,"prompt":parts}),
        );
        let mut req = f.request("/responses");
        let data = body(&mut req);
        let content = &data["input"].as_array().unwrap().last().unwrap()["content"];
        assert_eq!(content.as_array().unwrap().len(), parts.len());
        reply(req, 200, text("ok"));
        assert_eq!(peer.until(id)["result"]["stopReason"], "end_turn");
    };
    let png = |n| [b"\x89PNG\r\n\x1a\n".as_slice(), &[n]].concat();
    let caption = json!({"type":"text","text":"inspect"});
    send(
        3,
        vec![
            caption.clone(),
            image("image/png", &png(1)),
            image("image/png", &png(2)),
            image("image/png", &png(3)),
        ],
    );
    fs::remove_file(folder.join("0002.png")).unwrap();
    send(
        4,
        vec![caption.clone(), image("image/jpeg", b"\xff\xd8\xfffour")],
    );
    assert_eq!(
        fs::read(folder.join("0004.jpg")).unwrap(),
        b"\xff\xd8\xfffour"
    );
    // A deleted tail still belongs to its previous journal row.
    fs::remove_file(folder.join("0004.jpg")).unwrap();
    send(
        5,
        vec![caption.clone(), image("image/jpeg", b"\xff\xd8\xfffive")],
    );
    assert_eq!(
        fs::read(folder.join("0005.jpg")).unwrap(),
        b"\xff\xd8\xfffive"
    );
    fs::write(folder.join("0007.jpg"), b"previous").unwrap();
    fs::write(folder.join("notes.txt"), b"notes").unwrap();
    send(6, vec![caption.clone(), image("image/png", &png(8))]);
    assert_eq!(fs::read(folder.join("0008.png")).unwrap(), png(8));
    fs::remove_file(folder.join("0008.png")).unwrap();
    send(7, vec![caption, image("image/png", &png(9))]);
    assert_eq!(fs::read(folder.join("0007.jpg")).unwrap(), b"previous");
    for n in [1, 3, 9] {
        let path = folder.join(format!("{n:04}.png"));
        assert_eq!(fs::read(&path).unwrap(), png(n));
        assert_eq!(fs::metadata(path).unwrap().permissions().mode() & 0o077, 0);
    }
    assert!(!folder.join("0008.png").exists());
    drop(peer);
    let html = success(
        f.cmd(&["sessions", "export", &sid, "--html"])
            .spawn()
            .unwrap(),
    );
    assert_eq!(html.matches(&STANDARD.encode(png(9))).count(), 1);
}

#[test]
fn missing_legacy_images_never_shift_to_another_message() {
    let f = Fixture::new();
    let (peer, sid) = new_session(&f);
    drop(peer);
    let dir = f.home.path().join("sessions").join(&sid);
    let folder = dir.join("images");
    fs::create_dir_all(&folder).unwrap();
    for n in [1, 3, 5, 7, 8] {
        fs::write(
            folder.join(format!("{n:04}.png")),
            [b"\x89PNG\r\n\x1a\n".as_slice(), &[n]].concat(),
        )
        .unwrap();
    }
    let entries = [
        json!({"kind":"user","text":"first","images":1}),
        json!({"kind":"user","text":"missing","images":1}),
        json!({"kind":"user","text":"third","images":1}),
        json!({"kind":"user","text":"removed","images":2}),
        json!({"kind":"rewind","users":3}),
        json!({"kind":"user","text":"named","pictures":["0007.png"],"images":1}),
        json!({"kind":"user","text":"after handoff","images":1}),
    ];
    fs::write(
        dir.join("log/journal.jsonl"),
        entries.map(|e| e.to_string()).join("\n") + "\n",
    )
    .unwrap();
    let mut peer = Peer::start(f.cmd(&["acp"]));
    peer.send(
        2,
        "session/load",
        json!({"sessionId":sid,"cwd":f.home.path(),"mcpServers":[]}),
    );
    assert_eq!(peer.until(2)["result"], json!({}));
    let shown: Vec<_> = peer
        .events
        .iter()
        .map(|event| {
            let part = &event["content"];
            if let Some(text) = part["text"].as_str() {
                text.to_owned()
            } else {
                STANDARD.decode(part["data"].as_str().unwrap()).unwrap()[8].to_string()
            }
        })
        .collect();
    let mut owners = Vec::<Vec<u64>>::new();
    let captions = [
        "first",
        "missing",
        "third",
        "removed",
        "named",
        "after handoff",
    ];
    for piece in &shown {
        if let Some(i) = captions.iter().position(|name| name == piece) {
            owners.push(vec![i as u64 + 1]);
        } else {
            owners.last_mut().unwrap().push(piece.parse().unwrap());
        }
    }
    super::design::observe("imageOwners.json", &owners);
    assert_eq!(
        shown,
        [
            "first",
            "1",
            "missing",
            "third",
            "3",
            "named",
            "7",
            "after handoff",
            "8"
        ]
    );
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn linked_image_directories_cannot_redirect_storage_or_forks() {
    let f = Fixture::new();
    let (mut peer, sid) = new_session(&f);
    let root = f.home.path();
    let dir = root.join("sessions").join(&sid);
    let outside = root.join("outside");
    fs::create_dir(&outside).unwrap();
    fs::write(outside.join("private.txt"), "private").unwrap();
    symlink(&outside, dir.join("images")).unwrap();
    let before = fs::read(dir.join("transcript.json")).unwrap();
    let prompt = json!([{"type":"text","text":"private draft"},image("image/png",b"\x89PNG\r\n\x1a\nprivate")]);
    peer.send(
        3,
        "session/prompt",
        json!({"sessionId":sid,"prompt":prompt}),
    );
    assert_eq!(peer.until(3)["error"]["code"], -32603);
    drop(peer);
    assert_eq!(fs::read(dir.join("transcript.json")).unwrap(), before);
    assert!(!dir.join("task.md").exists());
    assert_eq!(fs::read_dir(&outside).unwrap().count(), 1);
    let fork = f
        .cmd(&[
            "--resume",
            &sid,
            "--fork",
            "--timeout-s",
            "1",
            "-p",
            "continue",
        ])
        .output()
        .unwrap();
    assert!(!fork.status.success());
    assert!(String::from_utf8_lossy(&fork.stderr).contains("images directory"));
    assert_eq!(fs::read_dir(root.join("sessions")).unwrap().count(), 1);
    assert!(f.server.try_recv().unwrap().is_none());
}
