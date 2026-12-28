//! Exercise the terminal editor, session writer and history reader with synthetic PNG captures.

// Rust guideline compliant 2026-08-12

use super::{K, M, Screen, Update, press};
use crate::{
    auth::Store,
    config::Route,
    history::{Record, inputs},
    session::{Delivery, OpenMode, Session},
    terminal::{Input, UPDATES, replay},
};
use crossterm::event::KeyEvent;
use serde_json::json;
use std::{
    fs,
    sync::{atomic::AtomicBool, mpsc},
};

const CLIP: &[u8] = b"\x89PNG\r\n\x1a\nclipboard";
const FILE: &[u8] = b"\x89PNG\r\n\x1a\ndropped";

fn enter(screen: &mut Screen) -> Input {
    let (tx, rx) = mpsc::channel();
    assert!(screen.key(
        KeyEvent::new(K::Enter, M::NONE),
        &tx,
        &AtomicBool::new(false)
    ));
    rx.try_recv().unwrap()
}

fn ctrl_v(screen: &mut Screen) {
    let (tx, rx) = mpsc::channel();
    assert!(screen.key_with_clipboard(
        KeyEvent::new(K::Char('v'), M::CONTROL),
        &tx,
        &AtomicBool::new(false),
        |limit| {
            anyhow::ensure!(CLIP.len() as u64 <= limit, "Image exceeds {limit} bytes");
            Ok(CLIP.to_vec())
        }
    ));
    assert!(rx.try_recv().is_err());
}

fn load(screen: &mut Screen, id: &str) {
    screen.update(Update::Session(
        id.into(),
        vec![],
        vec![],
        Default::default(),
    ));
}

pub(super) fn new_session(store: &Store) -> (Route, Session) {
    let route = Route {
        provider: crate::config::RESPONSES.into(),
        base: String::new(),
        model: "fixture".into(),
        effort: "high".into(),
        mode: "none".into(),
        key: None,
        gateway: json!(null),
    };
    let record = Record::new(&route, false, store.0.clone(), "").unwrap();
    let session = Session::open(store, &json!({}), record, OpenMode::New, false).unwrap();
    (route, session)
}

fn observe(file: bool, clipboard: bool, busy: bool, recover: bool, shell: bool) -> Vec<u64> {
    let tmp = tempfile::tempdir().unwrap();
    let store = Store(tmp.path().to_owned());
    let (route, mut session) = new_session(&store);
    let mut s = Screen::default();
    load(&mut s, if recover { "old" } else { &session.record.id });
    s.insert("explain ");
    let path = tmp.path().join("Screenshot 1.png");
    if file {
        fs::write(&path, FILE).unwrap();
        s.paste(path.to_str().unwrap());
        fs::remove_file(&path).unwrap();
    }
    if clipboard {
        ctrl_v(&mut s);
    }
    s.insert("please");
    if file && clipboard {
        assert_eq!(s.display_draft().0, "explain @[Image #1] [Image #2] please");
    }
    let draft = s.input.clone();
    if busy {
        s.update(Update::Active(true));
        assert!(press(&mut s, K::Enter, M::NONE).is_none());
    }
    let queued = s.queued.lines().len();
    let held = busy && s.input == draft;
    if busy {
        if queued > 0 {
            press(&mut s, K::Up, M::NONE);
        }
        s.update(Update::Receipt("done".into()));
        assert_eq!(s.input, draft);
    }
    let unselected = tmp.path().join("shell.png");
    fs::write(&unselected, b"\x89PNG\r\n\x1a\nunselected").unwrap();
    let output = format!("inert @{} {}", unselected.display(), unselected.display());
    let mut sent_text = draft.clone();
    if shell {
        s.queued.lines().push_back(Input {
            origin: crate::terminal::Origin::Shell,
            ..output.clone().into()
        });
        s.update(Update::Receipt("interrupted".into()));
        sent_text = format!("[Command output #1]\n\n{draft}");
        assert_eq!(s.input, sent_text);
    }
    let mut sent = enter(&mut s);
    if recover {
        s.update(Update::Restore(sent));
        load(&mut s, &session.record.id);
        assert_eq!(s.input, sent_text);
        sent = enter(&mut s);
    }
    let recalled = s.history.last().unwrap().clone();
    assert!(recalled.starts_with("explain ") && recalled.ends_with("please"));
    assert_eq!(sent.text, sent_text);
    session
        .user(
            &store,
            &json!({}),
            &route,
            &sent.text,
            Some(&sent.drops),
            Delivery::Turn,
        )
        .unwrap();
    let content = session.items.last().unwrap()["content"].as_array().unwrap();
    let visible = content[0]["text"].as_str().unwrap();
    if shell {
        assert_eq!(visible, format!("{output}\n\n{draft}"));
    } else {
        assert_eq!(visible, draft);
    }
    let bytes: Vec<_> = (1..content.len())
        .map(|n| fs::read(session.dir.0.join(format!("images/{n:04}.png"))).unwrap())
        .collect();
    let expected: Vec<_> = [file.then_some(FILE), clipboard.then_some(CLIP)]
        .into_iter()
        .flatten()
        .collect();
    assert_eq!(bytes, expected);
    let (tx, rx) = mpsc::channel();
    let old = UPDATES.replace(Some(tx));
    replay(&session, Default::default(), false);
    UPDATES.replace(old);
    s.update(rx.try_recv().unwrap());
    assert_eq!(s.history.last(), Some(&recalled));
    let other = Record::new(&route, false, store.0.clone(), "").unwrap();
    assert_eq!(inputs(&store, &other).last(), Some(&recalled));
    vec![
        file.into(),
        clipboard.into(),
        busy.into(),
        recover.into(),
        queued as u64,
        held.into(),
        bytes.len() as u64,
        visible.contains("[Image #").into(),
        recalled.contains("Screenshot 1.png").into(),
        recalled.contains("[Image #").into(),
        shell.into(),
        visible.matches("inert ").count() as u64,
        recalled.contains("inert ").into(),
    ]
}

#[test]
fn attachment_history_and_recovery_matrix() {
    let mut rows = vec![];
    for bits in 0..32 {
        let (file, clipboard, busy, recover) =
            (bits & 8 != 0, bits & 4 != 0, bits & 2 != 0, bits & 1 != 0);
        let row = observe(file, clipboard, busy, recover, bits & 16 != 0);
        assert_eq!(row[4], u64::from(busy && !file && !clipboard));
        assert_eq!(row[5], u64::from(busy && (file || clipboard)));
        assert_eq!(row[7..10], [u64::from(clipboard), u64::from(file), 0]);
        rows.push(row);
    }
    crate::receipts::observe("drafts.json", &rows);
}

#[test]
fn only_bound_clipboard_tokens_are_folded_and_removed_from_recall() {
    let mut s = Screen::default();
    s.insert("literal [Image #1] ");
    ctrl_v(&mut s);
    assert_eq!(s.input, "literal [Image #1] [Image #2] ");
    press(&mut s, K::Backspace, M::NONE);
    press(&mut s, K::Backspace, M::NONE);
    assert_eq!(s.input, "literal [Image #1] ");
    press(&mut s, K::Char('_'), M::CONTROL);
    assert!(s.input.contains("[Image #2]"));
    press(&mut s, K::Char('c'), M::CONTROL);
    press(&mut s, K::Up, M::NONE);
    s.insert(" and @\"a [Image #2].png\"");
    let sent = enter(&mut s);
    assert_eq!(sent.drops.images["[Image #2]"], CLIP);
    assert_eq!(
        s.history.last().unwrap(),
        "literal [Image #1] and @\"a [Image #2].png\""
    );
}

#[test]
fn clipboard_only_submission_leaves_no_recall_entry_or_attachment_in_the_next_chat() {
    let mut s = Screen::default();
    load(&mut s, "parent");
    ctrl_v(&mut s);
    let sent = enter(&mut s);
    assert_eq!(sent.drops.images.len(), 1);
    assert!(s.history.is_empty());
    s.insert("Explain [Image #1] notation");
    assert!(enter(&mut s).drops.is_empty());
    assert_eq!(s.history, ["Explain [Image #1] notation"]);
    load(&mut s, "child");
    s.insert("literal [Image #1]");
    assert!(enter(&mut s).drops.is_empty());
    assert_eq!(s.history, ["literal [Image #1]"]);
}

#[test]
fn clipboard_limit_and_non_chat_inputs_never_install_an_attachment() {
    let mut s = Screen::default();
    s.status.image_limit = Some(4);
    ctrl_v(&mut s);
    assert!(s.input.is_empty() && s.drops.is_empty());
    s.status.image_limit = None;
    for line in ["!pwd", "/resume "] {
        s.set_input(line.into());
        ctrl_v(&mut s);
        assert_eq!(s.input, line);
        assert!(s.drops.is_empty());
    }
    s.set_input("normal".into());
    press(&mut s, K::Char('f'), M::CONTROL);
    ctrl_v(&mut s);
    assert!(s.input.is_empty() && s.drops.is_empty());
    press(&mut s, K::Esc, M::NONE);
    ctrl_v(&mut s);
    assert_eq!(s.input, "normal[Image #1] ");
}

#[test]
fn a_switched_session_releases_images_pastes_and_history_recovery() {
    let mut s = Screen::default();
    load(&mut s, "previous");
    s.paste(&"x".repeat(1501));
    ctrl_v(&mut s);
    press(&mut s, K::Char('c'), M::CONTROL);
    assert!(s.cleared_drops.is_some());
    load(&mut s, "new");
    assert!(s.cleared_drops.is_none() && s.drops.is_empty() && s.pastes.is_empty());
    ctrl_v(&mut s);
    assert_eq!(s.input, "[Image #1] ");
}

#[test]
fn abandoning_an_edit_to_history_preserves_the_separately_cleared_draft() {
    let mut s = Screen::default();
    s.history.push("literal [Image #2]".into());
    ctrl_v(&mut s);
    press(&mut s, K::Char('c'), M::CONTROL);
    for _ in 0..2 {
        s.history(true);
        assert_eq!(s.drops.images["[Image #1]"], CLIP);
        s.history(true);
        assert!(s.drops.is_empty());
        // Replace recalled prose with a capture, then abandon that edit.
        s.set_input(String::new());
        ctrl_v(&mut s);
        s.history(false);
        assert_eq!(s.drops.images["[Image #1]"], CLIP);
        s.history(false);
        assert!(s.drops.is_empty());
    }
    s.history(true);
    s.history(true);
    assert_eq!(s.input, "literal [Image #2]");
    assert!(s.drops.is_empty());
}

#[test]
fn selecting_identical_history_text_does_not_submit_a_capture() {
    let mut s = Screen::default();
    s.history.push("[Image #1] ".into());
    ctrl_v(&mut s);
    s.open_prompt(crate::terminal::Prompt::History);
    s.accept("[Image #1] ");
    assert!(enter(&mut s).drops.is_empty());
}

#[test]
fn navigating_submitted_rows_keeps_captures_with_the_pending_draft() {
    let mut rows = vec![];
    for clipboard in [false, true] {
        for bits in 0..16u64 {
            let mut s = Screen {
                history: vec!["older".into(), "literal [Image #1]".into()],
                ..Default::default()
            };
            s.insert("pending ");
            if clipboard {
                ctrl_v(&mut s);
            }
            for i in 0..4 {
                let key = if bits & (1 << i) != 0 { K::Up } else { K::Down };
                press(&mut s, key, M::NONE);
                if s.input == "literal [Image #1]" {
                    assert!(s.drops.is_empty());
                } else if clipboard && s.input.starts_with("pending ") {
                    assert_eq!(s.drops.images["[Image #1]"], CLIP);
                }
            }
            let sent = enter(&mut s);
            let pending = sent.text.starts_with("pending ");
            if !pending {
                assert_eq!(s.history.last(), Some(&sent.text));
            }
            assert!(pending || matches!(sent.text.as_str(), "older" | "literal [Image #1]"));
            assert_eq!(sent.drops.images.len(), usize::from(clipboard && pending));
            if clipboard && pending {
                assert_eq!(sent.drops.images["[Image #1]"], CLIP);
            }
            rows.push([
                u64::from(clipboard),
                bits,
                u64::from(sent.text == "literal [Image #1]"),
                u64::from(sent.text == "older"),
                u64::from(sent.drops.images.contains_key("[Image #1]")),
            ]);
        }
    }
    crate::receipts::observe("navigation.json", &rows);
}

#[test]
fn attachment_labels_follow_saved_bytes_and_skip_clipboard_numbers() {
    let mut rows = vec![];
    for (size, expected) in [
        (40, "40 bytes"),
        (1023, "1023 bytes"),
        (1024, "1 KB"),
        (1536, "1 KB"),
        (1_048_575, "1023 KB"),
        (1_048_576, "1.0 MB"),
        (1_310_720, "1.2 MB"),
        (1_835_008, "1.8 MB"),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let store = Store(tmp.path().to_owned());
        let (route, mut session) = new_session(&store);
        let mut s = Screen::default();
        load(&mut s, &session.record.id);
        let path = tmp.path().join("shot\tname.png");
        let mut image = FILE.to_vec();
        image.resize(size, 0);
        fs::write(&path, &image).unwrap();
        ctrl_v(&mut s);
        s.paste(path.to_str().unwrap());
        assert_eq!(s.display_draft().0, "[Image #1] @[Image #2] ");
        fs::remove_file(path).unwrap();
        let sent = enter(&mut s);
        let (tx, rx) = mpsc::channel();
        let old = UPDATES.replace(Some(tx));
        let result = session.user(
            &store,
            &json!({}),
            &route,
            &sent.text,
            Some(&sent.drops),
            Delivery::Turn,
        );
        UPDATES.replace(old);
        result.unwrap();
        for update in rx.try_iter() {
            s.update(update);
        }
        let view = super::lines(&super::draw(&mut s, 105, 28)).join("\n");
        assert!(view.contains("[Image #1] @[Image #2]"), "{view}");
        assert_eq!(
            view.matches("[Image #1] clipboard · 17 bytes").count(),
            1,
            "{view}"
        );
        let label = view
            .lines()
            .find_map(|line| {
                line.split_once("[Image #2] shot\\tname.png · ")
                    .map(|(_, size)| size.trim())
            })
            .unwrap_or_else(|| panic!("{view}"));
        assert_eq!(label, expected);
        let parts = session.items.last().unwrap()["content"].as_array().unwrap();
        assert_eq!(parts[0]["text"], sent.text);
        assert_eq!(
            fs::read(session.dir.0.join("images/0001.png")).unwrap(),
            CLIP
        );
        let saved = fs::read(session.dir.0.join("images/0002.png")).unwrap();
        assert_eq!(saved, image);
        let mut row = vec![
            saved.len() as u64,
            (parts.len() - 1) as u64,
            view.matches("@[Image #1]").count() as u64,
        ];
        row.extend(label.bytes().map(u64::from));
        rows.push(row);
    }
    crate::receipts::observe("attachmentLabels.json", &rows);
}

#[test]
fn folded_prefix_dispatch_matrix() {
    let mut rows = Vec::new();
    for (kind, prefix) in ["!", "!!", "/quit "].into_iter().enumerate() {
        for (size, payload) in [
            "界".repeat(1500 - prefix.len()),
            "界".repeat(1501 - prefix.len()),
            "x\n".repeat(20),
            "x\n".repeat(21),
        ]
        .into_iter()
        .enumerate()
        {
            let raw = format!("{prefix}{payload}");
            for typed in [false, true] {
                for expand in [false, true] {
                    let mut s = Screen::default();
                    if typed {
                        s.insert(prefix);
                        s.paste(&payload);
                    } else {
                        s.paste(&raw);
                    }
                    if expand {
                        press(&mut s, K::Char('o'), M::CONTROL);
                    }
                    let folded = s.display_draft().0.starts_with("[Pasted text");
                    let shell = s.shell_mode();
                    let input = enter(&mut s);
                    assert_eq!(input.prompt(), raw);
                    s.history(true);
                    let recalled = enter(&mut s);
                    assert_eq!(recalled.prompt(), raw);
                    assert_eq!(input.local_text(), recalled.local_text());
                    rows.push(vec![
                        kind,
                        size,
                        typed as usize,
                        expand as usize,
                        folded as usize,
                        shell as usize,
                        input.local_text().is_none() as usize,
                        recalled.local_text().is_none() as usize,
                    ]);
                }
            }
        }
    }
    crate::receipts::observe("pasteDispatch.json", &rows);
}

#[test]
fn identical_pastes_keep_their_own_numbers_through_edits_and_undo() {
    let mut s = Screen::default();
    load(&mut s, "one");
    let body = format!("!private {}", "x".repeat(1501));
    let label = |n| format!("[Pasted text #{n} +1 lines]");
    s.paste(&body);
    assert_eq!(s.display_draft().0, label(1));
    press(&mut s, K::Backspace, M::NONE);
    s.paste(&body);
    assert_eq!(s.display_draft().0, label(2));
    press(&mut s, K::Home, M::NONE);
    s.paste(&body);
    let pair = format!("{}{}", label(3), label(2));
    assert_eq!(s.display_draft().0, pair);
    press(&mut s, K::Backspace, M::NONE);
    assert_eq!(s.display_draft().0, label(2));
    press(&mut s, K::Char('_'), M::CONTROL);
    assert_eq!(s.display_draft().0, pair);
    press(&mut s, K::Char('_'), M::ALT);
    assert_eq!(s.display_draft().0, label(2));
    press(&mut s, K::Char('_'), M::CONTROL);
    press(&mut s, K::Delete, M::NONE);
    assert_eq!(s.display_draft().0, label(3));
    s.paste(&body);
    press(&mut s, K::Char('w'), M::CONTROL);
    assert_eq!(s.display_draft().0, label(3));
    press(&mut s, K::Char('y'), M::CONTROL);
    s.insert(" question");
    let expected = format!("{}{} question", label(3), label(4));
    assert_eq!(s.display_draft().0, expected);
    let sent = enter(&mut s);
    assert!(sent.local_text().is_none());
    assert_eq!(sent.prompt(), format!("{body}{body} question"));
    assert_eq!(s.history.last().unwrap(), sent.prompt());
    s.history(true);
    assert_eq!(s.display_draft().0, expected);
    assert!(s.pasted_message());
    enter(&mut s);
    load(&mut s, "two");
    assert!(s.pastes.is_empty());
    s.paste(&body);
    assert_eq!(s.display_draft().0, label(1));
}

#[test]
fn folded_edits_preserve_contents_and_session_numbering() {
    let mut rows = vec![];
    for multiline in [false, true] {
        let mut s = Screen::default();
        for (id, ch) in [("first", "a"), ("first", "b"), ("second", "c")] {
            s.update(Update::Session(
                id.into(),
                vec![],
                vec![],
                Default::default(),
            ));
            let body = if multiline {
                format!("{ch}重要内容\n").repeat(30)
            } else {
                ch.repeat(1501)
            };
            s.paste(&body);
            let (label, _) = s.display_draft();
            let n = label
                .strip_prefix("[Pasted text #")
                .unwrap()
                .split_once(' ')
                .unwrap()
                .0
                .parse()
                .unwrap();
            let mut row = vec![n, s.input.chars().count()];
            for key in ['w', 'y', 'a', 'd', 'y'] {
                press(&mut s, K::Char(key), M::CONTROL);
                assert!(s.input.is_empty() || s.input == body);
                row.push(s.input.chars().count());
            }
            let submitted = enter(&mut s);
            assert_eq!(submitted.prompt(), body);
            row.push(submitted.prompt().chars().count());
            rows.push(row);
        }
    }
    crate::receipts::observe("pasteEdits.json", &rows);
}
