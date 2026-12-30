//! Exercise the full-screen UI without a host terminal, provider or reference checkout.

// Rust guideline compliant 2026-08-12

use super::{Screen, Status, Update, picker};
use crate::compaction::Budget;
use crossterm::event::{KeyCode as K, KeyEvent, KeyModifiers as M};
use ratatui::{Terminal, backend::TestBackend, buffer::Buffer, style::Modifier};
use std::sync::{atomic::AtomicBool, mpsc};

pub(super) fn draw(screen: &mut Screen, w: u16, h: u16) -> Buffer {
    // Existing layout snapshots inspect the settled view. Timing tests below
    // drive the same refresh and paint operations at explicit boundaries.
    let now = std::time::Instant::now();
    screen.refresh_activity(now, true);
    let settled = now + super::ACTIVITY_DELAY;
    screen.refresh_activity(settled, false);
    draw_at(screen, w, h, settled)
}

fn draw_at(screen: &mut Screen, w: u16, h: u16, now: std::time::Instant) -> Buffer {
    let mut terminal = Terminal::new(TestBackend::new(w, h)).unwrap();
    terminal.draw(|frame| screen.render(frame, now)).unwrap();
    terminal.backend().buffer().clone()
}

fn lines(buf: &Buffer) -> Vec<String> {
    buf.content
        .chunks(buf.area.width.into())
        .map(|row| {
            row.iter()
                .map(|c| c.symbol())
                .collect::<String>()
                .trim_end()
                .to_owned()
        })
        .collect()
}

fn press(s: &mut Screen, code: K, modifiers: M) -> Option<String> {
    let (tx, rx) = mpsc::channel();
    assert!(s.key(KeyEvent::new(code, modifiers), &tx, &AtomicBool::new(false)));
    rx.try_recv().ok().map(|line| line.text)
}

#[test]
fn welcome_and_shortcuts_fit_each_terminal_width() {
    for width in [32, 64, 100, 140] {
        let mut s = Screen::default();
        s.update(Update::Status(Status {
            model: "gpt-6.3-astra · high".into(),
            cwd: "~".into(),
            ..Status::default()
        }));
        let start = lines(&draw(&mut s, width, 24));
        if width == 32 {
            assert!(start[0].starts_with("  Coder  v"));
            assert_eq!(start[20], "› Ask anything · / commands · @");
            assert_eq!(start[21], "  files");
            // The permission takes priority over the end of a long model label.
            assert_eq!(start[23], "  gpt-6.3-astra · h…  bash off");
        } else {
            assert!(start[0].starts_with("  Coder  v"));
            assert_eq!(start[21], "› Ask anything · / commands · @ files");
            let left = "  gpt-6.3-astra · high   ? for shortcuts";
            let right = "voice off   bash off";
            let room = usize::from(width) - 2 - right.len();
            assert_eq!(start[23], format!("{left:<room$}{right}"));
        }
        press(&mut s, K::Char('?'), M::NONE);
        let help = lines(&draw(&mut s, width, 24));
        assert!(help[23].contains("ctrl+d    quit"));
        assert!(
            help.iter()
                .any(|row| row.contains("ctrl+r    search history"))
        );
    }
}

#[test]
fn streamed_markdown_has_styles_and_a_single_receipt() {
    let mut s = Screen::default();
    s.update(Update::Active(true));
    s.update(Update::Delta("**Cod".into()));
    s.update(Update::Delta("er ready**".into()));
    let frame = draw(&mut s, 100, 24);
    let rows = lines(&frame);
    let y = rows.iter().position(|l| l == " ├─ Coder ready").unwrap();
    assert!(frame[(4, y as u16)].modifier.contains(Modifier::BOLD));
    assert!(rows.iter().any(|l| l.contains("Writing…")));
    s.update(Update::Delta(
        "\n\n|a|b|\n|-|-|\n|A|B|\n\n```rust\nfn main() {}\n```".into(),
    ));
    s.update(Update::End);
    s.update(Update::Receipt("done".into()));
    s.update(Update::Active(false));
    let frame = draw(&mut s, 100, 24);
    let rows = lines(&frame);
    assert_eq!(rows.iter().filter(|l| l.contains("Coder ready")).count(), 1);
    assert_eq!(
        rows.iter().filter(|l| l.contains("✓ Worked for")).count(),
        1
    );
    assert!(
        rows.iter()
            .any(|l| l.contains("A") && l.contains("B") && !l.contains('|'))
    );
    let y = rows
        .iter()
        .position(|l| l.contains("fn main() {}"))
        .unwrap() as u16;
    assert_ne!(frame[(4, y)].fg, frame[(7, y)].fg);
}

#[test]
fn editing_respects_graphemes_and_preserves_history_draft() {
    let mut s = Screen::default();
    s.insert("cafe\u{301}👩‍💻");
    press(&mut s, K::Left, M::NONE);
    press(&mut s, K::Backspace, M::NONE);
    assert_eq!(s.input, "caf👩‍💻");
    press(&mut s, K::Delete, M::NONE);
    assert_eq!(s.input, "caf");
    s.history.push("older".into());
    press(&mut s, K::Up, M::NONE);
    assert_eq!(s.input, "older");
    press(&mut s, K::Down, M::NONE);
    assert_eq!(s.input, "caf");
    press(&mut s, K::Char('f'), M::CONTROL);
    s.insert("needle");
    press(&mut s, K::Esc, M::NONE);
    assert_eq!(s.input, "caf");
}

#[test]
fn pasted_image_paths_are_editable_and_keep_their_surrounding_text() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("Screenshot (1) 11.27.37\u{202f}AM.PNG");
    std::fs::write(&path, b"\x89PNG\r\n\x1a\n").unwrap();
    let name = path.to_str().unwrap();
    for spelling in [
        name.to_owned(),
        format!("'{name}'"),
        format!("\"{name}\""),
        format!(
            "{} ",
            name.replace(' ', "\\ ")
                .replace('(', "\\(")
                .replace(')', "\\)")
        ),
    ] {
        let mut s = Screen::default();
        s.insert("explain 🌱 here");
        s.cursor = "explain 🌱".len();
        s.paste(&spelling);
        assert_eq!(s.input, format!("explain 🌱 @\"{name}\" here"));
        s.set_input("look @".into());
        s.paste(&spelling);
        assert_eq!(s.input, format!("look @\"{name}\" "));
        s.insert("please");
        assert_eq!(
            press(&mut s, K::Enter, M::NONE),
            Some(format!("look @\"{name}\" please"))
        );
    }
}

#[test]
fn paste_keeps_nonattachments_commands_and_search_literal() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("shot.png");
    let name = path.to_str().unwrap();
    std::fs::write(&path, b"\x89PNG\r\n\x1a\n").unwrap();
    std::fs::write(dir.path().join("notes.txt"), "draft").unwrap();
    for literal in [
        format!("explain {name}"),
        format!("{name}\n{name}"),
        format!("@\"{name}\""),
        format!("{name}.missing.jpg"),
        dir.path().join("notes.txt").display().to_string(),
    ] {
        let mut s = Screen::default();
        s.paste(&literal);
        assert_eq!(s.input, literal);
    }
    for prefix in ["!cat ", "!!cat ", "/diff ", " /rename "] {
        let mut s = Screen::default();
        s.insert(prefix);
        s.paste(name);
        assert_eq!(s.input, format!("{prefix}{name}"));
    }
    for key in ['f', 'r'] {
        let mut s = Screen::default();
        press(&mut s, K::Char(key), M::CONTROL);
        s.paste(name);
        assert_eq!(s.input, name);
    }
}

#[test]
fn collapsed_content_round_trips_and_deletes_as_a_unit() {
    let mut s = Screen::default();
    let body = "hello\n".repeat(24);
    s.insert("context ");
    s.paste(&body);
    s.paste("@\"file name.png\"");
    assert_eq!(
        s.display_draft().0,
        "context [Pasted text #1 +24 lines]@[Image #1]"
    );
    press(&mut s, K::Backspace, M::NONE);
    assert_eq!(s.input, format!("context {body}"));
    press(&mut s, K::Backspace, M::NONE);
    assert_eq!(s.input, "context ");
    s.paste(&body);
    assert_eq!(
        press(&mut s, K::Enter, M::NONE),
        Some(format!("context {body}"))
    );
}
#[test]
fn confirmation_defaults_to_keeping_files() {
    for (key, want) in [(K::Enter, Some("keep")), (K::Esc, None)] {
        let (mut dialog, reply) = super::dialog::Dialog::local_picker(
            "Confirm?",
            "",
            vec![
                ("keep".into(), "Keep".into()),
                ("yes".into(), "Restore".into()),
            ],
        );
        assert!(dialog.event(crossterm::event::Event::Key(KeyEvent::new(key, M::NONE))));
        assert_eq!(reply.recv().unwrap().as_deref(), want);
    }
}
#[test]
fn queue_withdrawal_preserves_duplicates_and_restores_draft() {
    use super::{Input, Origin};

    let mut s = Screen::default();
    s.update(Update::Active(true));
    for _ in 0..2 {
        s.insert("same");
        assert!(press(&mut s, K::Enter, M::NONE).is_none());
    }
    press(&mut s, K::Up, M::NONE);
    assert_eq!(s.input, "same");
    assert_eq!(s.queued.lines().len(), 1);
    s.insert(" draft");
    s.update(Update::Receipt("interrupted".into()));
    assert_eq!(s.input, "same\n\nsame draft");
    assert_eq!(s.cursor, 4);
    assert!(s.queued.lines().is_empty());

    // Preexisting labels must remain literal. Inserted output is never
    // scanned recursively, and duplicating a capture sends it only once.
    let mut s = Screen::default();
    s.insert("literal [Command output #1]");
    for output in ["one [Command output #2]", "two @unselected.png"] {
        s.queued.lines().push_back(Input {
            origin: Origin::Shell,
            ..output.to_owned().into()
        });
    }
    s.update(Update::Receipt("interrupted".into()));
    assert_eq!(
        s.input,
        "[Command output #3]\n\n[Command output #4]\n\nliteral [Command output #1]"
    );
    s.insert("[Command output #4]");
    assert_eq!(
        s.drops.compose(&s.input).unwrap(),
        "one [Command output #2]\n\ntwo @unselected.png\n\nliteral [Command output #1]"
    );
    assert_eq!(s.drops.recall(&s.input), "literal [Command output #1]");
    assert!(s.drops.compose("@\"[Command output #3].png\"").is_none());

    // Submit four entries in every interleaving of shell results and typed
    // messages. The numeric text identifies the position, not its source.
    let mut rows = Vec::new();
    for mask in 0..16u64 {
        let mut s = Screen::default();
        s.update(Update::Active(true));
        for i in 0..4 {
            let text = (i + 1).to_string();
            if mask & (1 << i) == 0 {
                s.queued.lines().push_back(Input {
                    origin: Origin::Shell,
                    ..text.into()
                });
            } else {
                s.insert(&text);
                press(&mut s, K::Enter, M::NONE);
            }
        }
        press(&mut s, K::Up, M::NONE);
        let withdrawn = if s.input.is_empty() {
            0
        } else {
            s.input.parse().unwrap()
        };
        let mut row = vec![mask, withdrawn];
        s.update(Update::Receipt("interrupted".into()));
        assert!(s.queued.lines().is_empty());
        let prompt = s.drops.compose(&s.input).unwrap_or(s.input);
        row.extend(prompt.split("\n\n").map(|id| id.parse::<u64>().unwrap()));
        rows.push(row);
    }
    crate::receipts::observe("withdrawal.json", &rows);
}
#[test]
fn file_index_preserves_git_names_and_plain_dotfiles() {
    use std::{fs, process::Command};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join(".editorconfig"), "").unwrap();
    fs::write(root.join("old.pyc"), "").unwrap();
    for name in [".hidden", "node_modules", "__pycache__"] {
        fs::create_dir(root.join(name)).unwrap();
        fs::write(root.join(name).join("skip.txt"), "").unwrap();
    }
    assert_eq!(picker::files(root), [".editorconfig"]);
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", root)
            .current_dir(root)
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
    };
    git(&["init", "-q"]);
    fs::write(root.join(".gitignore"), "*.skip\n").unwrap();
    fs::write(root.join("ignored.skip"), "").unwrap();
    // Linux filesystems can store names that cannot be sent as UTF-8.
    #[cfg(target_os = "linux")]
    {
        use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
        fs::write(root.join(OsStr::from_bytes(b"bad\xffname")), "").unwrap();
    }
    let names = [
        "quoted\"name.py",
        "back\\slash.py",
        "tab\tname.py",
        "line\nname.py",
        "中文.py",
        "abc.py",
    ];
    for name in names {
        fs::write(root.join(name), "").unwrap();
    }
    for tracked in [false, true] {
        if tracked {
            git(&["add", "."]);
        }
        git(&["config", "core.fsmonitor", "touch monitor-ran; false"]);
        let paths = picker::files(root);
        assert!(!root.join("monitor-ran").exists());
        for name in names {
            assert!(paths.iter().any(|p| p == name), "{name:?} {paths:?}");
        }
        assert!(!paths.iter().any(|p| p.contains('\u{fffd}')
            || p.ends_with(".skip")
            || p.ends_with(".pyc")
            || p.starts_with("node_modules/")
            || p.starts_with("__pycache__/")));
        assert_eq!(picker::matches(&paths, ".py")[0], "@中文.py");
        git(&["config", "--unset", "core.fsmonitor"]);
    }
}

#[test]
fn completion_keeps_quoted_directories_and_command_arguments() {
    for folder in ["photos @home", "Joe's \"files\"", "A \"quote\"", "a b"] {
        let selected = format!("{folder}/photo image.png");
        let mut s = Screen {
            files: Some(vec!["a/".into(), format!("{folder}/"), selected.clone()]),
            files_loaded: Some(std::time::Instant::now()),
            ..Screen::default()
        };
        s.insert("read @");
        press(&mut s, K::Down, M::NONE);
        assert_eq!(press(&mut s, K::Tab, M::NONE), None);
        assert_eq!(s.selected, 0);
        assert_eq!(s.choices(), [format!("@{selected}")]);
        assert_eq!(press(&mut s, K::Enter, M::NONE), None);
        assert_eq!(
            s.input,
            format!("read @{} ", crate::images::quoted_path(&selected))
        );
        assert_eq!(
            crate::images::references(&s.input).next().unwrap().1,
            std::path::Path::new(&selected)
        );
        press(&mut s, K::Char('@'), M::NONE);
        press(&mut s, K::Char('a'), M::NONE);
        assert_eq!(s.choices()[0], "@a/");
    }
    let mut s = Screen {
        files: Some(vec!["folder name/file".into()]),
        files_loaded: Some(std::time::Instant::now()),
        ..Screen::default()
    };
    s.insert("see @folder\\ nam here");
    s.cursor -= " here".len();
    press(&mut s, K::Tab, M::NONE);
    assert_eq!(s.input, "see @\"folder name/file\" here");
    let mut s = Screen::default();
    s.insert("/nam");
    assert_eq!(s.choices(), ["/rename"]);
    assert_eq!(press(&mut s, K::Enter, M::NONE), None);
    assert_eq!(s.input, "/rename");
    s.set_input("/ren project notes".into());
    s.menu_closed = false;
    s.cursor = "/re".len();
    assert_eq!(s.choices()[0], "/resume");
    press(&mut s, K::Down, M::NONE);
    press(&mut s, K::Tab, M::NONE);
    assert_eq!(s.input, "/rename project notes");

    for alias in ["/exit", "/clear", "/branch"] {
        let mut s = Screen::default();
        s.commands
            .insert(format!("{}-extra", &alias[1..]), "similar".into());
        s.insert(alias);
        assert!(s.choices().is_empty());
        assert_eq!(press(&mut s, K::Enter, M::NONE).as_deref(), Some(alias));
    }
    let mut s = Screen::default();
    s.insert("/it");
    assert_eq!(press(&mut s, K::Enter, M::NONE), None);
    assert_eq!(s.input, "/quit");
}

#[test]
fn folder_prefix_beats_fuzzy_and_matches_ignore_case() {
    let paths = vec![
        "src/".into(),
        "src/ProjectReader.rs".into(),
        "my/Source.rs".into(),
    ];
    assert_eq!(super::picker::matches(&paths, "SR")[0], "@src/");
    assert_eq!(
        super::picker::matches(&paths, "pjrd"),
        ["@src/ProjectReader.rs"]
    );
}
#[test]
fn menu_selects_arguments_and_filters_session_titles() {
    let mut s = Screen::default();
    s.insert("/");
    let names = s.choices();
    for &(name, description) in super::input::COMMANDS {
        assert!(!description.is_empty());
        assert_eq!(
            names
                .iter()
                .filter(|s| s.strip_prefix('/') == Some(name))
                .count(),
            1,
            "{name}"
        );
    }
    assert!(lines(&draw(&mut s, 100, 24))[15].starts_with(" ❯ /diff"));
    s.insert("eff");
    assert_eq!(press(&mut s, K::Enter, M::NONE), None);
    assert_eq!(s.input, "/effort ");
    s.insert("l");
    assert_eq!(
        press(&mut s, K::Enter, M::NONE).as_deref(),
        Some("/effort low")
    );
    s.update(Update::Picker(picker::Sessions {
        entries: vec![
            ("abc".into(), "Draft".into(), None),
            ("xyz".into(), "Port\x1b[1m".into(), None),
        ],
        ..Default::default()
    }));
    s.insert("port");
    assert_eq!(s.choices(), ["/resume xyz"]);
    assert!(!s.sessions[1].1.contains('\x1b'));
    assert_eq!(
        press(&mut s, K::Enter, M::NONE).as_deref(),
        Some("/resume xyz")
    );
}

#[test]
fn running_command_becomes_expandable_output() {
    let mut s = Screen::default();
    s.update(Update::Active(true));
    s.update(Update::Tool(super::Step::new(
        "example".into(),
        String::new(),
        false,
    )));
    s.update(Update::ToolProgress(super::clean("live\x1b[2J\n")));
    let frame = lines(&draw(&mut s, 100, 24)).join("\n");
    assert!(frame.contains("Running…") && frame.contains("live") && !frame.contains('\x1b'));
    s.update(Update::ToolEnd(
        "one\ntwo\nthree\nhidden\nfive\nsix\nseven\n[exit 0, 1.2s]".into(),
    ));
    s.update(Update::Active(false));
    let frame = lines(&draw(&mut s, 100, 24)).join("\n");
    assert!(frame.contains("Ran 1 shell command") && !frame.contains("hidden"));
    press(&mut s, K::Char('o'), M::CONTROL);
    assert!(lines(&draw(&mut s, 100, 24)).join("\n").contains("hidden"));
}

#[test]
fn resize_keeps_long_multiline_drafts_and_status() {
    let mut s = Screen::default();
    s.update(Update::Status(Status {
        budget: Some(astra_budget(262_500)),
        cost: Some("$0.37".into()),
        ..Status::default()
    }));
    let draft = "こんにちは\n".repeat(25) + "end";
    s.insert(&draft);
    for (w, h) in [(1, 1), (12, 6), (20, 8), (32, 24), (140, 24)] {
        let rows = lines(&draw(&mut s, w, h));
        if w >= 12 {
            assert!(rows.iter().any(|l| l.contains("end")));
        }
        if w == 140 {
            assert!(rows[22].contains("25%") && rows[23].contains("$0.37"));
        }
        assert_eq!(s.input, draft);
    }
}

#[test]
fn drag_selection_uses_terminal_columns_for_wide_text() {
    let mut s = Screen::default();
    s.insert("A界B");
    s.drag = Some(((21, 5), (21, 2)));
    draw(&mut s, 100, 24);
    assert_eq!(s.selection, "A界B");
}

#[test]
fn vim_and_summary_modes_apply_to_the_current_session() {
    let mut s = Screen::default();
    s.update(Update::Preferences {
        theme: "light".into(),
        thinking: "off".into(),
        vim: true,
        mouse: false,
    });
    s.insert("rustX");
    press(&mut s, K::Esc, M::NONE);
    press(&mut s, K::Char('x'), M::NONE);
    press(&mut s, K::Char('A'), M::NONE);
    assert_eq!(s.input, "rust");
    assert!(!s.normal);
    s.update(Update::Active(true));
    s.update(Update::Thought("Checking sources".into()));
    assert!(
        !lines(&draw(&mut s, 100, 24))
            .join("\n")
            .contains("Checking sources")
    );
    s.update(Update::Preferences {
        theme: "dark".into(),
        thinking: "full".into(),
        vim: false,
        mouse: true,
    });
    s.update(Update::End);
    assert!(
        lines(&draw(&mut s, 100, 24))
            .join("\n")
            .contains("◇ Checked sources")
    );
}

fn astra_budget(used: u64) -> Budget {
    Budget {
        used,
        window: 1_050_000,
        price_ceiling: None,
        reserve: 16_384,
        limit: 1_033_616,
    }
}

#[test]
fn ruler_shows_context_counts_and_theme_colors_at_each_boundary() {
    for theme in ["dark", "light"] {
        let mut s = Screen {
            theme: super::Theme::new(theme),
            ..Screen::default()
        };
        let p = s.theme;
        for (used, ink) in [
            (420_000, p.accent),
            (734_999, p.accent),
            (735_000, p.warning),
            (944_999, p.warning),
            (945_000, p.critical),
        ] {
            s.status.budget = Some(astra_budget(used));
            let buf = draw(&mut s, 100, 24);
            let rows = lines(&buf);
            assert!(rows[21].starts_with("  0▕─"));
            assert!(rows[21].ends_with("──▏1.05M"));
            assert_eq!(buf[(4, 21)].fg, ink);
            assert_eq!(buf[(4, 22)].fg, ink);
            if used == 420_000 {
                assert_eq!((4..91).take_while(|&x| buf[(x, 21)].fg == ink).count(), 35);
                assert!(rows[22].contains("420k used (40%)"));
                assert!(rows[22].contains("614k available"));
                assert!(rows[22].ends_with("16k reserve"));
            }
        }
    }
}

#[test]
fn ruler_prices_the_active_model_and_keeps_the_usage_overlay() {
    use crate::{auth::Store, usage::Meter};
    use serde_json::{Value, json};

    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().to_owned());
    let mut meter = Meter::new(&store, "openai/gpt-6.3-astra@work", &Value::Null);
    let tier = meter.price_break().unwrap();
    assert_eq!(tier.above, 272_000);
    for (count, rate) in [(272_000_u64, 8.), (272_001, 16.)] {
        let bill = meter.record(&json!({"input_tokens":count,"output_tokens":0}), false);
        assert!((bill.cost.unwrap() - count as f64 * rate / 1e6).abs() < 1e-9);
    }
    for theme in ["dark", "light"] {
        let mut s = Screen {
            theme: super::Theme::new(theme),
            ..Screen::default()
        };
        let p = s.theme;
        s.status.price_break = Some(tier);
        for used in [0, 809, 272_000, 272_001, 420_000] {
            s.status.budget = Some(astra_budget(used));
            let buf = draw(&mut s, 100, 24);
            let rows = lines(&buf);
            // 23 lower-rate cells, then 65 higher-rate cells including the reserve.
            for x in 4..91 {
                let rate = if x < 27 { p.ok } else { p.err };
                assert_eq!(buf[(x, 21)].bg, super::theme::blend(p.band, rate, 0.18));
            }
            assert_eq!(buf[(91, 21)].bg, super::theme::blend(p.band, p.err, 0.30));
            assert_eq!(buf[(91, 21)].fg, buf[(90, 21)].fg);
            assert_eq!(rows[21].matches('─').count(), 88);
            assert_eq!(buf[(4, 21)].fg == p.accent, used > 0);
            assert!(rows[21].starts_with("  0▕─"));
            assert!(!rows[21].contains('━'));
            assert!(rows[21].ends_with("──▏1.05M"));
            let label = rows[22].find("2× input price >272k").unwrap();
            let x = rows[22][..label].chars().count() as u16;
            assert_eq!(
                buf[(x, 22)].fg,
                if used > tier.above { p.err } else { p.dim }
            );
            assert!(rows[22].ends_with("16k reserve"));
        }
        for width in 12..=140 {
            let rows = s.ruler(width, astra_budget(809));
            assert!(rows.iter().all(|row| row.width() <= width));
            let mut budget = astra_budget(0);
            budget.price_ceiling = Some(tier.above);
            budget.limit = tier.above - budget.reserve;
            let rows = s.ruler(width, budget);
            assert!(rows.iter().all(|row| row.width() <= width));
            if let Some(track) = rows.first() {
                let red = super::theme::blend(p.band, p.err, 0.18);
                let cells = &track.spans[1..track.spans.len() - 1];
                let split = cells.iter().position(|c| c.style.bg == Some(red)).unwrap();
                for (x, c) in cells.iter().enumerate() {
                    assert_eq!(c.content, if x == split { "▏" } else { " " });
                    assert!(c.style.add_modifier.contains(Modifier::CROSSED_OUT));
                }
                assert_eq!(
                    cells[split].style.fg,
                    Some(super::theme::blend(p.rule, p.err, 0.36))
                );
                budget.used = 630_000;
                let filled = s.ruler(width, budget);
                let junction = &filled[0].spans[split + 1];
                assert_eq!(junction.content, "▏");
                assert!(junction.style.add_modifier.contains(Modifier::CROSSED_OUT));
                assert_eq!(junction.style.bg, Some(red));
                assert_eq!(junction.style.fg, Some(p.accent));
            }
        }
        let narrow = lines(&draw(&mut s, 32, 24));
        assert!(!narrow[22].contains("rate"));
        assert!(narrow[22].contains("40%"));
        s.status.price_break = None;
        let flat = draw(&mut s, 100, 24);
        assert_eq!(flat[(60, 21)].fg, p.rule);
        assert_eq!(flat[(91, 21)].fg, p.rule);
        assert_eq!(flat[(91, 21)].bg, super::theme::blend(p.band, p.dim, 0.30));
        assert!(!lines(&flat)[22].contains("rate"));
    }
}

#[test]
fn ruler_labels_follow_the_reserve_without_bold_usage() {
    use crate::{auth::Store, compaction::Policy, usage::Meter};
    use serde_json::{Value, json};

    let home = tempfile::tempdir().unwrap();
    let model = "gpt-6.3-astra";
    let meter = Meter::new(&Store(home.path().to_owned()), model, &Value::Null);
    let mut rows = Vec::new();
    for (case, settings) in [
        Value::Null,
        json!({"enabled":true,"threshold_tokens":450_000}),
        json!({"enabled":false}),
        json!({"reserve_tokens":0}),
        json!({"threshold_tokens":50_000}),
    ]
    .iter()
    .enumerate()
    {
        let policy = Policy::resolve(settings, "openai-responses", model, &meter).unwrap();
        let mut screen = Screen::default();
        screen.status.price_break = meter.price_break();
        for width in [40, 81, 100, 121] {
            if width == 40 && case != 4 {
                continue;
            }
            for used in [0, 809] {
                screen.status.budget = policy.budget(used);
                let buf = draw(&mut screen, width, 24);
                let label = &lines(&buf)[22];
                let usage = match (width, used) {
                    (40, 0) => "0 (0%)",
                    (40, _) => "809 (<1%)",
                    (_, 0) => "0 used (0%)",
                    _ => "809 used (<1%)",
                };
                let x = label.find(usage).unwrap_or_else(|| panic!("{label}")) as u16;
                let bold = (x..x + usage.len() as u16)
                    .filter(|&x| buf[(x, 22)].modifier.contains(Modifier::BOLD))
                    .count();
                assert_eq!(bold, 0);
                let pos = label
                    .find(if width == 40 {
                        "16k res"
                    } else {
                        "16k reserve"
                    })
                    .map(|x| label[..x].chars().count());
                assert_eq!(pos.is_some(), case != 3);
                rows.push([
                    case,
                    width as usize,
                    used as usize,
                    bold,
                    pos.unwrap_or(0),
                    x as usize,
                ]);
            }
        }
    }
    crate::receipts::observe("rulerLabels.json", &rows);
}

#[test]
fn ruler_projects_compaction_settings() {
    use crate::{auth::Store, compaction::Policy, usage::Meter};
    use serde_json::{Value, json};

    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().to_owned());
    let model = "gpt-6.3-astra";
    let meter = Meter::new(&store, model, &Value::Null);
    let mut rows = Vec::new();
    for (i, config) in [
        Value::Null,
        json!({"enabled":true,"threshold_tokens":100_000}),
        json!({"enabled":true,"threshold_tokens":450_000}),
        json!({"enabled":false}),
        json!({"reserve_tokens":0}),
        json!({"model_overrides":{"openai-responses/gpt-6.3-astra":{"reserve_tokens":32_768}}}),
        json!({"enabled":true,"threshold_tokens":100_000,
            "model_overrides":{"openai-responses/gpt-6.3-astra":{"threshold_tokens":500_000}}}),
        json!({"enabled":true,"threshold_tokens":1_050_000}),
        json!({"enabled":true,"threshold_tokens":260_000}),
        json!({"enabled":true,"threshold_tokens":100_000,"reserve_tokens":0}),
        json!({"enabled":true,"threshold_tokens":1,"reserve_tokens":1}),
    ]
    .iter()
    .enumerate()
    {
        let budget = Policy::resolve(config, "openai-responses", model, &meter)
            .unwrap()
            .budget(0)
            .unwrap();
        let mut s = Screen::default();
        s.status.budget = Some(budget);
        s.status.price_break = meter.price_break();
        let p = s.theme;
        let tint = |ink, alpha| super::theme::blend(p.band, ink, alpha);
        for width in [40, 81, 100, 121] {
            let buf = draw(&mut s, width, 24);
            let line = &buf.content[21 * width as usize..22 * width as usize];
            let end = line.iter().rposition(|c| c.symbol() == "▏").unwrap();
            let track = &line[4..end];
            let n = track.len();
            let mut tick = 0;
            let mut red = n;
            let mut start = n;
            let mut stop = n;
            for (x, cell) in track.iter().enumerate() {
                if cell.symbol() == "▏" {
                    assert_eq!(tick, 0);
                    tick = x;
                } else {
                    assert_eq!(
                        cell.symbol(),
                        if budget.marker().is_some() {
                            " "
                        } else {
                            "─"
                        }
                    );
                }
                assert_eq!(
                    cell.modifier.contains(Modifier::CROSSED_OUT),
                    budget.marker().is_some()
                );
                let high = [tint(p.err, 0.18), tint(p.err, 0.30)].contains(&cell.bg);
                if high {
                    red = red.min(x);
                }
                assert_eq!(high, x >= red);
                let ink = if high { p.err } else { p.ok };
                assert_eq!(cell.fg, super::theme::blend(p.rule, ink, 0.36));
                if cell.bg == tint(ink, 0.30) {
                    assert!(start == n || stop == x);
                    start = start.min(x);
                    stop = x + 1;
                } else {
                    assert_eq!(cell.bg, tint(ink, 0.18), "unexpected background at {x}");
                }
            }
            if i == 0 {
                assert_eq!((tick, stop), (red, red));
                assert!(lines(&buf)[22].contains("256k to compact"));
            }
            if budget.reserve == 0 {
                assert_eq!((start, stop), (n, n));
            } else if budget.price_ceiling.is_some() {
                assert_eq!(stop, tick);
            } else if tick != 0 {
                assert_eq!(start, tick);
                assert!(stop > start);
            }
            let strokes = track
                .iter()
                .filter(|c| c.symbol() == "─" || c.modifier.contains(Modifier::CROSSED_OUT))
                .count();
            // Measure the leading edge in half cells so a centered junction
            // in the correct column cannot pass as an aligned divider.
            let edge = track
                .iter()
                .enumerate()
                .find_map(|(x, c)| match c.symbol() {
                    "▏" => Some(2 * x),
                    "┼" => Some(2 * x + 1),
                    _ => None,
                })
                .unwrap_or(0);
            rows.push([
                i,
                n,
                budget.limit as usize,
                tick,
                red,
                start,
                stop,
                strokes,
                edge,
            ]);
        }
    }
    crate::receipts::observe("priceRuler.json", &rows);
}

#[test]
fn ruler_suppresses_unknown_flat_and_unreachable_rates_and_honors_overrides() {
    use crate::{auth::Store, usage::Meter};
    use serde_json::{Value, json};

    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().to_owned());
    for model in ["unknown", "gpt-6-astra", "claude-opus-4-8"] {
        assert!(
            Meter::new(&store, model, &Value::Null)
                .price_break()
                .is_none()
        );
    }
    let custom = |pricing| {
        Meter::new(
            &store,
            "gpt-6.3-astra",
            &json!({"pricing_per_token":pricing}),
        )
        .price_break()
    };
    for long in [json!(null), json!([2, 0, 2, 9]), json!([3, -1, 3, 5])] {
        assert!(custom(json!({"per_million":[2,0,2,5],"long":long})).is_none());
    }
    let discount = custom(json!({"input":2,"output":3,"long_above":100_001,
        "long":{"input":1,"output":3}}))
    .unwrap();
    assert_eq!(discount.above, 100_001);
    assert!(!discount.increases);
    let mut s = Screen::default();
    s.status.price_break = Some(discount);
    s.status.budget = Some(astra_budget(0));
    let buf = draw(&mut s, 100, 24);
    assert_eq!(
        buf[(91, 21)].bg,
        super::theme::blend(s.theme.band, s.theme.ok, 0.30)
    );
    assert_eq!(
        buf[(5, 21)].bg,
        super::theme::blend(s.theme.band, s.theme.err, 0.18)
    );
    assert_eq!(
        buf[(60, 21)].bg,
        super::theme::blend(s.theme.band, s.theme.ok, 0.18)
    );
    assert!(lines(&buf)[22].contains("lower input price >100,001"));
    s.status.price_break = Meter::new(&store, "claude-haiku-5-5", &Value::Null).price_break();
    assert!(lines(&draw(&mut s, 100, 24))[22].contains("5× input price >100k"));
    // Synced prices override the Astra fallback. Do not retain a stale band.
    store
        .write(
            "models.json",
            br#"{"models":{"gpt-6.3-astra":{"pricing":{"input":1,"output":3}}}}"#,
        )
        .unwrap();
    assert!(
        Meter::new(&store, "gpt-6.3-astra", &Value::Null)
            .price_break()
            .is_none()
    );
}

#[test]
fn ruler_distinguishes_early_compaction_from_reserved_space() {
    let mut s = Screen::default();
    s.status.budget = Some(Budget {
        window: 100_000,
        price_ceiling: None,
        used: 25_000,
        limit: 50_000,
        reserve: 10_000,
    });
    // 94 columns leave 83 cells between the labels, including the marker.
    let buf = draw(&mut s, 94, 24);
    let rows = lines(&buf);
    let reserve = super::theme::blend(s.theme.band, s.theme.dim, 0.30);
    assert_eq!(buf[(46, 21)].symbol(), "▏");
    assert!(buf[(46, 21)].modifier.contains(Modifier::CROSSED_OUT));
    assert_eq!(buf[(46, 21)].fg, s.theme.rule);
    let shaded = (0..94).filter(|&x| buf[(x, 21)].bg == reserve);
    assert!(shaded.eq(46..54));
    assert!(rows[22].contains("25k to compact"));
    assert_eq!(rows[22].find("10k reserve"), Some(44));
    s.update(Update::Edit {
        live: None,
        note: "Context compacted".into(),
        counts: Some((25_000, 8_000)),
        animate: true,
    });
    let rows = lines(&draw(&mut s, 94, 24));
    assert!(rows[22].contains("8k used (8%)"));
    assert!(rows[22].contains("42k to compact"));
    s.update(Update::Delta("next response".into()));
    assert!(
        !lines(&draw(&mut s, 94, 24))
            .join("")
            .contains("next response")
    );
    s.update(Update::End);
    assert!(s.edit.is_none());
    assert!(
        lines(&draw(&mut s, 94, 24))
            .join("")
            .contains("next response")
    );
}

#[test]
fn context_edits_keep_the_command_gutter_and_copy_only_the_notice() {
    use super::{Entry, Step};
    let mut s = Screen::default();
    for cmd in ["echo one", "echo two"] {
        s.update(Update::Tool(Step::new(cmd.into(), String::new(), false)));
        s.update(Update::ToolEnd("[exit 0]".into()));
    }
    let note = crate::history::edit_note(&serde_json::json!({
        "tokens_before":140100, "tokens_after_est":112700
    }));
    assert_eq!(note, "Context edited · 140.1K → ≈112.7K tokens (-20%)");
    s.update(Update::Edit {
        live: None,
        note: note.clone(),
        counts: None,
        animate: false,
    });
    s.log.push(Entry::Reply("Next reply".into()));
    let mut observed = Vec::new();
    for width in [64, 51, 30, 64] {
        s.drag = None;
        let screen = lines(&draw(&mut s, width, 24));
        let first = screen
            .iter()
            .position(|line| line.contains("Context edited"))
            .unwrap();
        let end = screen
            .iter()
            .position(|line| line.contains("Next reply"))
            .unwrap()
            - 1;
        assert_eq!(screen[first - 1], " ├─ Ran 2 shell commands");
        assert_eq!(screen[end], " │");
        for (i, line) in screen[first..end].iter().enumerate() {
            let prefix = if i == 0 { " ├─ " } else { " │  " };
            assert!(line.starts_with(prefix), "{line:?}");
            let text = line.strip_prefix(prefix).unwrap();
            observed.push([
                usize::from(width),
                line.chars().count() - text.chars().count(),
                usize::from(s.copy_rows[first + i].prefix),
                text.chars().count(),
            ]);
        }
        s.drag = Some(((first as u16, 0), ((end - 1) as u16, width - 1)));
        draw(&mut s, width, 24);
        assert_eq!(s.selection, note);
    }
    crate::receipts::observe("contextGutter.json", &observed);
}

#[test]
fn ruler_updates_every_edit_but_animates_only_substantial_text_changes() {
    let mut s = Screen::default();
    s.status.budget = Some(astra_budget(10_000));
    for (before, after, animate, expected) in [
        (10_000, 100_000, false, false),
        (100_000, 100_100, true, false),
        (100_100, 200_000, true, true),
        (200_000, 20_000, true, true),
    ] {
        s.update(Update::Edit {
            live: None,
            note: "Context edited".into(),
            counts: Some((before, after)),
            animate,
        });
        assert_eq!(s.status.budget.as_ref().unwrap().used, after);
        assert_eq!(s.edit.is_some(), expected);
        if let Some((_, from, to)) = s.edit {
            assert_eq!(to > from, after > before);
        }
    }
}

#[test]
fn ruler_adapts_to_tiny_terminals_menus_and_empty_sessions() {
    let mut s = Screen::default();
    s.status.budget = Some(astra_budget(0));
    let start = lines(&draw(&mut s, 100, 24));
    assert!(start[21].starts_with("  0▕─"));
    assert!(start[21].ends_with("──▏1.05M"));
    assert!(!start[21].contains('━'));
    assert!(start[22].contains("0 used (0%)"));
    s.status.budget = Some(astra_budget(970_000));
    let narrow = lines(&draw(&mut s, 32, 24));
    assert!(narrow[22].contains("64k free"));
    assert!(narrow[22].contains("92%"));
    let short = lines(&draw(&mut s, 64, 10));
    assert!(short[9].contains("92%"));
    assert!(!short.join("").contains('┼'));
    s.insert("/");
    let menu = lines(&draw(&mut s, 100, 24));
    assert!(menu[15].starts_with(" ❯ /diff"));
    assert!(!menu.join("").contains('┼'));
    s.set_input(String::new());
    for w in 12..=140 {
        for used in [0, 1, 500, 1000, 2000] {
            let rows = s.ruler(
                w,
                Budget {
                    used,
                    window: 1000,
                    price_ceiling: None,
                    limit: 1000,
                    reserve: 0,
                },
            );
            assert!(
                rows.iter()
                    .all(|l| l.width() <= w && !l.to_string().contains('┼'))
            );
        }
    }
}

#[test]
fn session_header_is_plain_text_at_every_width() {
    for theme in ["light", "dark"] {
        for width in [32, 59, 60, 64, 100] {
            let lines =
                super::Theme::new(theme).banner(width, "gpt", "gateway", "api key", "~/src");
            let rows: Vec<_> = lines.iter().map(ToString::to_string).collect();
            assert_eq!(
                rows,
                [
                    concat!("  Coder  v", env!("CARGO_PKG_VERSION")),
                    "  gpt · gateway",
                    "  api key",
                    "  ~/src"
                ]
            );
        }
    }
}

#[test]
fn session_picker_manages_other_folders_with_confirmation() {
    let temp = tempfile::tempdir().unwrap();
    let store = crate::auth::Store(temp.path().to_owned());
    let dir = crate::auth::Store(temp.path().join("sessions/example"));
    std::fs::create_dir_all(&dir.0).unwrap();
    dir.write(
        "session.json",
        serde_json::json!({"id":"example","title":"Past","cwd":temp.path()})
            .to_string()
            .as_bytes(),
    )
    .unwrap();
    dir.write("config.json", br#"{"model":"demo"}"#).unwrap();
    dir.write("messages.json", br#"[{"time":1,"text":"hello"}]"#)
        .unwrap();
    let mut s = Screen::default();
    s.update(Update::Picker(
        picker::Sessions::new(&store, "active").unwrap(),
    ));
    assert!(s.choices().is_empty());
    press(&mut s, K::Char('a'), M::CONTROL);
    assert_eq!(s.choices(), ["/resume example"]);
    press(&mut s, K::Char('r'), M::CONTROL);
    press(&mut s, K::Char('u'), M::CONTROL);
    s.paste("Revised");
    press(&mut s, K::Enter, M::NONE);
    assert_eq!(crate::history::Record::load(&dir).unwrap().title, "Revised");
    let mut rows = vec![];
    for busy in [true, false] {
        let held = busy.then(|| crate::history::lock(&dir).unwrap());
        for confirm in [false, true] {
            press(&mut s, K::Char('d'), M::CONTROL);
            press(
                &mut s,
                if confirm { K::Char('y') } else { K::Enter },
                M::NONE,
            );
            let moved = temp.path().join("trash/example/.trashed-at").is_file();
            let present = dir.0.is_dir();
            let choices = s.choices().len();
            assert_eq!(moved, confirm && !busy, "busy={busy} confirm={confirm}");
            assert_eq!(present, !moved);
            assert_eq!(choices, usize::from(present));
            rows.push([
                usize::from(busy),
                usize::from(confirm),
                usize::from(present),
                usize::from(moved),
                choices,
            ]);
        }
        drop(held);
    }
    crate::receipts::observe("pickerActions.json", &rows);
}

#[test]
fn busy_image_drafts_require_resubmission_and_keep_original_bytes_through_recall() {
    let root = tempfile::tempdir().unwrap();
    let first = root.path().join("one.png");
    let second = root.path().join("two files.png");
    let png = b"\x89PNG\r\n\x1a\nfirst";
    let mut rows = Vec::new();
    for width in [0, 1, 2, 3, 4, 5, 7, 11] {
        std::fs::write(&first, png).unwrap();
        std::fs::write(&second, b"\x89PNG\r\n\x1a\nsecond").unwrap();
        let mut s = Screen::default();
        s.update(Update::Active(true));
        s.insert("compare ");
        let wire = format!(
            "{} {} ",
            first.display(),
            second.display().to_string().replace(' ', "\\ ")
        );
        if width == 0 {
            s.paste(&wire);
        } else {
            // Some terminals deliver several ordinary key batches per file.
            for (i, c) in wire.chars().enumerate() {
                let key = KeyEvent::new(K::Char(c), M::NONE);
                if !s.capture_drop(key, i % width == 0) {
                    assert!(press(&mut s, key.code, key.modifiers).is_none());
                }
            }
        }
        if width == 1 {
            // Individually typed paths remain editable until submission.
            assert_eq!(s.input, format!("compare {wire}"));
            assert!(s.drops.is_empty());
            assert!(press(&mut s, K::Enter, M::NONE).is_none());
            assert!(s.queued.lines().is_empty());
            rows.push(vec![
                width as u64,
                s.queued.lines().len() as u64,
                s.input.matches('@').count() as u64,
                s.drops.images.len() as u64,
            ]);
            continue;
        }
        assert_eq!(s.display_draft().0, "compare @[Image #1] @[Image #2] ");
        std::fs::write(&first, b"replacement").unwrap();
        std::fs::remove_file(&second).unwrap();
        assert!(press(&mut s, K::Enter, M::NONE).is_none());
        assert_eq!(s.display_draft().0, "compare @[Image #1] @[Image #2] ");
        let queued = s.queued.lines().len();
        assert_eq!(queued, 0);
        s.update(Update::Receipt("done".into()));
        press(&mut s, K::Char('c'), M::CONTROL);
        press(&mut s, K::Up, M::NONE);
        let (tx, rx) = mpsc::channel();
        s.key(
            KeyEvent::new(K::Enter, M::NONE),
            &tx,
            &AtomicBool::new(false),
        );
        let sent = rx.try_recv().unwrap();
        assert_eq!(sent.drops.images[first.to_str().unwrap()], png);
        assert_eq!(
            sent.drops.images[second.to_str().unwrap()],
            b"\x89PNG\r\n\x1a\nsecond"
        );
        assert!(s.drops.is_empty());
        rows.push(vec![
            width as u64,
            queued as u64,
            sent.text.matches('@').count() as u64,
            sent.drops.images.len() as u64,
            sent.drops.images[first.to_str().unwrap()][8].into(),
            sent.drops.images[second.to_str().unwrap()][8].into(),
            s.drops.images.len() as u64,
        ]);
    }
    crate::receipts::observe("busyDrops.json", &rows);
}

#[test]
fn retry_discards_the_interrupted_reply_only() {
    use super::{Entry, Step};
    let mut s = Screen {
        thinking: "full".into(),
        ..Default::default()
    };
    s.update(Update::Delta("previous answer".into()));
    s.update(Update::End);
    s.update(Update::Thought("temporary summary".into()));
    s.update(Update::ThoughtEnd(true));
    s.update(Update::Delta("partial answer".into()));
    s.update(Update::Continuation(vec!["provisional".into()]));
    s.update(Update::Delta("Hello there".into()));
    s.update(Update::Thought("discarded".into()));
    let before = lines(&draw(&mut s, 100, 24)).join("\n");
    assert!(
        before.contains("temporary summary") && before.contains("provisional"),
        "{before}"
    );
    s.update(Update::Retry);
    assert!(s.thought.is_empty());
    assert_eq!(s.streamed, "previous answer".len());
    s.update(Update::Delta("Hello there, completed".into()));
    s.update(Update::End);
    let view = lines(&draw(&mut s, 100, 24)).join("\n");
    assert!(view.contains("previous answer"));
    assert_eq!(view.matches("Hello there").count(), 1);
    assert!(view.contains("completed"));
    assert!(!view.contains("temporary") && !view.contains("provisional"));

    // Exercise both command slots while the log reaches its retention
    // limit. The oldest provisional entry is evicted before settlement.
    let mut rows = Vec::new();
    for mask in 0..16u64 {
        for success in [false, true] {
            let mut log = super::Log::default();
            log.stream_entry(Entry::User("evicted".into()));
            for _ in 0..9994 {
                log.push(Entry::Note(String::new(), true));
            }
            for i in 0..4 {
                let entry = Entry::Note((i + 1).to_string(), true);
                if mask & (1 << i) != 0 {
                    log.stream_entry(entry);
                } else {
                    log.push(entry);
                }
                if i == 0 {
                    log.foreground(Step::new("manual".into(), String::new(), true));
                } else if i == 2 {
                    log.add_step(Step::new("agent".into(), String::new(), false));
                }
            }
            if success {
                log.commit();
            }
            log.rollback();
            log.update_foreground("5".into(), true);
            log.update_step("6".into(), true);
            let mut row = vec![mask, success.into()];
            for (_, entry) in log.entries.iter().skip(9994) {
                let value = match entry {
                    Entry::Note(text, _) => text,
                    Entry::Commands(group) => &group[0].output,
                    _ => panic!("unexpected transcript entry"),
                };
                row.push(value.parse().unwrap());
            }
            rows.push(row);
        }
    }
    crate::receipts::observe("transcript.json", &rows);
}

#[test]
fn missing_credentials_restore_the_original_draft_and_dropped_bytes() {
    let mut screen = Screen::default();
    let mut input = super::Input::from("inspect @pic.png".to_owned());
    input.drops.images.insert("pic.png".into(), vec![1, 2, 3]);
    screen.update(Update::Delivered(input.text.clone()));
    screen.insert("later");
    screen.update(Update::Restore(input));
    assert!(screen.log.entries.is_empty());
    assert_eq!(screen.input, "inspect @pic.png\n\nlater");
    assert_eq!(screen.cursor, "inspect @pic.png".len());
    assert_eq!(screen.drops.images["pic.png"], [1, 2, 3]);
}

#[test]
fn terminal_sequences_are_removed_without_losing_text_or_indentation() {
    let message =
        "a\x1b[2Jb\x1b]52;c;cGFzdGVk\x1b\\c\x1b]8;;https://example.test\x1b\\link\x1b]8;;\x1b\\";
    assert_eq!(super::clean(message), "abclink");
    assert_eq!(super::clean("one\ntwo\tthree"), "one\ntwo\tthree");
}

#[test]
fn ctrl_d_while_busy_warns_in_the_footer_then_quits() {
    let mut s = Screen::default();
    s.update(Update::Active(true));
    assert_eq!(press(&mut s, K::Char('d'), M::CONTROL), None);
    assert!(
        lines(&draw(&mut s, 40, 12))
            .iter()
            .any(|row| row.contains("Ctrl-D again"))
    );
    assert!(s.log.entries.is_empty());
    s.quit_warning = Some(std::time::Instant::now() - std::time::Duration::from_secs(4));
    assert_eq!(press(&mut s, K::Char('d'), M::CONTROL), None);
    assert_eq!(
        press(&mut s, K::Char('d'), M::CONTROL).as_deref(),
        Some("/quit")
    );
    s.update(Update::Receipt("done".into()));
    assert!(!s.confirming_quit());
    // "Worked for" is visible before the main loop has finished saving.
    assert_eq!(
        press(&mut s, K::Char('d'), M::CONTROL).as_deref(),
        Some("/quit")
    );
}

#[test]
fn double_escape_recovers_a_draft_with_captured_images_without_rewinding() {
    let mut s = Screen::default();
    s.insert("unfinished @/tmp/captured.png");
    s.drops
        .images
        .insert("/tmp/captured.png".into(), vec![4, 2]);
    assert!(press(&mut s, K::Esc, M::NONE).is_none());
    assert!(s.input.starts_with("unfinished"));
    assert!(press(&mut s, K::Esc, M::NONE).is_none());
    assert!(s.input.is_empty() && s.drops.is_empty());
    press(&mut s, K::Up, M::NONE);
    assert_eq!(s.input, "unfinished @/tmp/captured.png");
    assert_eq!(s.drops.images["/tmp/captured.png"], [4, 2]);
    press(&mut s, K::Char('c'), M::CONTROL);
    press(&mut s, K::Esc, M::NONE);
    assert_eq!(press(&mut s, K::Esc, M::NONE).as_deref(), Some("/rewind"));
}

#[test]
fn retries_show_the_remaining_wait_and_expanded_commands_keep_heredocs() {
    use std::time::{Duration, Instant};
    let mut s = Screen::default();
    s.update(Update::Active(true));
    s.update(Update::RetryWait(Some((
        Instant::now(),
        Duration::from_secs(8),
        "HTTP 429".into(),
    ))));
    assert!(
        lines(&draw(&mut s, 100, 24))
            .iter()
            .any(|row| row.contains("Retrying in 8s · HTTP 429"))
    );
    s.update(Update::RetryWait(Some((
        Instant::now(),
        Duration::ZERO,
        "HTTP 429".into(),
    ))));
    assert!(
        lines(&draw(&mut s, 100, 24))
            .iter()
            .any(|row| row.contains("Retrying now"))
    );
    s.update(Update::RetryWait(None));
    s.update(Update::Tool(super::Step::new(
        "cat <<EOF\nexpanded here\nEOF".into(),
        String::new(),
        false,
    )));
    press(&mut s, K::Char('o'), M::CONTROL);
    assert!(
        lines(&draw(&mut s, 100, 24))
            .iter()
            .any(|row| row.contains("expanded here"))
    );
}

#[test]
fn copy_rejoins_soft_wraps_skips_decorations_and_selects_a_word() {
    let mut s = Screen::default();
    let question =
        "first line of a question long enough to wrap twice on a narrow screen\nsecond line";
    let reply = "A reply paragraph that goes on long enough to wrap, ending in averyveryverylongwordthatisfoldedheretoo.";
    s.log.push(super::Entry::User(question.into()));
    s.log.push(super::Entry::Reply(reply.into()));
    let rows = lines(&draw(&mut s, 40, 30));
    let pos = |needle: &str| rows.iter().position(|row| row.contains(needle)).unwrap() as u16;
    s.drag = Some(((pos("first line"), 0), (pos("second line"), 39)));
    draw(&mut s, 40, 30);
    assert_eq!(s.selection, question);
    s.drag = Some(((pos("heretoo."), 39), (pos("A reply"), 0)));
    let buf = draw(&mut s, 40, 30);
    assert_eq!(s.selection, reply);
    assert!(
        !buf[(1, pos("A reply"))]
            .modifier
            .contains(Modifier::REVERSED)
    );
    let point = (pos("A reply"), 7);
    s.drag = Some((point, point));
    s.select_word = true;
    draw(&mut s, 40, 30);
    assert_eq!(s.selection, "reply");
}

#[test]
fn streamed_lines_keep_the_scrolled_view_until_returning_to_the_bottom() {
    let mut s = Screen::default();
    s.update(Update::Active(true));
    let mut observations = Vec::new();
    let mut sent = 0;
    for (key, count, first) in [
        (None, 40, 31),
        (Some(K::PageUp), 42, 21),
        (None, 45, 21),
        (Some(K::PageUp), 47, 11),
        (Some(K::PageDown), 47, 21),
        (None, 60, 21),
        (Some(K::End), 60, 51),
        (None, 63, 54),
        (Some(K::PageUp), 63, 44),
        (Some(K::PageDown), 63, 54),
        (None, 65, 56),
    ] {
        if let Some(key) = key {
            press(&mut s, key, M::NONE);
        }
        for number in sent + 1..=count {
            let separator = if number == 1 { "" } else { "  \n" };
            s.update(Update::Delta(format!("{separator}line {number}")));
        }
        sent = count;
        let frame = lines(&draw(&mut s, 80, 16));
        let visible: Vec<usize> = frame
            .iter()
            .filter_map(|row| row.split_once("line ")?.1.parse().ok())
            .collect();
        assert_eq!(
            visible,
            (first..first + 10).collect::<Vec<_>>(),
            "{key:?} at {count}"
        );
        observations.push([count, visible[0], visible[9]]);
    }
    crate::receipts::observe("scrollAnchor.json", &observations);
}

#[test]
fn scroll_keeps_the_live_reply_across_notices_and_completion() {
    let mut rows = Vec::new();
    for redraw in [false, true] {
        let mut s = Screen::default();
        s.log.push(super::Entry::User("question".into()));
        s.update(Update::Active(true));
        let reply = (1..=40)
            .map(|i| format!("line {i}"))
            .collect::<Vec<_>>()
            .join("  \n");
        s.update(Update::Delta(reply));
        draw(&mut s, 80, 16);
        press(&mut s, K::PageUp, M::NONE);
        let before = lines(&draw(&mut s, 80, 16));
        assert!(before[0].ends_with("line 21"));
        let mut observe = |s: &mut Screen| {
            let frame = lines(&draw(s, 80, 16));
            assert_eq!(frame[..10], before[..10]);
            let number = |i: usize| {
                frame[i]
                    .split_once("line ")
                    .unwrap()
                    .1
                    .parse::<usize>()
                    .unwrap()
            };
            rows.push([usize::from(redraw), number(0), number(9)]);
        };
        s.update(Update::Output("background notice".into(), true));
        s.update(Update::Delta("  \nline 41".into()));
        if redraw {
            observe(&mut s);
        }
        s.update(Update::Output("second notice".into(), false));
        s.update(Update::End);
        s.update(Update::Receipt("done".into()));
        observe(&mut s);
        press(&mut s, K::End, M::NONE);
        assert!(
            lines(&draw(&mut s, 80, 16))
                .iter()
                .any(|row| row.ends_with("line 41"))
        );
    }
    crate::receipts::observe("scrollNotices.json", &rows);
}

#[test]
fn scroll_preserves_retained_lines_when_history_rolls_over() {
    let mut s = Screen::default();
    for i in 0..10000 {
        s.log.push(super::Entry::Note(format!("note {i}"), false));
    }
    draw(&mut s, 80, 16);
    press(&mut s, K::PageUp, M::NONE);
    let before = lines(&draw(&mut s, 80, 16));
    assert_eq!(before[0], "note 9978");
    let mut rows = Vec::new();
    let mut count = 10000;
    for added in [1, 4, 20] {
        for i in count..count + added {
            s.update(Update::Output(format!("note {i}"), false));
        }
        count += added;
        let after = lines(&draw(&mut s, 80, 16));
        assert_eq!(after[..11], before[..11]);
        let number = |i: usize| {
            after[i]
                .strip_prefix("note ")
                .unwrap()
                .parse::<usize>()
                .unwrap()
        };
        rows.push([count, number(0), number(10)]);
    }
    press(&mut s, K::End, M::NONE);
    assert_eq!(lines(&draw(&mut s, 80, 16))[10], "note 10024");
    crate::receipts::observe("scrollRetention.json", &rows);
}

#[test]
fn scroll_survives_reply_completion_search_and_growth_below_the_banner() {
    let mut s = Screen::default();
    s.log.push(super::Entry::User("first question".into()));
    s.update(Update::Active(true));
    s.update(Update::Delta(
        (1..=40)
            .map(|i| format!("line {i}"))
            .collect::<Vec<_>>()
            .join("  \n"),
    ));
    draw(&mut s, 80, 16);
    press(&mut s, K::PageUp, M::NONE);
    let before = lines(&draw(&mut s, 80, 16));
    assert!(before[0].contains("line 21"));
    press(&mut s, K::Char('f'), M::CONTROL);
    type_keys(&mut s, "line 7");
    draw(&mut s, 80, 16);
    s.update(Update::Delta("  \nline 41".into()));
    s.update(Update::End);
    draw(&mut s, 80, 16);
    press(&mut s, K::Esc, M::NONE);
    assert_eq!(lines(&draw(&mut s, 80, 16))[..10], before[..10]);
    s.update(Update::Receipt("done".into()));
    assert_eq!(lines(&draw(&mut s, 80, 16))[..10], before[..10]);
    for _ in 0..5 {
        press(&mut s, K::PageUp, M::NONE);
    }
    let top = lines(&draw(&mut s, 80, 16));
    assert!(top[0].contains("Coder"));
    s.update(Update::Output("new notice".into(), false));
    assert_eq!(lines(&draw(&mut s, 80, 16))[..10], top[..10]);
}

#[test]
fn scroll_between_user_messages_resize_and_return_to_the_latest_answer() {
    let mut s = Screen::default();
    for i in 0..4 {
        s.log.push(super::Entry::User(format!("question {i}")));
        s.log.push(super::Entry::Reply(format!(
            "answer {i} {}",
            "example ".repeat(130)
        )));
    }
    draw(&mut s, 80, 16);
    for (key, n) in [(K::Up, 3), (K::Up, 2), (K::Down, 3)] {
        press(&mut s, key, M::ALT);
        assert!(lines(&draw(&mut s, 80, 16))[0].contains(&format!("question {n}")));
    }
    assert!(lines(&draw(&mut s, 45, 18))[0].contains("question 3"));
    press(&mut s, K::End, M::NONE);
    draw(&mut s, 45, 18);
    assert_eq!(s.scroll, 0);
}

fn type_keys(s: &mut Screen, keys: &str) {
    for key in keys.chars() {
        assert!(press(s, K::Char(key), M::NONE).is_none());
    }
}

#[test]
fn word_shortcuts_respect_graphemes_folded_pastes_and_undo() {
    let mut s = Screen::default();
    s.insert("cafe\u{301}.txt");
    press(&mut s, K::Left, M::CONTROL);
    assert_eq!(&s.input[s.cursor..], "txt");
    press(&mut s, K::Char('b'), M::ALT);
    assert_eq!(&s.input[s.cursor..], ".txt");
    press(&mut s, K::Backspace, M::ALT);
    assert_eq!(s.input, ".txt");
    press(&mut s, K::Char('y'), M::CONTROL);
    assert_eq!(s.input, "cafe\u{301}.txt");
    press(&mut s, K::Char('f'), M::ALT);
    assert_eq!(&s.input[s.cursor..], "txt");
    press(&mut s, K::Right, M::CONTROL);
    assert_eq!(s.cursor, s.input.len());
    press(&mut s, K::Char('w'), M::CONTROL);
    assert!(s.input.is_empty());

    let body = "line\n".repeat(24);
    s.paste(&body);
    s.paste(&body);
    let labels = "[Pasted text #1 +24 lines][Pasted text #2 +24 lines]";
    for (code, mods) in [(K::Char('w'), M::CONTROL), (K::Delete, M::CONTROL)] {
        if code == K::Delete {
            press(&mut s, K::Home, M::CONTROL);
        }
        press(&mut s, code, mods);
        assert_eq!(s.input, body);
        press(&mut s, code, mods);
        assert!(s.input.is_empty());
        press(&mut s, K::Char('y'), M::CONTROL);
        assert_eq!(s.display_draft().0, labels);
        press(&mut s, K::Char('_'), M::CONTROL);
        assert!(s.input.is_empty());
        press(&mut s, K::Char('_'), M::ALT);
        assert_eq!(s.display_draft().0, labels);
    }
}

#[test]
fn transpose_moves_whole_graphemes_and_folded_pastes() {
    let mut s = Screen::default();
    for glyph in ["👩‍💻", "e\u{301}", "🇨🇦"] {
        s.set_input(format!("A{glyph}"));
        press(&mut s, K::Char('t'), M::CONTROL);
        assert_eq!(s.input, format!("{glyph}A"));
        press(&mut s, K::Char('_'), M::CONTROL);
        assert_eq!(s.input, format!("A{glyph}"));
    }
    s.set_input("first\n".into());
    press(&mut s, K::Char('t'), M::CONTROL);
    assert_eq!(s.input, "first\n");
    let a = "a".repeat(1501);
    let b = "b".repeat(1501);
    s.paste(&a);
    s.paste(&b);
    press(&mut s, K::Left, M::NONE);
    press(&mut s, K::Char('t'), M::CONTROL);
    assert_eq!(s.input, format!("first\n{b}{a}"));
    assert_eq!(s.cursor, s.input.len());
    assert_eq!(
        s.display_draft().0,
        "first\n[Pasted text #2 +1 lines][Pasted text #1 +1 lines]"
    );
    press(&mut s, K::Char('_'), M::CONTROL);
    assert_eq!(s.input, format!("first\n{a}{b}"));
}

#[test]
fn vertical_motion_remembers_a_grapheme_column_across_shorter_lines() {
    let mut s = Screen::default();
    s.history.push("earlier".into());
    s.insert("👩‍💻béfg\nx\ncafe\u{301}");
    press(&mut s, K::Up, M::NONE);
    assert_eq!(&s.input[s.cursor..], "\ncafe\u{301}");
    press(&mut s, K::Up, M::NONE);
    assert_eq!(&s.input[..s.cursor], "👩‍💻béf");
    press(&mut s, K::Char('k'), M::CONTROL);
    assert_eq!(s.input, "👩‍💻béf\nx\ncafe\u{301}");
    press(&mut s, K::Down, M::NONE);
    press(&mut s, K::Char('u'), M::CONTROL);
    assert_eq!(s.input, "👩‍💻béf\n\ncafe\u{301}");
    press(&mut s, K::Char('y'), M::CONTROL);
    press(&mut s, K::Home, M::NONE);
    assert!(s.input[s.cursor..].starts_with('x'));
    press(&mut s, K::Up, M::NONE);
    press(&mut s, K::Up, M::NONE);
    assert_eq!(s.input, "earlier");
}

#[test]
fn undo_groups_typing_and_does_not_recover_sent_or_cleared_drafts() {
    let mut s = Screen::default();
    type_keys(&mut s, "one");
    s.paste(" two");
    type_keys(&mut s, " three");
    press(&mut s, K::Char('_'), M::CONTROL);
    assert_eq!(s.input, "one two");
    press(&mut s, K::Char('x'), M::CONTROL);
    press(&mut s, K::Char('u'), M::CONTROL);
    assert_eq!(s.input, "one");
    press(&mut s, K::Char('_'), M::ALT);
    assert_eq!(s.input, "one two");
    assert_eq!(press(&mut s, K::Enter, M::NONE).unwrap(), "one two");
    press(&mut s, K::Char('_'), M::CONTROL);
    assert_eq!(s.input, "");
    type_keys(&mut s, "draft");
    press(&mut s, K::Char('c'), M::CONTROL);
    press(&mut s, K::Char('_'), M::CONTROL);
    assert_eq!(s.input, "");
    press(&mut s, K::Up, M::NONE);
    assert_eq!(s.input, "draft");
}

#[test]
fn vim_operators_do_not_split_adjacent_pastes_and_named_registers_survive_other_edits() {
    for register in ["", "\"a"] {
        let mut s = Screen {
            vim: true,
            ..Default::default()
        };
        let first = "pasted line\n".repeat(30);
        let second = "other line\n".repeat(30);
        s.paste(&first);
        s.insert(" ");
        s.paste(&second);
        press(&mut s, K::Esc, M::NONE);
        type_keys(&mut s, &format!("0{register}dw"));
        assert_eq!(s.input, format!(" {second}"));
        if !register.is_empty() {
            type_keys(&mut s, "xu");
        }
        type_keys(&mut s, &format!("{register}p"));
        assert_eq!(s.input, format!(" {first}{second}"));
        assert_eq!(s.cursor, 1);
        type_keys(&mut s, "u");
        assert_eq!(s.input, format!(" {second}"));
    }
}

#[test]
fn vim_yank_delete_and_change_apply_to_logical_lines() {
    let mut s = Screen {
        vim: true,
        ..Default::default()
    };
    s.insert("α\nbeta\ngamma");
    press(&mut s, K::Esc, M::NONE);
    type_keys(&mut s, "kyyp");
    assert_eq!(s.input, "α\nbeta\nbeta\ngamma");
    type_keys(&mut s, "2dd");
    assert_eq!(s.input, "α\nbeta");
    type_keys(&mut s, "ccnew");
    assert_eq!(s.input, "α\nnew");
    press(&mut s, K::Esc, M::NONE);
    type_keys(&mut s, "u");
    assert_eq!(s.input, "α\nbeta");
}

#[test]
fn find_counts_individual_matches_and_marks_only_the_matching_glyphs() {
    let mut s = Screen::default();
    s.log
        .push(super::Entry::Reply("Wide 中文 and **中文**, 中文.".into()));
    press(&mut s, K::Char('f'), M::CONTROL);
    s.paste("中文");
    for (number, active) in [(3, 20), (2, 14), (1, 5), (3, 20)] {
        let frame = draw(&mut s, 84, 20);
        let rows = lines(&frame);
        assert!(rows[19].contains(&format!("{number} of 3")), "{}", rows[19]);
        let y = rows.iter().position(|line| line.contains("Wide")).unwrap() as u16;
        let x = rows[y as usize]
            .split_once("Wide")
            .unwrap()
            .0
            .chars()
            .count() as u16;
        for i in 0..25 {
            // The test backend skips continuation cells of wide characters.
            if matches!(i, 6 | 8 | 15 | 17 | 21 | 23) {
                continue;
            }
            let cell = &frame[(x + i, y)];
            let matched = (5..9).contains(&i) || (14..18).contains(&i) || (20..24).contains(&i);
            assert_eq!(cell.modifier.contains(Modifier::UNDERLINED), matched, "{i}");
        }
        assert_eq!(frame[(x + active, y)].bg, s.theme.accent);
        assert!(frame[(x + 14, y)].modifier.contains(Modifier::BOLD));
        press(&mut s, K::Enter, M::NONE);
    }
    s.log.push(super::Entry::Reply("İ 🍂 STRAW".into()));
    s.set_input("straw".into());
    let frame = draw(&mut s, 84, 20);
    let y = lines(&frame)
        .iter()
        .position(|line| line.contains("STRAW"))
        .unwrap() as u16;
    assert_eq!(frame[(9, y)].symbol(), "S");
    assert_eq!(frame[(9, y)].bg, s.theme.accent);
}

#[test]
fn thinking_repaints_only_when_the_visible_step_changes() {
    let (updates, rx) = mpsc::channel();
    let (input, _) = mpsc::channel();
    let mut rows = Vec::new();
    for mode in ["titles", "off", "full"] {
        let mut s = Screen {
            thinking: mode.into(),
            ..Default::default()
        };
        s.update(Update::Active(true));
        for update in [
            Update::Thought("**Read".into()),
            Update::Thought("ing files**".into()),
            Update::Thought("\n\nDetails".into()),
            Update::ThoughtReady,
            Update::ThoughtEnd(true),
            Update::Thought("**Check".into()),
            Update::Thought("ing tests**".into()),
            Update::ThoughtReady,
            Update::Thought("Plain title".into()),
            Update::ThoughtReady,
            Update::Retry,
        ] {
            updates.send(update).unwrap();
            let mut dirty = false;
            assert!(s.apply_updates(&rx, &input, &mut dirty));
            let frame = lines(&draw(&mut s, 100, 24));
            let activity = frame.iter().find(|line| line.starts_with(" ● ")).unwrap();
            let title = ["Thinking", "Reading files", "Checking tests", "Plain title"]
                .iter()
                .position(|label| activity.starts_with(&format!(" ● {label}…")))
                .unwrap();
            let notes = frame.iter().filter(|line| line.contains('◇')).count();
            rows.push([title, notes, usize::from(dirty)]);
        }
    }
    assert_eq!(
        rows[2],
        [1, 0, 0],
        "hidden text must not repaint the cursor"
    );
    assert_eq!(rows[5], [1, 0, 0], "no Thinking flash between headings");
    assert_eq!(rows[10], [0, 0, 1], "retry drops the provisional title");
    crate::receipts::observe("thinkingFrames.json", &rows);
}

#[test]
fn short_commands_do_not_bounce_the_transcript() {
    let mut rows = Vec::new();
    for height in [6, 8, 12, 24] {
        let mut s = Screen::default();
        s.log
            .push(super::Entry::Note("history\n".repeat(50), false));
        s.update(Update::Active(true));
        for update in [
            None,
            Some(Update::Tool(super::Step::new(
                "ls".into(),
                String::new(),
                false,
            ))),
            Some(Update::ToolProgress("a\nb\nc\nd\ne\n".into())),
            Some(Update::ToolEnd("[exit 0]".into())),
        ] {
            if let Some(update) = update {
                s.update(update);
            }
            let frame = lines(&draw(&mut s, 100, height));
            let y = frame
                .iter()
                .position(|line| line.starts_with(" ● "))
                .unwrap();
            assert!(frame[y + 1].starts_with('─'));
            assert_eq!(y, usize::from(height) - 5);
            if height == 24
                && let Some(step) = s.log.running()
            {
                if step.output.is_empty() {
                    assert!(frame[y - 1].contains("$ ls"));
                } else {
                    assert!(frame[y - 1].ends_with('e'));
                }
            }
            rows.push([usize::from(height), s.height, y]);
        }
    }
    crate::receipts::observe("activityRows.json", &rows);
}

#[test]
fn activity_stays_steady_between_clock_ticks() {
    use std::time::{Duration, Instant};

    let start = Instant::now();
    let mut s = Screen {
        busy: Some(start),
        ..Default::default()
    };
    assert!(!s.activity_tick(start, start + Duration::from_millis(999), 100));
    assert!(s.activity_tick(start, start + Duration::from_secs(1), 100));

    let frame = draw(&mut s, 100, 24);
    let y = lines(&frame)
        .iter()
        .position(|l| l.starts_with(" ● Thinking…"))
        .unwrap() as u16;
    assert_eq!(frame[(1, y)].fg, s.theme.accent);
    for x in 3..12 {
        assert_eq!(frame[(x, y)].fg, s.theme.text);
    }

    // A retry can reach zero between ticks of the overall timer.
    s.retry_wait = Some((start, Duration::from_millis(400), "HTTP 429".into()));
    assert!(s.activity_tick(start, start + Duration::from_millis(400), 100));
}

#[test]
fn activity_keeps_the_timer_and_streamed_count_on_narrow_screens() {
    use std::time::{Duration, Instant};

    let mut s = Screen {
        busy: Some(Instant::now() - Duration::from_secs(75)),
        thought: "**Clarifying the task**".into(),
        streamed: 4800,
        ..Default::default()
    };
    let activity = |s: &mut Screen, w| {
        lines(&draw(s, w, 24))
            .into_iter()
            .find(|row| row.starts_with(" ● "))
            .unwrap()
    };
    let medium = activity(&mut s, 60);
    assert!(
        medium.contains("Clarifying the task…  1m ") && medium.ends_with("↓ 1.2k tokens"),
        "{medium}"
    );
    s.thought = format!("**{}**", "Testing a very long heading ".repeat(5));
    for w in [24, 40, 60] {
        let narrow = activity(&mut s, w);
        assert!(
            narrow.contains("…  1m ") && narrow.ends_with('s') && !narrow.contains("……"),
            "{narrow}"
        );
    }
}

#[test]
fn search_and_history_leave_the_draft_cursor_and_scroll_intact() {
    let mut s = Screen {
        scroll: 4,
        history: vec!["prior".into(), "OTHER".into(), "prior".into()],
        ..Default::default()
    };
    s.insert("unfinished");
    press(&mut s, K::Left, M::NONE);
    press(&mut s, K::Char('f'), M::CONTROL);
    s.paste("n\nN");
    assert_eq!(s.input, "n N");
    s.matches = 3;
    press(&mut s, K::Char('f'), M::CONTROL);
    assert_eq!(s.match_at, 1);
    type_keys(&mut s, "n");
    assert_eq!(s.match_at, 2);
    type_keys(&mut s, "N");
    assert_eq!(s.match_at, 1);
    s.scroll = 60;
    press(&mut s, K::Esc, M::NONE);
    assert_eq!(s.scroll, 4);
    press(&mut s, K::Char('r'), M::CONTROL);
    assert_eq!(s.choices(), ["prior", "OTHER"]);
    type_keys(&mut s, "ot");
    assert_eq!(s.choices(), ["OTHER"]);
    press(&mut s, K::Esc, M::NONE);
    assert_eq!(s.input, "unfinished");
    assert_eq!(s.cursor, 9);
    press(&mut s, K::Char('r'), M::CONTROL);
    press(&mut s, K::Char('n'), M::CONTROL);
    press(&mut s, K::Enter, M::NONE);
    assert_eq!(s.input, "OTHER");
    press(&mut s, K::Up, M::NONE);
    assert_eq!(s.input, "unfinished");
}

#[test]
fn interrupted_queue_restores_pending_items_in_order_while_finding() {
    let mut s = Screen::default();
    s.update(Update::Active(true));
    for item in ["first", "again", "again"] {
        s.insert(item);
        press(&mut s, K::Enter, M::NONE);
    }
    s.insert("later");
    press(&mut s, K::Char('f'), M::CONTROL);
    s.insert("query");
    s.update(Update::Receipt("interrupted".into()));
    assert_eq!(s.input, "first\n\nagain\n\nagain\n\nlater");
    assert_eq!(&s.input[s.cursor..], "\n\nlater");
    assert!(s.prompt().is_none());
}

#[test]
fn model_shortcut_and_quit_confirmation_protect_drafts() {
    let mut s = Screen::default();
    s.insert("draft");
    s.update(Update::Active(true));
    press(&mut s, K::Char('p'), M::ALT);
    assert_eq!(s.input, "draft");
    s.update(Update::Active(false));
    press(&mut s, K::Char('P'), M::ALT);
    assert_eq!(s.input, "/model ");
    press(&mut s, K::Esc, M::NONE);
    assert_eq!(s.input, "draft");
    press(&mut s, K::Char('p'), M::ALT);
    s.insert("custom-model");
    assert_eq!(
        press(&mut s, K::Enter, M::NONE).as_deref(),
        Some("/model custom-model")
    );
    assert_eq!(s.input, "draft");
    assert!(press(&mut s, K::Char('c'), M::CONTROL).is_none());
    assert!(press(&mut s, K::Char('c'), M::CONTROL).is_none());
    assert_eq!(
        press(&mut s, K::Char('c'), M::CONTROL).as_deref(),
        Some("/quit")
    );
}

#[test]
fn vim_word_motion_keeps_combining_marks_with_their_base_and_handles_fast_escape() {
    let mut s = Screen {
        vim: true,
        ..Default::default()
    };
    s.insert("e\u{301}clair next");
    press(&mut s, K::Char('0'), M::ALT);
    type_keys(&mut s, "cwnew");
    assert_eq!(s.input, "new next");
    press(&mut s, K::Esc, M::NONE);
    type_keys(&mut s, "u");
    assert_eq!(s.input, "e\u{301}clair next");
}

#[test]
fn undo_reinstates_folded_images_with_the_bytes_captured_before_file_removal() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("image with spaces.png");
    let bytes = b"\x89PNG\r\n\x1a\n";
    std::fs::write(&path, bytes).unwrap();
    let mut s = Screen::default();
    s.paste(path.to_str().unwrap());
    std::fs::remove_file(&path).unwrap();
    let before = s.input.clone();
    press(&mut s, K::Home, M::NONE);
    press(&mut s, K::Delete, M::NONE);
    assert_eq!(s.input, " ");
    press(&mut s, K::Char('_'), M::CONTROL);
    assert_eq!(s.input, before);
    assert_eq!(s.display_draft().0, "@[Image #1] ");
    let (tx, rx) = mpsc::channel();
    s.key(
        KeyEvent::new(K::Enter, M::NONE),
        &tx,
        &AtomicBool::new(false),
    );
    assert_eq!(
        rx.recv().unwrap().drops.images[path.to_str().unwrap()],
        bytes
    );
}

#[test]
fn consecutive_commands_have_one_summary_failure_tails_and_full_details() {
    let mut s = Screen::default();
    s.update(Update::Active(true));
    for cmd in [
        "export K=v; cd src && git grep struct",
        "head lib.rs",
        "cat file.rs",
        "ls",
        "cat > out <<EOF\none\ntwo\nEOF",
    ] {
        s.update(Update::Tool(super::Step::new(
            cmd.into(),
            String::new(),
            false,
        )));
        s.update(Update::ToolEnd("all good\n[exit 0, 1.2s]".into()));
        draw(&mut s, 110, 40);
    }
    for i in 1..=4 {
        s.update(Update::Tool(super::Step::new(
            format!("false {i}"),
            String::new(),
            false,
        )));
        s.update(Update::ToolEnd(format!(
            "discarded\n{}\nfailed {i}\n[exit 1, 1.0s]",
            "line\n".repeat(12)
        )));
    }
    let frame = lines(&draw(&mut s, 110, 60)).join("\n");
    assert_eq!(frame.matches("Searched for 1 pattern, read 2 files, listed 1 directory, ran 5 shell commands · 4 failed").count(),1);
    assert!(frame.contains("failed 3") && frame.contains("and 1 more failed"));
    assert!(
        !frame.contains("discarded") && !frame.contains("all good") && !frame.contains("failed 4")
    );
    press(&mut s, K::Char('o'), M::CONTROL);
    let full = lines(&draw(&mut s, 110, 110)).join("\n");
    for expected in [
        "cat > out <<EOF",
        "one",
        "two",
        "all good",
        "failed 4",
        "discarded",
        "exit 1 · 1.0s",
    ] {
        assert!(full.contains(expected), "{expected} missing from {full}");
    }
}

#[test]
fn stopped_command_finishes_in_place_while_another_notice_is_visible() {
    let mut s = Screen::default();
    s.update(Update::Active(true));
    s.update(Update::Tool(super::Step::new(
        "sleep 30".into(),
        String::new(),
        false,
    )));
    s.update(Update::ToolProgress("progress\n".into()));
    s.update(Update::Output("side note".into(), false));
    let frame = lines(&draw(&mut s, 90, 22)).join("\n");
    assert!(frame.contains("Running 1 shell command…") && frame.contains("side note"));
    s.update(Update::ToolEnd("[stopped]".into()));
    s.update(Update::Receipt("interrupted".into()));
    let frame = lines(&draw(&mut s, 90, 22)).join("\n");
    assert!(frame.contains("Ran 1 shell command · stopped") && frame.contains("Interrupted"));
    assert!(!frame.contains("Running") && frame.contains("side note"));
    press(&mut s, K::Char('o'), M::CONTROL);
    let full = lines(&draw(&mut s, 90, 22)).join("\n");
    assert!(full.contains("progress") && full.matches("sleep 30").count() == 1);
}

#[test]
fn manual_shell_output_is_visible_without_expanding_the_model_commands() {
    let mut s = Screen::default();
    s.update(Update::Tool(super::Step::new(
        "seq 1 500".into(),
        String::new(),
        true,
    )));
    let text = (1..=500).map(|n| format!("file {n}\n")).collect::<String>();
    s.update(Update::ToolEnd(format!("{text}[exit 0, 0.1s]")));
    let frame = lines(&draw(&mut s, 90, 40)).join("\n");
    assert!(frame.contains("file 8") && frame.contains("… +473 lines"));
    press(&mut s, K::Char('o'), M::CONTROL);
    assert!(lines(&draw(&mut s, 90, 40)).join("\n").contains("file 500"));
}

#[test]
fn reasoning_picker_shows_on_only_for_a_toggle() {
    let mut screen = Screen::default();
    screen.status.efforts.levels = vec!["none".into(), "high".into()];
    screen.insert("/effort o");
    assert_eq!(screen.choices(), ["/effort off", "/effort on"]);
    screen.status.efforts.levels = vec!["none".into(), "low".into(), "high".into()];
    assert_eq!(screen.choices(), ["/effort off"]);
    screen.status.efforts.levels.clear();
    assert!(screen.choices().is_empty());
}

mod attachments;
mod context;
mod goal;
mod guides;
mod wrapping;

#[test]
fn vim_counts_compose_and_edits_undo_as_one_action() {
    let sample = "one two three four five six seven eight nine";
    let mut rows = Vec::new();
    for (keys, deleted) in [
        ("dw", 1),
        ("2dw", 2),
        ("d3w", 3),
        ("2d3w", 6),
        ("3d2w", 6),
        ("99d999w", 9),
        ("d0", 0),
        ("2d0", 0),
    ] {
        let mut s = Screen {
            vim: true,
            normal: true,
            ..Default::default()
        };
        s.input = sample.to_owned();
        type_keys(&mut s, keys);
        let left = s.input.split_whitespace().count();
        assert_eq!(
            s.input,
            sample
                .split_whitespace()
                .skip(deleted)
                .collect::<Vec<_>>()
                .join(" "),
            "{keys}"
        );
        type_keys(&mut s, "u");
        assert_eq!(s.input, sample);
        rows.push([left, s.input.split_whitespace().count()]);
    }
    crate::receipts::observe("vimCounts.json", &rows);
}

#[test]
fn vim_text_objects_and_character_search_keep_whole_units() {
    for (source, keys, expected) in [
        ("one two three", "wdiw", "one  three"),
        ("one two three", "wdaw", "one three"),
        ("one-二 three", "diW", " three"),
        ("one-two three", "dW", "three"),
        ("one two three", "2de", " three"),
        ("one two three", "d2f ", "three"),
        ("one two three", "dt ", " two three"),
        ("one two", "df!", "one two"),
        ("one two", "$dF ", "oneo"),
        ("one two", "wciwnew", "one new"),
        ("  one two", "^rX", "  Xne two"),
        ("  one two", "I+", "  +one two"),
        ("a👩‍💻bé", "lr界", "a界bé"),
        ("a👩‍💻bé", "2snew", "newbé"),
        ("abc", "$2X", "c"),
        ("abc", "yl3p", "aaaabc"),
        ("abc", "2~", "ABc"),
        ("first\nsecond\nthird", "dj", "third"),
        ("first\nsecond\nthird", "Gdd", "first\nsecond"),
        ("first\nsecond\nthird", "2Gdgg", "third"),
        ("first\nsecond\nthird", "J", "first second\nthird"),
    ] {
        let mut s = Screen {
            vim: true,
            normal: true,
            ..Default::default()
        };
        s.input = source.into();
        type_keys(&mut s, keys);
        assert_eq!(s.input, expected, "{keys}");
        assert!(s.input.is_char_boundary(s.cursor));
    }
}

#[test]
fn vim_objects_respect_folded_boundaries_and_leave_absent_targets_alone() {
    let mut s = Screen {
        vim: true,
        ..Default::default()
    };
    let folded = " inside !\n".repeat(28);
    s.paste(&folded);
    s.insert(" word");
    press(&mut s, K::Esc, M::NONE);
    type_keys(&mut s, "0df!");
    assert_eq!(s.input, format!("{folded} word"));
    type_keys(&mut s, "diw");
    assert_eq!(s.input, " word");
    type_keys(&mut s, "u");
    assert_eq!(s.input, format!("{folded} word"));
    type_keys(&mut s, "d$");
    assert_eq!(s.input, "");
}

#[test]
fn transient_activity_waits_but_results_and_input_do_not() {
    use std::time::{Duration, Instant};
    let mut rows = Vec::new();
    for expanded in [false, true] {
        let mut s = Screen {
            expanded,
            ..Default::default()
        };
        s.update(Update::Active(true));
        let start = Instant::now();
        let at = |ms| start + Duration::from_millis(ms);
        let frame = |s: &mut Screen, ms| lines(&draw_at(s, 100, 24, at(ms))).join("\n");
        s.refresh_activity(start, true);
        s.insert("editable");
        for ms in [0, 199, 200] {
            let changed = s.refresh_activity(at(ms), ms == 199);
            let shown = frame(&mut s, ms);
            assert!(shown.contains("editable") && shown.contains("enter queues a message"));
            rows.push([ms, shown.contains("Thinking…").into(), changed.into()]);
        }
        // A later phase must earn its own delay, even in a long-running turn.
        s.update(Update::Thought("**Brief**".into()));
        s.refresh_activity(at(300), true);
        s.update(Update::Delta("real answer".into()));
        s.refresh_activity(at(499), true);
        let shown = frame(&mut s, 500);
        assert!(
            shown.contains("real answer")
                && shown.contains("Thinking…")
                && !shown.contains("Brief")
        );
        assert!(s.refresh_activity(at(699), false));
        assert!(frame(&mut s, 699).contains("Writing…"));
        s.update(Update::End);
        s.refresh_activity(at(700), true);
        s.refresh_activity(at(900), false);
        for (offset, duration) in [(1000, 199), (2000, 201)] {
            let mut step = super::Step::new("echo sample".into(), "Working now".into(), false);
            step.started = Some(at(offset));
            s.update(Update::Tool(step));
            for ms in [0, 199, 200, 201] {
                if ms == duration {
                    s.update(Update::ToolEnd(format!("failure-{duration}\n[exit 1]")));
                } else if ms < duration {
                    s.update(Update::ToolProgress("preview".into()));
                }
                let changed = s.refresh_activity(at(offset + ms), ms != 200);
                let shown = frame(&mut s, offset + ms);
                let running = shown.contains("Running…");
                assert_eq!(shown.contains("preview"), running);
                assert_eq!(
                    shown.contains(&format!("failure-{duration}")),
                    ms >= duration
                );
                assert_eq!(running, (200..duration).contains(&ms));
                rows.push([ms, running.into(), changed.into()]);
            }
        }
        s.update(Update::Receipt("done".into()));
        s.refresh_activity(at(2500), true);
        let done = frame(&mut s, 2500);
        assert!(!done.contains(" ● ") && done.contains("Worked for"));
        assert!(done.contains("failure-199") && done.contains("failure-201"));
    }
    crate::receipts::observe("activityDelay.json", &rows);
}

#[test]
fn preview_space_survives_bursts_but_never_keeps_previous_output() {
    use std::time::{Duration, Instant};
    let mut rows = Vec::new();
    for height in [6, 8, 12, 24] {
        let mut s = Screen::default();
        s.log
            .push(super::Entry::Note("history\n".repeat(50), false));
        s.update(Update::Active(true));
        let start = Instant::now();
        s.refresh_activity(start, true);
        for ms in [
            200, 300, 500, 510, 520, 530, 729, 730, 929, 930, 940, 1139, 1140,
        ] {
            let now = start + Duration::from_millis(ms);
            let update = match ms {
                300 | 730 => {
                    let mut step = super::Step::new("show".into(), String::new(), false);
                    step.started = Some(now);
                    Some(Update::Tool(step))
                }
                500 => Some(Update::ToolProgress("old-1".into())),
                510 => Some(Update::ToolProgress("old-1\nold-2\nold-3\nold-4".into())),
                520 => Some(Update::ToolProgress("old-5".into())),
                530 | 940 => Some(Update::ToolEnd("[exit 0]".into())),
                930 => Some(Update::ToolProgress("new-1".into())),
                _ => None,
            };
            let dirty = update.is_some();
            if let Some(update) = update {
                s.update(update);
            }
            let changed = s.refresh_activity(now, dirty);
            let screen = lines(&draw_at(&mut s, 100, height, now));
            let y = screen
                .iter()
                .position(|row| row.starts_with(" ● "))
                .unwrap();
            if ms >= 530 {
                assert!(!screen.iter().any(|line| line.contains("old-")));
            }
            if ms >= 940 {
                assert!(!screen.iter().any(|line| line.contains("new-")));
            }
            let preview = screen
                .iter()
                .filter(|line| line.contains("old-") || line.contains("new-"))
                .count();
            rows.push([ms as usize, s.height, y, preview]);
            if ms == 1140 {
                assert!(changed, "the timer must repaint after the quiet interval");
            }
        }
    }
    crate::receipts::observe("previewHold.json", &rows);
}

#[test]
fn notices_keep_their_turn_and_copy_boundaries_across_reflow() {
    let mut s = Screen {
        thinking: "full".into(),
        ..Default::default()
    };
    s.update(Update::Output("Before".into(), true));
    s.update(Update::Active(true));
    s.update(Update::Thought(
        "**Reading files**\n\nFirst line and some more text.\nSecond line.".into(),
    ));
    s.update(Update::ThoughtEnd(true));
    s.update(Update::Output(
        "Context warning: retry shortly.\nNext step".into(),
        true,
    ));
    s.update(Update::Output("-failure detail".into(), false));
    s.update(Update::Receipt("interrupted".into()));
    s.update(Update::Output("After".into(), true));
    let mut trace = Vec::new();
    for width in [64, 22, 16, 64] {
        s.drag = None;
        let screen = lines(&draw(&mut s, width, 40));
        let first = screen.iter().position(|r| r == "Before").unwrap();
        let last = screen.iter().position(|r| r == "After").unwrap();
        let rows = &screen[first..=last];
        assert!(rows[1].starts_with(" ├─ ◇ Read"), "{rows:?}");
        for (i, row) in rows.iter().enumerate() {
            let (kind, prefix) = [" ├─ ◇ ", " ├─ ", " │  ", " ╰─ × ", "      ", " │", ""]
                .into_iter()
                .enumerate()
                .find(|(_, p)| row.starts_with(p))
                .unwrap();
            let offset = usize::from(s.copy_rows[first + i].prefix);
            assert_eq!(prefix.chars().count(), offset, "{row:?}");
            trace.push([
                usize::from(width),
                kind,
                offset,
                row.chars().count() - offset,
            ]);
        }
        s.drag = Some(((first as u16, 0), (last as u16, width - 1)));
        draw(&mut s, width, 40);
        assert_eq!(
            s.selection,
            "Before\nRead files\nFirst line and some more text.\nSecond line.\nContext warning: retry shortly.\nNext step\n-failure detail\n\nInterrupted\nAfter"
        );
    }
    crate::receipts::observe("noticeRows.json", &trace);
}

#[test]
fn voice_status_precedes_bash_and_tracks_the_session() {
    use super::voice::Phase;
    let mut rows = Vec::new();
    for theme in ["dark", "light"] {
        let mut s = Screen {
            theme: super::Theme::new(theme),
            ..Screen::default()
        };
        s.status.model = "model · high".into();
        s.status.shell_dir = Some("/tmp".into());
        s.status.cost = Some("$0.95".into());
        for (phase, label, color) in [
            (Phase::Off, "voice off", s.theme.dim),
            (Phase::Ready, "voice on", s.theme.ok),
            (Phase::Muted, "voice muted", s.theme.warning),
            (Phase::Ready, "voice on", s.theme.ok),
        ] {
            match (s.voice.phase, phase) {
                (Phase::Ready, Phase::Muted) => s.voice_command("mute"),
                (Phase::Muted, Phase::Ready) => s.voice_command("unmute"),
                _ => s.voice.phase = phase,
            }
            // Too narrow for the shortcut hint, but the state still fits.
            let buf = draw(&mut s, 60, 24);
            let line = &lines(&buf)[23];
            let (before, status) = line.split_once("voice ").unwrap();
            let (word, _) = status.split_once("   bash on   $0.95").unwrap();
            let start = before.chars().count();
            let cells = &buf.content[23 * 60 + start..][..label.len()];
            assert!(line.starts_with("  model · high"));
            assert!(line.ends_with(&format!("{label}   bash on   $0.95")));
            // An active permission has the same color as active voice.
            let at = line.chars().count() - "bash on   $0.95".len();
            let bash = &buf.content[23 * 60 + at..][.."bash on".len()];
            assert!(bash.iter().all(|cell| cell.fg == s.theme.ok));
            let mut row = vec![u32::from(cells.iter().all(|cell| cell.fg == color))];
            row.extend(word.chars().map(u32::from));
            rows.push(row);
            s.status.shell_dir = None;
            let buf = draw(&mut s, 100, 24);
            let line = &lines(&buf)[23];
            assert!(line.ends_with(&format!("{label}   bash off   $0.95")));
            let at = line.chars().count() - "bash off   $0.95".len();
            let bash = &buf.content[23 * 100 + at..][.."bash off".len()];
            assert!(bash.iter().all(|cell| cell.fg == s.theme.dim));
            // Another agent's permission is not ours to report.
            s.status.antigravity = Some("model".into());
            assert!(!lines(&draw(&mut s, 100, 24))[23].contains("bash"));
            s.status.antigravity = None;
            s.status.shell_dir = Some("/tmp".into());
        }
    }
    crate::receipts::observe("voiceStatus.json", &rows);
}

#[test]
fn session_economics_show_cache_and_recorded_costs() {
    use crate::{auth::Store, usage::Meter};
    use serde_json::json;
    use unicode_width::UnicodeWidthStr;

    let home = tempfile::tempdir().unwrap();
    let settings = json!({"context_window":250000,"pricing_per_token":{
        "per_million":[10,2,12,30],"long_above":100000,"long":[20,4,24,40]}});
    let new = || Meter::new(&Store(home.path().to_owned()), "fixture", &settings);
    let usage = |input: u64, reads: u64, output: u64| {
        json!({"input_tokens":input,
        "input_tokens_details":{"cached_tokens":reads},"output_tokens":output})
    };
    let mut rows = Vec::new();
    let mut snapshot = |m: &Meter| {
        let meta = m.meta();
        let ledger = &meta["economics"];
        let mut row = vec![
            meta["input_tokens"].as_u64().unwrap(),
            meta["cached_tokens"].as_u64().unwrap(),
            ledger["removed"].as_u64().unwrap(),
            (m.known_cost().unwrap() * 1_000_000.).round() as u64,
            ledger["summaries"].as_u64().unwrap(),
        ];
        row.extend(m.cache_ratio().unwrap().chars().map(u64::from));
        rows.push(row);
    };
    let mut m = new();
    m.record(&usage(100000, 80000, 1000), false);
    snapshot(&m);
    m.begin_compaction();
    m.record(&usage(10000, 0, 1000), true);
    snapshot(&m);
    let notice = |note: &str| note.chars().map(u64::from).collect::<Vec<_>>();
    let note = m.compacted(120000, 30000);
    let mut notices = vec![notice(&note)];
    assert_eq!(note, "Compaction cost $0.130");
    snapshot(&m);
    let mut resumed = new();
    resumed.resume(&m.meta(), &[]);
    assert_eq!(resumed.economics_report(), m.economics_report());
    let mut m = resumed;
    m.record(&usage(40000, 0, 1000), false);
    snapshot(&m);
    assert!(m.economics_report().ends_with("Summary cost $0.130"));
    let mut screen = Screen::default();
    screen.status.model = "fixture".into();
    screen.status.ratio = m.cache_ratio();
    screen.status.cost = m.known_cost().map(|cost| format!("${cost:.2}"));
    for width in 12..=128 {
        let line = &lines(&draw(&mut screen, width, 24))[23];
        assert!(line.ends_with("$0.95"), "{width} {line}");
        assert_eq!(line.width(), usize::from(width) - 2);
        if width >= 90 {
            assert!(line.starts_with("  fixture   ? for shortcuts"));
            assert!(line.ends_with("cache: 53.3% · $0.95"));
        }
    }
    // First attempt was billed but failed. Only the second installed a summary.
    m.begin_compaction();
    m.record(&usage(5000, 0, 0), true);
    snapshot(&m);
    m.begin_compaction();
    m.record(
        &json!({"input_tokens":1000,"cache_read_input_tokens":2000,
        "cache_creation_input_tokens":1000,"output_tokens":100}),
        true,
    );
    snapshot(&m);
    let note = m.compacted(60000, 20000);
    notices.push(notice(&note));
    assert_eq!(note, "Compaction cost $0.029");
    snapshot(&m);
    m.record(
        &json!({"prompt_tokens":30000,"prompt_cache_hit_tokens":20000,
        "prompt_tokens_details":{"cached_tokens":0},"completion_tokens":500}),
        false,
    );
    snapshot(&m);
    m.record(&usage(140000, 0, 1), false);
    snapshot(&m);
    m.record(&usage(10000, 10000, 0), false);
    snapshot(&m);

    for (total, read, missing) in [
        (0, 0, 0),
        (20, 0, 0),
        (20, 20, 0),
        (10000, 1, 0),
        (10000, 9999, 0),
        (2000, 1, 0),
        (3, 2, 1),
        (10, 0, 10),
        (10000, 1, 9999),
    ] {
        let mut m = new();
        m.record(&usage(total - missing, read, 0), false);
        if missing > 0 {
            m.record(&json!({"input_tokens":missing,"output_tokens":0}), false);
        }
        rows.push(
            m.cache_ratio()
                .unwrap_or_default()
                .chars()
                .map(u64::from)
                .collect(),
        );
    }

    let mut m = new();
    m.record(&usage(10000, 10000, 0), false);
    m.begin_compaction();
    m.record(&usage(10000, 0, 1), true);
    notices.push(notice(&m.compacted(10000, 9000)));
    rows.extend(notices);
    let frame = lines(&draw(&mut screen, 100, 24));
    rows.push(frame[23].chars().map(u64::from).collect());
    // Compare whole footers, including the space between fields, at widths
    // that force different tradeoffs between the hint, ratio and permission.
    screen.status.model = "model · high".into();
    for bash in [false, true] {
        screen.status.shell_dir = bash.then(|| home.path().into());
        for width in [12, 40, 60, 61, 100] {
            let footer = &lines(&draw(&mut screen, width, 24))[23];
            assert!(footer.ends_with("$0.95"));
            assert_eq!(
                footer.contains("bash on") || footer.starts_with("bash "),
                bash
            );
            assert_eq!(footer.contains("bash off"), !bash && width > 12);
            assert!(!footer.contains("Est. "));
            rows.push(notice(footer));
        }
    }
    screen.status.model = "a-very-long-モデル-name · high".into();
    screen.status.shell_dir = Some(home.path().into());
    screen.status.cost = Some("≈$0.95".into());
    screen.status.budget = Some(astra_budget(970_000));
    for width in [12, 16, 17, 19, 20, 21, 28, 31, 44, 92] {
        let buf = draw(&mut screen, width, 10);
        let frame = lines(&buf);
        let footer = &frame[9];
        let end = (0..width)
            .rev()
            .find(|&x| buf[(x, 9)].symbol() != " ")
            .unwrap()
            + 1;
        assert_eq!(end, (width - 2).max(11));
        assert!(footer.contains("bash"), "{width}: {footer}");
        assert!(footer.ends_with("≈$0.95"), "{width}: {footer}");
        let shell = screen.status.shell_dir.take();
        let off = lines(&draw(&mut screen, width, 10)).remove(9);
        assert!(off.ends_with("≈$0.95") && !off.contains("bash on"), "{off}");
        screen.status.shell_dir = shell;
        rows.push(vec![
            width.into(),
            end.into(),
            u64::from(footer.contains("bash")),
            u64::from(footer.contains("bash on")),
            u64::from(off.contains("bash off")),
        ]);
    }
    crate::receipts::observe("sessionEconomics.json", &rows);
    m.record(&usage(9000, 0, 0), false);
    assert_eq!(m.known_cost(), Some(0.21003));
    m.begin_compaction();
    m.record(&json!({}), true);
    assert!(m.cache_ratio().is_none() && m.known_cost().is_none());
    assert_eq!(m.compacted(9000, 1000), "Compaction cost unknown");

    let mut quoted = new();
    quoted.begin_compaction();
    quoted.record(&json!({"cost_usd":0.031}), true);
    let mut restored = new();
    restored.resume(&quoted.meta(), &[]);
    assert!(restored.cache_ratio().is_none());
    assert_eq!(restored.known_cost(), Some(0.031));
    assert_eq!(restored.economics_report(), quoted.economics_report());
}
