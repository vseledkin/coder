//! Exercise the full-screen UI without a host terminal, provider or reference checkout.

// Rust guideline compliant 2026-08-12

use super::{Screen, Status, Update, picker};
use crate::compaction::Budget;
use crossterm::event::{KeyCode as K, KeyEvent, KeyModifiers as M};
use ratatui::{Terminal, backend::TestBackend, buffer::Buffer, style::Modifier};
use std::sync::{atomic::AtomicBool, mpsc};

fn draw(screen: &mut Screen, w: u16, h: u16) -> Buffer {
    let mut terminal = Terminal::new(TestBackend::new(w, h)).unwrap();
    terminal.draw(|frame| screen.render(frame)).unwrap();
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
            assert_eq!(start[23], "  gpt-6.3-astra · high");
        } else {
            assert!(start[0].starts_with("   ▄███▄"));
            assert!(start[0].contains("Coder  v"));
            assert_eq!(start[21], "› Ask anything · / commands · @ files");
            assert_eq!(start[23], "  gpt-6.3-astra · high   ? for shortcuts");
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
    for (key, want) in [
        (K::Enter, 'n'),
        (K::Esc, 'n'),
        (K::Char('y'), 'y'),
        (K::Char('c'), 'c'),
    ] {
        let mut s = Screen::default();
        let (tx, rx) = mpsc::channel();
        s.update(Update::Question("Confirm?".into(), tx));
        press(&mut s, key, M::NONE);
        assert_eq!(rx.recv().unwrap(), want);
    }
}
#[test]
fn queue_withdrawal_preserves_duplicates_and_restores_draft() {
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
    assert_eq!(s.input, "same\nsame draft");
    assert!(s.queued.lines().is_empty());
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
    s.update(Update::Tool("example".into()));
    s.update(Update::Output("live\x1b[2J\n".into(), false));
    let frame = lines(&draw(&mut s, 100, 24)).join("\n");
    assert!(frame.contains("Running…") && frame.contains("live") && !frame.contains('\x1b'));
    s.update(Update::ToolEnd(
        "one\ntwo\nthree\nhidden\nfive\nsix\nseven\n[exit 0, 1.2s]".into(),
    ));
    s.update(Update::Active(false));
    let frame = lines(&draw(&mut s, 100, 24)).join("\n");
    assert!(frame.contains("exit 0 · 1.2s") && !frame.contains("hidden"));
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
            .contains("Checking sources")
    );
}

fn astra_budget(used: u64) -> Budget {
    Budget {
        used,
        window: 1_050_000,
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
            assert!(rows[21].starts_with("  0 ├━"));
            assert!(rows[21].ends_with("┊░┤ 1.05M"));
            assert_eq!(buf[(5, 21)].fg, ink);
            assert_eq!(buf[(4, 22)].fg, ink);
            if used == 420_000 {
                assert_eq!(rows[21].matches('━').count(), 34);
                assert!(rows[22].contains("420k used (40%)"));
                assert!(rows[22].contains("614k available"));
                assert!(rows[22].ends_with("16k reserve"));
            }
        }
    }
}

#[test]
fn ruler_distinguishes_early_compaction_from_reserved_space() {
    let mut s = Screen::default();
    s.status.budget = Some(Budget {
        window: 100_000,
        used: 25_000,
        limit: 50_000,
        reserve: 10_000,
    });
    // 94 columns leave 80 cells between the endpoints, excluding the marker.
    let rows = lines(&draw(&mut s, 94, 24));
    assert_eq!(rows[21].chars().position(|c| c == '┊'), Some(45));
    assert_eq!(rows[21].matches('░').count(), 8);
    assert!(rows[22].contains("25k to compact"));
    assert!(rows[22].ends_with("10k reserve"));
    s.update(Update::Edit(25_000, 8_000));
    let rows = lines(&draw(&mut s, 94, 24));
    assert!(rows[22].contains("8k used (8%)"));
    assert!(rows[22].contains("42k to compact"));
}

#[test]
fn ruler_adapts_to_tiny_terminals_menus_and_empty_sessions() {
    let mut s = Screen::default();
    s.status.budget = Some(astra_budget(0));
    let start = lines(&draw(&mut s, 100, 24));
    assert!(!start[21].contains('━'));
    assert!(start[22].contains("0 used (0%)"));
    s.status.budget = Some(astra_budget(970_000));
    let narrow = lines(&draw(&mut s, 32, 24));
    assert!(narrow[22].contains("64k free"));
    assert!(narrow[22].contains("92%"));
    let short = lines(&draw(&mut s, 64, 10));
    assert!(short[9].contains("92%"));
    assert!(!short.join("").contains('┊'));
    s.insert("/");
    let menu = lines(&draw(&mut s, 100, 24));
    assert!(menu[15].starts_with(" ❯ /diff"));
    assert!(!menu.join("").contains('┊'));
    s.set_input(String::new());
    for w in 12..=140 {
        for used in [0, 1, 500, 1000, 2000] {
            let rows = s.ruler(
                w,
                Budget {
                    used,
                    window: 1000,
                    limit: 1000,
                    reserve: 0,
                },
            );
            assert!(
                rows.iter()
                    .all(|l| l.width() <= w && !l.to_string().contains('┊'))
            );
        }
    }
}

#[test]
fn coder_wordmark_uses_a_gradient_at_both_sizes() {
    for theme in ["light", "dark"] {
        let mut s = Screen {
            theme: super::Theme::new(theme),
            ..Screen::default()
        };
        for w in [32, 59, 60, 64, 100] {
            let frame = draw(&mut s, w, 24);
            let title = &lines(&frame)[0];
            let x = title.chars().position(|c| c == 'C').unwrap() as u16;
            assert!(title.contains("Coder  v"));
            assert_ne!(frame[(x, 0)].fg, frame[(x + 4, 0)].fg);
            assert!(frame[(x, 0)].modifier.contains(Modifier::BOLD));
            let green = |color| matches!(color, ratatui::style::Color::Rgb(r,g,b) if g>r && g>b);
            for col in x..x + 5 {
                assert!(green(frame[(col, 0)].fg));
            }
            if w >= 60 {
                assert_eq!(frame[(2, 2)].symbol(), "█");
                assert_ne!(frame[(2, 2)].fg, frame[(26, 2)].fg);
                for row in 0..4 {
                    for col in 2..32 {
                        let cell = &frame[(col, row)];
                        if cell.symbol() != " " {
                            assert!(green(cell.fg));
                        }
                    }
                }
            } else {
                assert_eq!(x, 2);
            }
        }
    }
}

#[test]
fn kill_yank_and_forward_delete_keep_folded_pastes_whole() {
    let body = "重要内容\n".repeat(30);
    let mut s = Screen::default();
    s.paste(&body);
    press(&mut s, K::Char('w'), M::CONTROL);
    assert!(s.input.is_empty());
    press(&mut s, K::Char('y'), M::CONTROL);
    assert_eq!(s.input, body);
    press(&mut s, K::Char('a'), M::CONTROL);
    press(&mut s, K::Char('d'), M::CONTROL);
    assert!(s.input.is_empty());
    press(&mut s, K::Char('y'), M::CONTROL);
    assert_eq!(press(&mut s, K::Enter, M::NONE), Some(body));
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
    press(&mut s, K::Char('d'), M::CONTROL);
    press(&mut s, K::Enter, M::NONE);
    assert!(dir.0.is_dir());
    press(&mut s, K::Char('d'), M::CONTROL);
    press(&mut s, K::Char('y'), M::NONE);
    assert!(temp.path().join("trash/example/.trashed-at").is_file());
    assert!(s.choices().is_empty());
}

#[test]
fn queued_image_drops_preserve_original_bytes_across_withdrawal() {
    let root = tempfile::tempdir().unwrap();
    let first = root.path().join("one.png");
    let second = root.path().join("two files.png");
    let png = b"\x89PNG\r\n\x1a\nfirst";
    std::fs::write(&first, png).unwrap();
    std::fs::write(&second, b"\x89PNG\r\n\x1a\nsecond").unwrap();
    let mut s = Screen::default();
    s.update(Update::Active(true));
    s.insert("compare ");
    s.paste(&format!(
        "{} {} ",
        first.display(),
        second.display().to_string().replace(' ', "\\ ")
    ));
    assert_eq!(s.display_draft().0, "compare @[Image #1] @[Image #2] ");
    std::fs::write(&first, b"replacement").unwrap();
    std::fs::remove_file(&second).unwrap();
    press(&mut s, K::Enter, M::NONE);
    press(&mut s, K::Up, M::NONE);
    press(&mut s, K::Enter, M::NONE);
    let queued = s.queued.lines().pop_front().unwrap();
    assert_eq!(queued.drops[first.to_str().unwrap()], png);
    assert_eq!(
        queued.drops[second.to_str().unwrap()],
        b"\x89PNG\r\n\x1a\nsecond"
    );
    assert!(s.drops.is_empty());
}
