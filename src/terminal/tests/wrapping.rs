//! Functional checks for narrow replies and multiline choices.

// Rust guideline compliant 2026-08-12

use super::{K, M, Modifier, Screen, draw, lines};
use crate::terminal::{Theme, dialog::Dialog, transcript};
use crossterm::event::{Event, KeyEvent};
use unicode_width::UnicodeWidthStr;

#[test]
fn cjk_wrap_preserves_punctuation_copy_text_and_styled_words() {
    let text = "试着用 **这个工具**（详细说明），结果如下。请检查「最新版本」的设置，完成后重新运行。カタカナノナガイコトバデス。";
    for width in 30..90 {
        let mut out = transcript::Rows::default();
        transcript::reply(text, width, Theme::default(), false, &mut out);
        let mut restored = String::new();
        for (line, info) in out.lines.iter().zip(&out.copy).skip(1) {
            let printed = line.to_string();
            assert!(printed.width() <= width, "{width} {printed}");
            let body = printed.chars().skip(4).collect::<String>();
            assert!(
                !body.starts_with(['，', '。', '）', '」']),
                "{width} {printed}"
            );
            assert!(
                !body.trim_end().ends_with(['（', '「']),
                "{width} {printed}"
            );
            if !restored.is_empty() {
                restored.push_str(info.before);
            }
            restored.push_str(body.trim_end());
        }
        assert_eq!(restored, text.replace("**", ""));
        let bold: String = out
            .lines
            .iter()
            .flat_map(|line| &line.spans)
            .filter(|span| span.style.add_modifier.contains(Modifier::BOLD))
            .map(|span| span.content.as_ref())
            .collect();
        assert_eq!(bold, "这个工具");
    }
    let english = "Plain English text wraps as before, at spaces and never inside a word.";
    let mut rows = transcript::Rows::default();
    transcript::reply(english, 44, Theme::default(), false, &mut rows);
    assert_eq!(
        rows.lines[1].to_string().trim_end(),
        " ├─ Plain English text wraps as before, at"
    );
}

#[test]
fn narrow_dialog_wraps_choices_and_keeps_the_selected_action_visible() {
    let label = "Restore the conversation and keep the files on disk";
    let command = "abcdefghijklmnopqrstuvwx0123456789";
    let mut choices = (0..19)
        .map(|n| (n.to_string(), format!("Earlier choice {n}")))
        .collect::<Vec<_>>();
    choices.push(("restore".into(), label.into()));
    let (dialog, answer) = Dialog::local_picker("Rewind", command, choices);
    let mut screen = Screen {
        dialog: Some(dialog),
        ..Default::default()
    };
    for _ in 0..19 {
        let dialog = screen.dialog.as_mut().unwrap();
        assert!(!dialog.event(Event::Key(KeyEvent::new(K::Down, M::NONE))));
    }
    let shown = lines(&draw(&mut screen, 32, 14)).join("\n");
    let flat = shown.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(flat.contains(label), "{shown}");
    assert!(flat.contains("20 of 20"), "{shown}");
    assert!(
        shown
            .split_whitespace()
            .collect::<String>()
            .contains(command),
        "{shown}"
    );
    assert!(
        screen
            .dialog
            .as_mut()
            .unwrap()
            .event(Event::Key(KeyEvent::new(K::Enter, M::NONE)))
    );
    assert_eq!(answer.recv().unwrap().as_deref(), Some("restore"));
}

#[test]
fn link_click_requires_a_stable_target_and_no_selection() {
    let mut observations = Vec::new();
    for enabled in [false, true] {
        for selection in [false, true] {
            for moved in [false, true] {
                for changed in [false, true] {
                    let mut s = Screen {
                        mouse: enabled,
                        select_word: selection,
                        ..Default::default()
                    };
                    s.log.partial = "[Label](https://example.org/one)".into();
                    let shown = lines(&draw(&mut s, 48, 16));
                    let y = shown.iter().position(|l| l.contains("Label")).unwrap() as u16;
                    let at = (y, 4);
                    s.press_link(at);
                    s.drag = Some((at, at));
                    if changed {
                        s.log.partial = "[Label](https://example.org/two)".into();
                    }
                    draw(&mut s, 48, 16);
                    let url = s.release_link((y, 4 + u16::from(moved)));
                    let expected = enabled && !selection && !moved && !changed;
                    assert_eq!(
                        url.as_deref(),
                        expected.then_some("https://example.org/one")
                    );
                    assert!(s.release_link(at).is_none());
                    observations
                        .push([enabled, selection, moved, changed, url.is_some()].map(u8::from));
                }
            }
        }
    }
    crate::receipts::observe("linkClicks.json", &observations);
}

#[test]
fn web_links_follow_wrapped_cells_and_exclude_non_web_content() {
    let mut s = Screen {
        mouse: true,
        ..Default::default()
    };
    let text = concat!(
        "前 [**界** long `label` here](https://example.org/first) (https://example.org/a_(b)?c=1&d=2).\n\n",
        "[bad](javascript:alert) [file](file:///tmp/a) [private](https://a:b@example.org/) `https://example.org/code`\n\n",
        "| Page |\n|---|\n| [Docs](http://example.org/docs) |\n\n",
        "```\nhttps://example.org/fence\n```\n\n",
        "![Image](https://example.org/image) [![View](https://example.org/thumb)](https://example.org/full)"
    );
    s.log.push(transcript::Entry::Reply(text.into()));
    for w in [80, 16, 22, 44] {
        let frame = draw(&mut s, w, 40);
        let mut labels: [String; 5] = Default::default();
        for y in 0..40 {
            for x in 0..w {
                let at = (y, x);
                s.press_link(at);
                s.drag = Some((at, at));
                if let Some(url) = s.release_link(at) {
                    let i = match &*url {
                        "https://example.org/first" => 0,
                        "https://example.org/a_(b)?c=1&d=2" => 1,
                        "http://example.org/docs" => 2,
                        "https://example.org/image" => 3,
                        "https://example.org/full" => 4,
                        _ => panic!("unexpected target {url}"),
                    };
                    assert!(x >= 4);
                    labels[i].push_str(frame[(x, y)].symbol().trim());
                }
                s.drag = None;
            }
        }
        assert_eq!(
            labels,
            [
                "界longlabelhere",
                "https://example.org/a_(b)?c=1&d=2",
                "Docs",
                "Image",
                "View"
            ]
        );
    }
    draw(&mut s, 10, 5);
    assert!(s.copy_rows.is_empty());
}
