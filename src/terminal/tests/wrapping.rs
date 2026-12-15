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
