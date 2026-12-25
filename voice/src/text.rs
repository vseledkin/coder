//! Clean non-speech markers, join phrases, and match optional stop words.

// Rust guideline compliant 2026-08-12

use icu_normalizer::ComposingNormalizer;
use unicode_segmentation::UnicodeSegmentation;

/// Compare canonically equivalent spellings without dropping accents or marks.
fn normalize(word: &str) -> String {
    ComposingNormalizer::new_nfc()
        .normalize(&word.to_lowercase())
        .into_owned()
}

/// Remove bracketed non-speech markers and collapse whitespace.
pub fn clean(raw: &str) -> String {
    clean_phrase(raw, false)
}

/// Keep repeated command words for live detection, not file transcription.
pub fn dictation(raw: &str) -> String {
    clean_phrase(raw, true)
}

fn clean_phrase(raw: &str, live: bool) -> String {
    let mut kept = String::with_capacity(raw.len());
    let mut depth = 0usize;
    let mut star = false;
    for ch in raw.chars() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth = depth.saturating_sub(1),
            '*' => star = !star,
            _ if depth == 0 && !star => kept.push(ch),
            _ => {}
        }
    }
    let text = kept.split_whitespace().collect::<Vec<_>>().join(" ");
    let text = without_filler_loop(&text, live);
    if text.chars().any(char::is_alphanumeric) {
        text.to_owned()
    } else {
        String::new()
    }
}

/// Remove a punctuated loop of five or more identical short words at the
/// end, optionally followed by a single closing word. Do not blacklist
/// real phrases or strip bare repeated identifiers or numbers.
fn without_filler_loop(text: &str, live: bool) -> &str {
    let words: Vec<_> = text.unicode_word_indices().collect();
    for skip in [0, 1] {
        if words.len() < 5 + skip {
            break;
        }
        let tail = &words[..words.len() - skip];
        let (mut start, last) = tail[tail.len() - 1];
        if last.graphemes(true).count() > 4 || last.chars().any(|c| c.is_numeric() || c == '_') {
            continue;
        }
        let repeated = normalize(last);
        if live && repeated == "go" {
            continue;
        }
        let mut count = 1;
        for &(offset, word) in tail[..tail.len() - 1].iter().rev() {
            if text[offset + word.len()..start].trim().is_empty() || normalize(word) != repeated {
                break;
            }
            start = offset;
            count += 1;
        }
        if count >= 5 {
            return text[..start].trim_end();
        }
    }
    text
}

/// Join recognized phrases without forcing a space at every pause.
pub fn join(left: &str, right: &str) -> String {
    format!("{left}{}{right}", crate::spacing::separator(left, right))
}

/// If `text` ends with one of `stop_words` (as whole words, ignoring case
/// and punctuation), return the text before it with trailing punctuation
/// and spaces removed.
pub fn strip_stop_word(text: &str, stop_words: &[String]) -> Option<String> {
    if stop_words.is_empty() {
        return None;
    }
    let words: Vec<_> = text.unicode_word_indices().collect();
    for stop in stop_words {
        let wanted: Vec<_> = stop.unicode_words().map(normalize).collect();
        if wanted.is_empty() || wanted.len() > words.len() {
            continue;
        }
        let tail = &words[words.len() - wanted.len()..];
        let matches = tail
            .iter()
            .zip(&wanted)
            .all(|((_, got), want)| normalize(got) == *want);
        if matches {
            let cut = tail[0].0;
            return Some(crate::commands::before_command(&text[..cut]).to_owned());
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(list: &[&str]) -> Vec<String> {
        list.iter().map(|s| (*s).to_owned()).collect()
    }

    #[test]
    fn cleans_markers_without_discarding_real_phrases() {
        assert_eq!(clean(" [BLANK_AUDIO] "), "");
        assert_eq!(clean("Продолжение следует..."), "Продолжение следует...");
        assert_eq!(
            clean("Fix the (inaudible) parser  now"),
            "Fix the parser now"
        );
        assert_eq!(clean("Thank you."), "Thank you.");
        assert_eq!(clean("Thank you, it works."), "Thank you, it works.");
    }

    #[test]
    fn rejects_repetitive_filler_tail_without_losing_real_words() {
        assert_eq!(
            clean("Проверь код. Well, well, well, well, well, well, well. Bye."),
            "Проверь код."
        );
        assert_eq!(clean("Ну, ну, ну, ну, ну."), "");
        for phrase in [
            "Well, well, well, well.",
            "go go go go go",
            "1 1 1 1 1",
            "Well, well, well, well, well, check this.",
            "Bye.",
        ] {
            assert_eq!(clean(phrase), phrase);
        }
    }

    #[test]
    fn strips_trailing_stop_word() {
        let stops = words(&["готово", "send it"]);
        assert_eq!(
            strip_stop_word("Почини тест в parser.rs, готово.", &stops).as_deref(),
            Some("Почини тест в parser.rs")
        );
        assert_eq!(
            strip_stop_word("Run the tests. Send it!", &stops).as_deref(),
            Some("Run the tests.")
        );
        assert_eq!(strip_stop_word("Готово", &stops).as_deref(), Some(""));
        assert_eq!(strip_stop_word("готово ли это", &stops), None);
        assert_eq!(strip_stop_word("send", &stops), None);
    }

    #[test]
    fn stop_words_respect_unicode_boundaries_and_accents() {
        let stops = words(&["всё", "envoyé", "送信", "भेजें"]);
        assert_eq!(strip_stop_word("Это все", &stops), None);
        for (text, kept) in [
            ("Это всё", "Это"),
            ("oui envoye\u{301}", "oui"),
            ("本文送信", "本文"),
            ("पाठ भेजें", "पाठ"),
        ] {
            assert_eq!(strip_stop_word(text, &stops).as_deref(), Some(kept));
        }
    }

    #[test]
    fn joins_phrases_without_assuming_spaces() {
        for (a, b, expected) in [
            ("你好", "世界", "你好世界"),
            ("続け", "ます", "続けます"),
            ("ทด", "สอบ", "ทดสอบ"),
            ("صباح", "الخير", "صباح الخير"),
            ("देखो", "यहाँ", "देखो यहाँ"),
            ("hello", ",", "hello,"),
        ] {
            assert_eq!(join(a, b), expected);
        }
    }
}
