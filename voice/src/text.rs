//! Clean Whisper output: drop non-speech markers and known silence
//! hallucinations, join phrases and find a trailing stop word.

/// Phrases Whisper tends to invent on silence or noise. A phrase whose whole
/// text matches one of these (ignoring case and punctuation) is dropped.
const HALLUCINATIONS: &[&str] = &[
    "thank you",
    "thanks for watching",
    "thank you for watching",
    "please subscribe",
    "subtitles by the amara org community",
    "you",
    "продолжение следует",
    "спасибо за просмотр",
    "субтитры сделал dimatorzok",
    "субтитры создавал dimatorzok",
    "редактор субтитров а синецкая корректор а егорова",
    "подписывайтесь на канал",
];

/// Normalize for comparisons: lowercase letters and digits separated by
/// single spaces. `ё` folds to `е` so a stop word matches either spelling.
pub fn normalize(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for word in text
        .split(|c: char| !c.is_alphanumeric())
        .filter(|w| !w.is_empty())
    {
        if !out.is_empty() {
            out.push(' ');
        }
        for ch in word.chars().flat_map(char::to_lowercase) {
            out.push(if ch == 'ё' { 'е' } else { ch });
        }
    }
    out
}

/// Remove bracketed non-speech markers such as `[BLANK_AUDIO]`, `(музыка)`
/// or `*laughs*`, collapse whitespace and drop known hallucinations.
pub fn clean(raw: &str) -> String {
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
    let text = without_filler_loop(&text);
    let norm = normalize(text);
    if norm.is_empty() || HALLUCINATIONS.contains(&norm.as_str()) {
        return String::new();
    }
    text.to_owned()
}

/// Discard a repetitive filler tail, not an arbitrary repeated identifier,
/// number, or a real sentence following a repetition. A short sign-off is a
/// common continuation of this failure on background noise.
fn without_filler_loop(text: &str) -> &str {
    let words = word_spans(text);
    let mut tail = words.iter().rev().peekable();
    if tail
        .peek()
        .is_some_and(|(_, w)| w.eq_ignore_ascii_case("bye"))
    {
        tail.next();
    }
    let Some((_, last)) = tail.peek() else {
        return text;
    };
    let filler = normalize(last);
    if !matches!(filler.as_str(), "well" | "uh" | "um" | "ну" | "эм") {
        return text;
    }
    let mut start = text.len();
    let mut run = 0;
    for &(offset, word) in tail {
        if normalize(word) != filler {
            break;
        }
        start = offset;
        run += 1;
    }
    if run >= 5 {
        text[..start].trim_end()
    } else {
        text
    }
}

/// Join two phrases with one space.
pub fn join(left: &str, right: &str) -> String {
    match (left.is_empty(), right.is_empty()) {
        (true, _) => right.to_owned(),
        (_, true) => left.to_owned(),
        _ => format!("{left} {right}"),
    }
}

/// If `text` ends with one of `stop_words` (as whole words, ignoring case
/// and punctuation), return the text before it with trailing punctuation
/// and spaces removed.
pub fn strip_stop_word(text: &str, stop_words: &[String]) -> Option<String> {
    let words: Vec<(usize, &str)> = word_spans(text);
    for stop in stop_words {
        let stop = normalize(stop);
        let wanted: Vec<&str> = stop.split(' ').filter(|w| !w.is_empty()).collect();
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
            let kept =
                text[..cut].trim_end_matches(|c: char| c.is_whitespace() || is_soft_punctuation(c));
            return Some(kept.to_owned());
        }
    }
    None
}

fn is_soft_punctuation(c: char) -> bool {
    matches!(c, ',' | ';' | ':' | '-' | '—' | '–' | '…')
}

/// Byte offsets and text of each alphanumeric word.
fn word_spans(text: &str) -> Vec<(usize, &str)> {
    let mut spans = vec![];
    let mut start = None;
    for (i, ch) in text.char_indices() {
        match (ch.is_alphanumeric(), start) {
            (true, None) => start = Some(i),
            (false, Some(s)) => {
                spans.push((s, &text[s..i]));
                start = None;
            }
            _ => {}
        }
    }
    if let Some(s) = start {
        spans.push((s, &text[s..]));
    }
    spans
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(list: &[&str]) -> Vec<String> {
        list.iter().map(|s| (*s).to_owned()).collect()
    }

    #[test]
    fn cleans_markers_and_hallucinations() {
        assert_eq!(clean(" [BLANK_AUDIO] "), "");
        assert_eq!(clean("Продолжение следует..."), "");
        assert_eq!(
            clean("Fix the (inaudible) parser  now"),
            "Fix the parser now"
        );
        assert_eq!(clean("Thank you."), "");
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
    fn stop_word_ignores_yo() {
        let stops = words(&["всё"]);
        assert_eq!(strip_stop_word("Это все", &stops).as_deref(), Some("Это"));
    }
}
