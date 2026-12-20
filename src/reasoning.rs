//! Format provider-supplied summary steps for the activity line and scrollback.

// Rust guideline compliant 2026-08-12

use std::borrow::Cow;

/// Text output outside the full-screen UI. Protocol clients receive their own events.
pub(crate) enum Print {
    Hidden,
    Titles,
    Full,
}

impl Print {
    pub(crate) fn render(&self, text: &str) -> Option<String> {
        match self {
            Self::Hidden => None,
            Self::Titles => note(text, true, false),
            Self::Full => note(text, true, true),
        }
    }
}

/// Only expose a complete bold heading during streaming. Otherwise wait for
/// the end of the part before treating its first line as the title.
pub(crate) fn split(text: &str, complete: bool) -> Option<(&str, &str)> {
    parts(text, complete, false)
}

fn parts(text: &str, complete: bool, full: bool) -> Option<(&str, &str)> {
    let text = text.trim_start();
    if let Some((title, body)) = text.strip_prefix("**").and_then(|s| s.split_once("**"))
        && !title.trim().is_empty()
    {
        return Some((title.trim(), body.trim()));
    }
    if !complete {
        return None;
    }
    let first = text.lines().next()?.trim_end();
    // Only the preview has a character budget. Keep the entire first
    // line in full mode so the terminal can wrap it at its actual width.
    let title = match first.char_indices().nth(100) {
        Some((end, _)) if !full => &first[..end],
        _ => first,
    };
    Some((title, text[first.len()..].trim()))
}

fn note(text: &str, finished: bool, full: bool) -> Option<String> {
    format_step(text, finished, full, "◇ ", "\n │ ")
}

// Full-screen summaries get their gutter and marker only after wrapping.
pub(crate) fn summary(text: &str, finished: bool) -> Option<String> {
    format_step(text, finished, true, "", "\n")
}

fn format_step(
    text: &str,
    finished: bool,
    full: bool,
    prefix: &str,
    separator: &str,
) -> Option<String> {
    let text = crate::terminal::clean(text);
    let (title, body) = parts(&text, true, full)?;
    let title = if finished {
        past_tense(title)
    } else {
        Cow::Borrowed(title)
    };
    let mut out = format!("{prefix}{title}");
    if full {
        for line in body.lines().filter(|line| !line.trim().is_empty()) {
            out.push_str(separator);
            out.push_str(line);
        }
    }
    Some(out)
}

fn past_tense(title: &str) -> Cow<'_, str> {
    let mut words = title.split(' ');
    let Some(mut result) = words.next().and_then(past) else {
        return Cow::Borrowed(title);
    };
    let mut joined = false;
    for word in words {
        result.push(' ');
        if joined && let Some(verb) = past(word) {
            result.push_str(&verb);
        } else {
            result.push_str(word);
        }
        joined = matches!(word, "and" | "or");
    }
    Cow::Owned(result)
}

fn past(word: &str) -> Option<String> {
    let lower = word.to_ascii_lowercase();
    let stem = lower.strip_suffix("ing")?;
    if stem.len() < 2
        || !word.bytes().all(|b| b.is_ascii_alphabetic())
        || matches!(
            lower.as_str(),
            "anything"
                | "billing"
                | "ceiling"
                | "evening"
                | "everything"
                | "morning"
                | "nothing"
                | "pricing"
                | "something"
                | "spring"
                | "string"
                | "thing"
                | "things"
        )
    {
        return None;
    }
    let mut done = ["", "re", "un", "over", "out", "mis", "under"]
        .into_iter()
        .find_map(|prefix| {
            let verb = irregular(lower.strip_prefix(prefix)?)?;
            Some(format!("{prefix}{verb}"))
        })
        .unwrap_or_else(|| {
            if let Some(root) = stem.strip_suffix('y')
                && !root.ends_with(['a', 'e', 'i', 'o', 'u'])
            {
                format!("{root}ied")
            } else if stem.ends_with('e') {
                format!("{stem}d")
            } else {
                format!("{stem}ed")
            }
        });
    if word.as_bytes()[0].is_ascii_uppercase() {
        done[..1].make_ascii_uppercase();
    }
    Some(done)
}

// Keep the same English exceptions as Freehand's terminal renderer.
fn irregular(word: &str) -> Option<&'static str> {
    Some(match word {
        "being" => "was",
        "beginning" => "began",
        "breaking" => "broke",
        "bringing" => "brought",
        "building" => "built",
        "buying" => "bought",
        "catching" => "caught",
        "choosing" => "chose",
        "coming" => "came",
        "cutting" => "cut",
        "dealing" => "dealt",
        "digging" => "dug",
        "doing" => "did",
        "drawing" => "drew",
        "feeling" => "felt",
        "finding" => "found",
        "getting" => "got",
        "giving" => "gave",
        "going" => "went",
        "having" => "had",
        "hitting" => "hit",
        "holding" => "held",
        "keeping" => "kept",
        "knowing" => "knew",
        "laying" => "laid",
        "leading" => "led",
        "leaving" => "left",
        "letting" => "let",
        "losing" => "lost",
        "making" => "made",
        "meaning" => "meant",
        "meeting" => "met",
        "paying" => "paid",
        "putting" => "put",
        "reading" => "read",
        "running" => "ran",
        "saying" => "said",
        "seeing" => "saw",
        "seeking" => "sought",
        "selling" => "sold",
        "sending" => "sent",
        "setting" => "set",
        "shooting" => "shot",
        "showing" => "showed",
        "sitting" => "sat",
        "speaking" => "spoke",
        "spending" => "spent",
        "splitting" => "split",
        "standing" => "stood",
        "sticking" => "stuck",
        "taking" => "took",
        "teaching" => "taught",
        "telling" => "told",
        "thinking" => "thought",
        "understanding" => "understood",
        "winning" => "won",
        "writing" => "wrote",
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn step_titles_follow_freehands_inflection_rules() {
        for (title, expected) in [
            ("Clarifying terminal-bench4", "Clarified terminal-bench4"),
            ("Planning the fix", "Planned the fix"),
            ("Exploring caching options", "Explored caching options"),
            ("Reading and writing files", "Read and wrote files"),
            ("Rethinking the approach", "Rethought the approach"),
            ("Playing it safe", "Played it safe"),
            ("Agreeing on names", "Agreed on names"),
            ("Pricing details", "Pricing details"),
            ("Next steps", "Next steps"),
            ("Проверка файлов", "Проверка файлов"),
        ] {
            assert_eq!(past_tense(title), expected);
        }
    }

    #[test]
    fn titles_wait_for_the_delimiter_and_truncate_plain_lines_by_character() {
        assert_eq!(split("**Reading files*", false), None);
        assert_eq!(
            split(" **Reading files**\n\nDetails", false),
            Some(("Reading files", "Details"))
        );
        let mut rows = Vec::new();
        for n in [1, 99, 100, 101, 200] {
            let text = format!("{}\nmore", "界".repeat(n));
            assert!(split(&text, false).is_none());
            let (title, body) = split(&text, true).unwrap();
            assert_eq!(body, "more");
            let mut row = vec![n as u64, title.chars().count() as u64];
            for mode in [Print::Hidden, Print::Titles, Print::Full] {
                let line = mode.render(&text).unwrap_or_default();
                row.extend([
                    line.matches('界').count() as u64,
                    line.contains("more").into(),
                ]);
            }
            rows.push(row);
        }
        crate::receipts::observe("summaryModes.json", &rows);
        assert_eq!(
            note("**Checking files**", false, true).unwrap(),
            "◇ Checking files"
        );
        assert_eq!(
            note("Checking files\nDetails", true, false).unwrap(),
            "◇ Checked files"
        );
    }
}
