//! Use the same Unicode boundary rules for phrase joins and draft insertion.

// Rust guideline compliant 2026-08-12

use icu_properties::{CodePointMapData, props::LineBreak as L};

/// Return the separator for two adjacent pieces of recognized or typed text.
pub fn separator(left: &str, right: &str) -> &'static str {
    let (Some(a), Some(b)) = (left.chars().next_back(), right.chars().next()) else {
        return "";
    };
    if a.is_whitespace() || b.is_whitespace() {
        return "";
    }
    let classes = CodePointMapData::<L>::new();
    let a = classes.get(a);
    let b = classes.get(b);
    // Do not invent spaces in scripts that routinely wrap without them,
    // or between punctuation and the text it belongs to.
    let compact = |class| {
        matches!(
            class,
            L::Ideographic | L::ConditionalJapaneseStarter | L::ComplexContext | L::Nonstarter
        )
    };
    if compact(a)
        || compact(b)
        || a == L::OpenPunctuation
        || matches!(
            b,
            L::CloseParenthesis
                | L::ClosePunctuation
                | L::Exclamation
                | L::InfixNumeric
                | L::CombiningMark
        )
    {
        ""
    } else {
        " "
    }
}
