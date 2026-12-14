//! Distinguish a command prefix in a folded paste from an explicit command.

// Rust guideline compliant 2026-08-12

pub(super) fn large(text: &str) -> bool {
    text.chars().count() > 1500 || text.trim_end_matches('\n').matches('\n').count() >= 20
}

pub(super) fn literal(text: &str, pastes: &[String]) -> bool {
    text.starts_with(['!', '/'])
        && !text.starts_with("!!")
        && pastes.iter().any(|body| text.starts_with(body))
}
