//! Serial journal rules checked against Coder.Playback in Lean.

// Rust guideline compliant 2026-08-12

pub(super) fn boundary(kind: &str) -> bool {
    matches!(
        kind,
        "user"
            | "assistant"
            | "interrupt"
            | "rewind"
            | "finish"
            | "turn_end"
            | "refusal"
            | "session"
            | "request_start"
            | "model_call"
            | "recovery"
    )
}

pub(super) fn accepts(
    call_id: Option<&str>,
    result_id: Option<&str>,
    tool: &str,
    reported: Option<&str>,
) -> bool {
    call_id == result_id && (reported.is_none() || reported == Some(tool))
}
