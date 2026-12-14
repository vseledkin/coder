//! Chat request overrides checked against Coder.Compaction in Lean.

// Rust guideline compliant 2026-08-12

const RESERVED: &[&str] = &[
    "model",
    "messages",
    "tools",
    "tool_choice",
    "functions",
    "function_call",
];
const SUMMARY: &[&str] = &[
    "parallel_tool_calls",
    "input",
    "system",
    "instructions",
    "max_tokens",
    "max_completion_tokens",
    "max_output_tokens",
    "response_format",
    "text",
];

pub(super) fn allowed(key: &str, summary: bool) -> bool {
    !RESERVED.contains(&key) && (!summary || !SUMMARY.contains(&key))
}
