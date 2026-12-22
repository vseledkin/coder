//! Narrow synchronous adapter for tool-free Full text turns.
//!
//! The interpreter chooses the operation. Only the host can produce an
//! observation, and no operation conveys an endpoint, command or credential.

// Rust guideline compliant 2026-08-12

use crate::{Input, Profile, Program, Report, Script};

/// A single selected primitive at the host boundary.
#[derive(Debug)]
pub enum Action<'a> {
    Open(&'a str),
    Begin,
    PrepareEdit,
    CheckCost,
    Measure,
    Prepare,
    Send,
    Decode,
    Accept,
    Finish,
    RecordRefusal,
    AccountUnusable,
}

/// Observations are not control destinations or grants.
#[derive(Debug)]
pub enum Observation {
    Ready,
    Empty,
    Cutoff,
    Final,
    Refusal,
    Unusable,
    Answer(String),
}

/// Caller-owned adapter, with the raw response kept outside the graph.
pub trait Adapter {
    /// Execute a bounded operation or return a payload-free failure code.
    ///
    /// # Errors
    /// The adapter must reject stale handles and prohibited operations.
    fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str>;
}

/// Run a text graph with a host-selected turn bound and no scripted replies.
pub fn execute<'a>(
    program: &'a Program,
    entry: &str,
    prompt: String,
    turns: u32,
    adapter: &mut dyn Adapter,
) -> Report<'a> {
    let script = Script {
        profile: Profile::Full,
        grants: vec!["model".into()],
        turn_limit: turns.into(),
        // Allow up to 32 visits per requested text turn plus setup and exit.
        activation_limit: (turns as usize)
            .saturating_mul(32)
            .saturating_add(8)
            .min(10_000),
        ..Script::default()
    };
    crate::interpret(
        program,
        Some(entry),
        Input::Prompt(prompt),
        script,
        Some(adapter),
    )
}
