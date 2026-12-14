//! Decide which retry budget is eligible after a failed provider attempt.

// Rust guideline compliant 2026-08-12

use super::Cause;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Step {
    Request,
    Reconnect,
    Stream,
    Fallback,
    Stop,
}

pub(super) fn next(
    cause: Cause,
    requests_left: bool,
    reconnect: bool,
    advised: bool,
    streams_left: bool,
    fallback: bool,
) -> Step {
    match cause {
        Cause::Server | Cause::Network | Cause::LocalRefusal | Cause::Disconnected
            if requests_left =>
        {
            Step::Request
        }
        Cause::Disconnected if reconnect => Step::Reconnect,
        Cause::LocalRefusal => Step::Stop,
        Cause::Server if !advised => Step::Stop,
        _ if streams_left => Step::Stream,
        _ if fallback => Step::Fallback,
        _ => Step::Stop,
    }
}
