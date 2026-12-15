//! Classify provider error codes and decide whether to enter retry handling.

// Rust guideline compliant 2026-08-12

#[derive(Clone, Copy)]
pub(super) enum Kind {
    Quota,
    Model,
    Rate,
    Capacity,
    Plan,
    Key,
    Permanent,
    Other,
}

pub(super) fn classify(code: &str) -> Kind {
    match code {
        "insufficient_quota" | "quota_exceeded" | "billing_hard_limit_reached" => Kind::Quota,
        "model_not_found" => Kind::Model,
        "rate_limit_exceeded" | "rate_limit_error" => Kind::Rate,
        "server_overloaded" | "policy_capacity_unavailable" => Kind::Capacity,
        "subscription_sharing_usage_limit_exceeded" => Kind::Plan,
        "invalid_api_key" | "authentication_error" => Kind::Key,
        "subscription_sharing_user_not_eligible"
        | "subscription_sharing_unsupported_capability"
        | "subscription_sharing_route_not_supported"
        | "subscription_sharing_invalid_user"
        | "chatpass_v2_scope_not_authorized"
        | "chatpass_v2_invalid_authorization_context"
        | "permission_error"
        | "usage_limit_reached"
        | "invalid_request_error"
        | "context_length_exceeded"
        | "content_policy_violation" => Kind::Permanent,
        _ => Kind::Other,
    }
}

pub(super) fn retryable(terminal: bool, capacity: bool, advised: bool) -> bool {
    !terminal && (!capacity || advised)
}
