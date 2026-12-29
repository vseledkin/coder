import Coder.System.Levels
/- In-band model failures can arrive in JSON, event streams and WebSocket
   messages. Look up codes after ASCII lowercasing. Retain terminal evidence
   across all layers of the error, even when a later layer offers a wait. -/
namespace Coder.Faults

@[coder_level 0] inductive Kind | quota | model | rate | capacity | plan | key | permanent | other
  deriving DecidableEq

@[coder_level 0] def groups : List (Kind × List String) := [
  (.quota, ["insufficient_quota", "quota_exceeded", "billing_hard_limit_reached"]),
  (.model, ["model_not_found"]),
  (.rate, ["rate_limit_exceeded", "rate_limit_error"]),
  (.capacity, ["server_overloaded", "policy_capacity_unavailable"]),
  (.plan, ["subscription_sharing_usage_limit_exceeded"]),
  (.key, ["invalid_api_key", "authentication_error"]),
  (.permanent, ["subscription_sharing_user_not_eligible",
    "subscription_sharing_unsupported_capability", "subscription_sharing_route_not_supported",
    "subscription_sharing_invalid_user", "chatpass_v2_scope_not_authorized",
    "chatpass_v2_invalid_authorization_context", "permission_error", "usage_limit_reached",
    "invalid_request_error", "context_length_exceeded", "content_policy_violation"])]

def classify (s : String) : Kind :=
  ((groups.find? fun g => g.2.contains s).map Prod.fst).getD .other

def terminal : Kind → Bool
  | .rate | .capacity | .other => false
  | _ => true

def retryable (codes : List Kind) (wait : Option Nat) : Bool :=
  !(codes.any terminal) && (!codes.contains .capacity || wait.isSome)

@[coder_level 0] theorem unique_codes : (groups.flatMap Prod.snd).Nodup := by decide

theorem all_recognized : ∀ g ∈ groups, ∀ code ∈ g.2, classify code = g.1 := by
  decide

theorem terminal_wins (codes : List Kind) (k : Kind) (h : k ∈ codes)
    (stop : terminal k = true) (wait : Option Nat) : retryable codes wait = false := by
  have found : codes.any terminal = true := List.any_eq_true.mpr ⟨k, h, stop⟩
  simp [retryable, found]

theorem capacity_needs_advice (codes : List Kind) (h : Kind.capacity ∈ codes) :
    retryable codes none = false := by simp [retryable, h]

/-- Jitter is supplied by the caller only for an unadvised transient error. -/
def attempt (codes : List Kind) (body header : Option Nat) (budget jitter : Nat) : Option Nat :=
  let delay := body.or header
  if retryable codes delay && delay.getD jitter ≤ budget then some (delay.getD jitter) else none

theorem within_budget (codes : List Kind) (body header : Option Nat) (budget jitter ms : Nat)
    (h : attempt codes body header budget jitter = some ms) : ms ≤ budget := by
  simp only [attempt] at h
  split at h
  · rename_i allowed
    cases Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at allowed
    exact allowed.2
  · contradiction

theorem body_first (codes : List Kind) (body cap jitter : Nat) (header : Option Nat) :
    attempt codes (some body) header cap jitter = attempt codes (some body) none cap jitter := by rfl

/-- Millisecond delays for the one permitted stream retry. These scenarios
    all use a specific wait or end before any jitter would be applied. -/
def runs : List (List Nat) :=
  let cases : List (String × Option Nat × Option Nat) := [
    ("quota_exceeded",none,some 0), ("invalid_api_key",none,some 0),
    ("server_overloaded",some 10,none), ("policy_capacity_unavailable",none,some 20),
    ("server_overloaded",none,none), ("server_overloaded",none,none),
    ("server_overloaded",some 100,none), ("quota_exceeded",none,some 0),
    ("server_overloaded",some 25,none), ("server_overloaded",some 0,none),
    ("server_overloaded",some 30,some 10), ("server_overloaded",some 15,none)]
  [0, 1].flatMap fun stream => cases.zipIdx.map fun ((code, body, header), i) =>
    match attempt [classify code] body header 50 200 with
    | none => [stream, i, 1, 0]
    | some ms => [stream, i, 2, 1, ms]

@[coder_level 0] def Kind.rust : Kind → String
  | .quota => "Quota"
  | .model => "Model"
  | .rate => "Rate"
  | .capacity => "Capacity"
  | .plan => "Plan"
  | .key => "Key"
  | .permanent => "Permanent"
  | .other => "Other"

@[coder_level 0] def branch (g : Kind × List String) : String :=
  let sep := if g.1 == .permanent then "\n        | " else " | "
  "        " ++ String.intercalate sep (g.2.map fun code => "\"" ++ code ++ "\"") ++
  " => Kind::" ++ g.1.rust ++ ",\n"

@[coder_level 0] def source := r#"//! Classify provider error codes and decide whether to enter retry handling.

// Rust guideline compliant 2026-08-12

#[derive(Clone, Copy)]
pub(super) enum Kind {
"# ++ String.join ((groups.map Prod.fst ++ [Kind.other]).map fun k => "    " ++ k.rust ++ ",\n") ++ r#"}

pub(super) fn classify(code: &str) -> Kind {
    match code {
"# ++ String.join (groups.map branch) ++ r#"        _ => Kind::Other,
    }
}

pub(super) fn retryable(terminal: bool, capacity: bool, advised: bool) -> bool {
    !terminal && (!capacity || advised)
}
"#

end Coder.Faults
