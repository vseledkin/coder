import Coder.System.Levels
/- The request budget belongs to one batch. Interrupted streams can begin
   another batch. All waits count toward the same model call's time budget. -/
namespace Coder.Retry

@[coder_level 0] inductive Cause | server | network | localRefusal | disconnected | stream | malformed
  deriving DecidableEq
@[coder_level 0] inductive Step | request | reconnect | stream | fallback | stop
  deriving DecidableEq
@[coder_level 0] inductive Rule | batch | reconnect | refused | noAdvice | stream | fallback
  deriving DecidableEq

def priority := [Rule.batch, .reconnect, .refused, .noAdvice, .stream, .fallback]

@[coder_level 0] def Rule.action : Rule → Step
  | .batch => .request
  | .reconnect => .reconnect
  | .refused | .noAdvice => .stop
  | .stream => .stream
  | .fallback => .fallback

def applies (cause : Cause) (requests reconnect advised streams fallback : Bool) : Rule → Bool
  | .batch => requests && cause != .stream && cause != .malformed
  | .reconnect => cause == .disconnected && reconnect
  | .refused => cause == .localRefusal
  | .noAdvice => cause == .server && !advised
  | .stream => streams
  | .fallback => fallback

def next (c : Cause) (r n a s f : Bool) : Step :=
  ((priority.find? (applies c r n a s f)).map Rule.action).getD .stop

theorem local_bound (n a s f : Bool) :
    next .localRefusal false n a s f = .stop := by
  cases n <;> cases a <;> cases s <;> cases f <;> decide

theorem no_unadvised_batch (n s f : Bool) :
    next .server false n false s f = .stop := by
  cases n <;> cases s <;> cases f <;> decide

theorem only_lost_network (c : Cause) (r n a s f : Bool) :
    next c r n a s f = .reconnect ↔ c = .disconnected ∧ r = false ∧ n = true := by
  cases c <;> cases r <;> cases n <;> cases a <;> cases s <;> cases f <;> decide

theorem fallback_exhausted (c : Cause) (r n a s f : Bool)
    (h : next c r n a s f = .fallback) : s = false ∧ f = true := by
  revert h
  cases c <;> cases r <;> cases n <;> cases a <;> cases s <;> cases f <;> decide

@[coder_level 0] def fits (limit : Option Nat) (spent delay : Nat) : Bool :=
  limit.all fun cap => spent + delay ≤ cap

def wait (limit : Option Nat) (spent delay : Nat) :=
  if fits limit spent delay then spent + delay else spent

theorem accumulated_bound (cap spent : Nat) (delays : List Nat) (h : spent ≤ cap) :
    delays.foldl (wait (some cap)) spent ≤ cap := by
  induction delays generalizing spent with
  | nil => exact h
  | cons d ds ih =>
    apply ih
    simp [wait, fits]
    split <;> omega

/-- Count attempts and record the ordered retry layers on the HTTP wire.
    Each failure specifies a server-advised wait in milliseconds. -/
@[coder_level 2] def run (c : Cause) (requests streams : Nat) (cap : Option Nat)
    (batch retries spent : Nat) : List Nat → List Nat × Bool
  | [] => ([], true)
  | delay :: failures =>
    let action := next c (batch < requests) false true (retries < streams) false
    if !fits cap spent delay then ([], false) else
      match action with
      | .request =>
        let (events, ok) := run c requests streams cap (batch + 1) retries (spent + delay) failures
        (1 :: (batch + 1) :: events, ok)
      | .stream =>
        let (events, ok) := run c requests streams cap 0 (retries + 1) (spent + delay) failures
        (2 :: (retries + 1) :: events, ok)
      | _ => ([], false)

@[coder_level 2] def runs : List (List Nat) :=
  let scenarios : List (Cause × Nat × Nat × Option Nat × List Nat) := [
    (.server,0,0,none,[10]), (.server,1,1,some 0,[10]), (.server,1,1,some 10,[10,10,10]),
    (.server,1,1,some 20,[10,10,10]), (.server,1,1,none,[10,10,10]),
    (.server,1,1,none,[10,10,10,10]), (.stream,2,1,none,[10]), (.stream,2,1,none,[10,10]),
    (.stream,2,1,some 1,[10]), (.server,2,1,some 300,[100,200]),
    (.server,2,1,some 299,[100,200])]
  scenarios.zipIdx.map fun ((c,r,s,cap,failures),i) =>
    let (events, ok) := run c r s cap 0 0 0 failures
    i :: (events.length / 2 + 1) :: ok.toNat :: events

-- Milliseconds on a monotone clock. Each socket read can wait one idle
-- interval, but only a non-heartbeat packet resets the stall deadline.
namespace Heartbeat

@[coder_level 0] def remaining (idle last now : Nat) := min idle (last + 4 * idle - now)

def packet (last : Nat) (event : Nat × Bool) := if event.2 then event.1 else last

theorem stall (idle last now : Nat) (times : List Nat) (expired : last + 4 * idle ≤ now) :
    remaining idle ((times.map (·, false)).foldl packet last) now = 0 := by
  have unchanged : (times.map (·, false)).foldl packet last = last := by
    induction times with
    | nil => rfl
    | cons t ts ih => simpa [packet] using ih
  simp [unchanged, remaining, Nat.sub_eq_zero_of_le expired]

theorem reset (idle last now : Nat) :
    remaining idle (packet last (now, true)) now = idle := by
  simp [packet, remaining]
  omega

def runs := [false, false, true].map fun reply =>
  let last := [100, 200, 300, 400, 500].foldl (fun prev t => packet prev (t, reply)) 0
  [500, 599, 600, 1099, 1100].map (remaining 150 last)

-- A past Retry-After date permits an immediate retry. The next failure
-- is an interrupted stream with no advice, so its backoff is positive.
-- Project (stream layer, attempt, zero wait) from the CLI retry events.
def recovery :=
  let failures : List (Cause × Option Nat) := [(.server, some 0), (.stream, none)]
  failures.zipIdx.map fun ((cause, advice), i) =>
    let layer := next cause false false advice.isSome (i < 2) false
    [(layer == Step.stream).toNat, i + 1, (advice == some 0).toNat]

end Heartbeat

@[coder_level 0] def Step.rust : Step → String
  | .request => "Step::Request"
  | .reconnect => "Step::Reconnect"
  | .stream => "Step::Stream"
  | .fallback => "Step::Fallback"
  | .stop => "Step::Stop"

@[coder_level 0] def Rule.rust (r : Rule) :=
  let label := r.action.rust
  match r with
  | .batch => "        Cause::Server | Cause::Network | Cause::LocalRefusal | Cause::Disconnected\n            if requests_left =>\n        {\n            " ++ label ++ "\n        }\n"
  | _ =>
    let guard := match r with
      | .reconnect => "Cause::Disconnected if reconnect"
      | .refused => "Cause::LocalRefusal"
      | .noAdvice => "Cause::Server if !advised"
      | .stream => "_ if streams_left"
      | .fallback => "_ if fallback"
      | .batch => ""
    "        " ++ guard ++ " => " ++ label ++ ",\n"

@[coder_level 0] def source := r#"//! Decide which retry budget is eligible after a failed provider attempt.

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
"# ++ String.join (priority.map Rule.rust) ++ r#"        _ => Step::Stop,
    }
}
"#

end Coder.Retry
