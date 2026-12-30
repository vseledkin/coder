import Coder.System.Levels
/- The scheduler observes tool responses and samples a monotonic clock at
   request boundaries. A visible message starts a new interval and budget. -/
namespace Coder.Progress

@[coder_level 0] def threshold := 5
@[coder_level 0] def delay := 60
@[coder_level 0] def budget := 3

structure State where
  since : Nat
  silent : Nat
  sent : Nat
  deriving DecidableEq

def fresh (now : Nat) : State := ⟨now, 0, 0⟩

def observe (s : State) (now : Nat) (visible : Bool) : State :=
  if visible then fresh now else {s with silent := min (s.silent + 1) 255}

@[coder_level 0] inductive Block | noResponse | exhausted | tooSoon
@[coder_level 0] def rules := [Block.noResponse, .exhausted, .tooSoon]

def blocks (s : State) (now : Nat) : Block → Bool
  | .noResponse => s.silent == 0
  | .exhausted => s.sent ≥ budget
  | .tooSoon => s.silent < threshold && now - s.since < delay

-- Zero denotes no note. Notes are numbered from one.
def poll (s : State) (now : Nat) : State × Nat :=
  if rules.any (blocks s now) then (s, 0)
  else (⟨now, 0, s.sent + 1⟩, s.sent + 1)

theorem due_iff (s : State) (t : Nat) :
    0 < (poll s t).2 ↔ 0 < s.silent ∧ s.sent < budget ∧
      (threshold ≤ s.silent ∨ delay ≤ t - s.since) := by
  simp [poll, rules, blocks]
  split <;> simp_all <;> omega

theorem bounded (s : State) (t : Nat) (h : s.sent ≤ budget) :
    (poll s t).1.sent ≤ budget ∧ (poll s t).2 ≤ budget := by
  simp [poll, rules, blocks]
  split <;> simp_all <;> omega

theorem no_stack (s : State) (t u : Nat) (h : 0 < (poll s t).2) :
    (poll (poll s t).1 u).2 = 0 := by
  have reset : (poll s t).1.silent = 0 := by
    unfold poll at h ⊢
    split <;> simp_all
  rw [poll]
  simp [rules, blocks, reset]

@[coder_level 2] theorem visible_resets (s : State) (t u : Nat) :
    poll (observe s t true) u = (fresh t, 0) := by
  simp [poll, observe, fresh, rules, blocks]

theorem saturating (s : State) (t : Nat) :
    (observe s t false).silent ≤ 255 ∧
    (threshold ≤ (observe s t false).silent ↔ threshold ≤ s.silent + 1) := by
  simp [observe, threshold]
  omega

/-- Time since the previous note or visible message alone never earns a note. -/
@[coder_level 2] def timed : List (List Nat) :=
  let (a, first) := poll (fresh 0) 120
  let (b, second) := poll (observe a 120 false) 120
  let (c, third) := poll b 120
  let (d, fourth) := poll (observe c 120 false) 179
  let (_, fifth) := poll d 180
  [[first, second, third, fourth, fifth]]

/-- Each request carries every prior note. The journal stores each new note's
    index within its budget. Only the sixth tool response has visible text. -/
@[coder_level 2] def requests : List (List Nat) :=
  let (_, delivered, journal) := (List.range 11).foldl (fun (s, totals, notes) i =>
    let (next, n) := poll (observe s 0 (i == 5)) 0
    let log := if n == 0 then notes else notes ++ [n]
    (next, totals ++ [log.length], log)) (fresh 0, [0], [])
  [delivered, journal]

@[coder_level 0] def render : Block → String
  | .noResponse => "self.silent == 0"
  | .exhausted => "self.sent >= MAX_REMINDERS"
  | .tooSoon => "(self.silent < SILENT_RESPONSES && now.duration_since(self.since) < SILENT_TIME)"

@[coder_level 0] def source := r#"//! Schedule bounded progress reminders on requests the agent already needs.

// Rust guideline compliant 2026-08-12

use std::time::{Duration, Instant};

const SILENT_RESPONSES: u8 = "# ++ toString threshold ++ r#";
const SILENT_TIME: Duration = Duration::from_secs("# ++ toString delay ++ r#");
const MAX_REMINDERS: u8 = "# ++ toString budget ++ r#";

/// One user's turn, reset only by visible assistant text or another user message.
pub(crate) struct Reminder {
    since: Instant,
    silent: u8,
    sent: u8,
}

impl Reminder {
    pub(crate) fn new(now: Instant) -> Self {
        Self {
            since: now,
            silent: 0,
            sent: 0,
        }
    }

    pub(crate) fn observe(&mut self, visible: bool, now: Instant) {
        if visible {
            *self = Self::new(now);
        } else {
            self.silent = self.silent.saturating_add(1);
        }
    }

    /// Re-arm after emitting a note so slow operations cannot stack reminders.
    pub(crate) fn due(&mut self, now: Instant) -> Option<u8> {
        if "# ++ String.intercalate "\n            || " (rules.map render) ++ r#"
        {
            return None;
        }
        self.sent += 1;
        self.silent = 0;
        self.since = now;
        Some(self.sent)
    }
}
"#

end Coder.Progress
