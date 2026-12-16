/- Model the boundary between terminal replies and input events. The
   recognizer supplies the prefix length and the frame classification. -/
namespace Coder.Terminal

inductive Test | boundary | timeout | invalid | paused

structure Fragment where
  recognized : Nat
  paused : Option Nat
  boundary : Bool
  timeout : Bool
  invalid : Bool

def Test.eval (f : Fragment) : Test → Bool
  | .boundary => f.boundary
  | .timeout => f.timeout
  | .invalid => f.invalid
  | .paused => f.paused.isSome

def Test.rust : Test → String
  | .boundary => "boundary"
  | .timeout => "timeout"
  | .invalid => "invalid"
  | .paused => "paused.is_some()"

def rules : List (List Test) := [[.boundary], [.timeout, .invalid, .paused]]

def cut (f : Fragment) : Option Nat :=
  if rules.any (fun r => r.all (Test.eval f)) then
    some (min f.recognized (f.paused.getD f.recognized))
  else none

def source : String :=
  "//! Unfinished appearance reports checked against Coder.Terminal in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\npub(super) fn cut(\n" ++
  "    recognized: usize,\n    paused: Option<usize>,\n    boundary: bool,\n" ++
  "    timeout: bool,\n    invalid: bool,\n) -> Option<usize> {\n    if " ++
  String.intercalate " || " (rules.map fun r => String.intercalate " && " (r.map Test.rust)) ++
  " {\n        Some(recognized.min(paused.unwrap_or(recognized)))\n" ++
  "    } else {\n        None\n    }\n}\n"

theorem wait_valid (n : Nat) (gap : Option Nat) (t : Bool) :
    cut ⟨n, gap, false, t, false⟩ = none := by simp [cut, rules, Test.eval]

theorem bounded (f : Fragment) (n : Nat) (h : cut f = some n) :
    n ≤ f.recognized ∧ ∀ p, f.paused = some p → n ≤ p := by
  unfold cut at h
  split at h
  · cases h
    exact ⟨Nat.min_le_left .., fun p hp => by rw [hp]; exact Nat.min_le_right .. ⟩
  · contradiction

-- The prefix can include part of the draft, e.g. a word starting with
-- hexadecimal digits. A known pause protects that part too.
theorem no_loss (report draft : List Nat) (extra : Nat) (boundary : Bool) :
    ((cut ⟨report.length + extra, some report.length, boundary, true, true⟩).map
      (fun n => (report ++ draft).drop n)) = some draft := by
  cases boundary <;> simp [cut, rules, Test.eval, Nat.min_eq_right]

theorem control_boundary (report draft : List Nat) :
    ((cut ⟨report.length, none, true, false, false⟩).map
      (fun n => (report ++ draft).drop n)) = some draft := by
  simp [cut, rules, Test.eval]

-- Complete replies stay separate from keys even if a delay falls
-- between any two reads. A bracketed paste is a single literal event.
inductive Event
  | keys (bytes : List Nat)
  | paste (bytes : List Nat)
  | reply (value : Nat)

def keys : Event → List Nat
  | .keys data => data
  | _ => []

def pasted : Event → List (List Nat)
  | .paste data => [data]
  | _ => []

def reports : Event → List Nat
  | .reply value => [value]
  | _ => []

theorem report_isolation (xs ys : List Event) (r : Nat) :
    (xs ++ .reply r :: ys).flatMap keys = (xs ++ ys).flatMap keys ∧
    (xs ++ .reply r :: ys).flatMap pasted = (xs ++ ys).flatMap pasted := by
  simp [keys,pasted]

theorem paste_isolation (xs ys : List Event) (p : List Nat) :
    (xs ++ .paste p :: ys).flatMap keys = (xs ++ ys).flatMap keys ∧
    (xs ++ .paste p :: ys).flatMap reports = (xs ++ ys).flatMap reports ∧
    (xs ++ .paste p :: ys).flatMap pasted = xs.flatMap pasted ++ [p] ++ ys.flatMap pasted := by
  simp [keys, reports, pasted]

def afterSplit (wire draft : List Nat) (i : Nat) :=
  ((wire.take i ++ wire.drop i) ++ draft).drop wire.length

theorem split (wire draft : List Nat) (i : Nat) : afterSplit wire draft i = draft := by
  simp [afterSplit]

inductive Theme | dark | light | auto

def startupTheme (saved : Option Theme) (lightBackground : Bool) : Bool × Bool :=
  match saved.getD .dark with
  | .dark => (false, false)
  | .light => (true, false)
  | .auto => (lightBackground, true)

example (lightBackground : Bool) : startupTheme none lightBackground = (false, false) := rfl

def learn (old : Option Nat) (mode : Nat) := old.orElse fun _ => some mode
def subscribed (mode : Nat) := decide (1 ≤ mode ∧ mode ≤ 3)
def owns (mode : Nat) := mode == 2

theorem original (mode : Nat) (later : List Nat) :
    (mode :: later).foldl learn none = some mode := by
  change later.foldl learn (some mode) = _
  induction later with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem restore_only_owned (mode : Nat) :
    owns mode = true ↔ mode = 2 ∧ subscribed mode = true := by
  simp [owns,subscribed]
  omega

-- The renderer supplies the hit-test result. A press and release over a
-- different cell or a replaced URL must not activate the new destination.
def followLink (enabled selecting moved changed : Bool) : Bool :=
  enabled && !(selecting || moved || changed)

theorem click_only (enabled selecting moved changed : Bool) :
    followLink enabled selecting moved changed = true ↔
      enabled = true ∧ selecting = false ∧ moved = false ∧ changed = false := by
  simp [followLink, and_assoc]

end Coder.Terminal
