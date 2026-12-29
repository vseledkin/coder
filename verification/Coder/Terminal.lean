import Coder.System.Levels
import Coder.ProviderCache

/- Model the boundary between terminal replies and input events. The
   recognizer supplies the prefix length and the frame classification. -/
namespace Coder.Terminal

@[coder_level 0] inductive Test | boundary | timeout | invalid | paused

@[coder_level 0] structure Fragment where
  recognized : Nat
  paused : Option Nat
  boundary : Bool
  timeout : Bool
  invalid : Bool

@[coder_level 0] def Test.eval (f : Fragment) : Test → Bool
  | .boundary => f.boundary
  | .timeout => f.timeout
  | .invalid => f.invalid
  | .paused => f.paused.isSome

@[coder_level 0] def Test.rust : Test → String
  | .boundary => "boundary"
  | .timeout => "timeout"
  | .invalid => "invalid"
  | .paused => "paused.is_some()"

@[coder_level 1] def rules : List (List Test) := [[.boundary], [.timeout, .invalid, .paused]]

@[coder_level 1] def cut (f : Fragment) : Option Nat :=
  if rules.any (fun r => r.all (Test.eval f)) then
    some (min f.recognized (f.paused.getD f.recognized))
  else none

@[coder_level 0] def source : String :=
  "//! Unfinished appearance reports checked against Coder.Terminal in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\npub(super) fn cut(\n" ++
  "    recognized: usize,\n    paused: Option<usize>,\n    boundary: bool,\n" ++
  "    timeout: bool,\n    invalid: bool,\n) -> Option<usize> {\n    if " ++
  String.intercalate " || " (rules.map fun r => String.intercalate " && " (r.map Test.rust)) ++
  " {\n        Some(recognized.min(paused.unwrap_or(recognized)))\n" ++
  "    } else {\n        None\n    }\n}\n"

@[coder_level 1] theorem wait_valid (n : Nat) (gap : Option Nat) (t : Bool) :
    cut ⟨n, gap, false, t, false⟩ = none := by simp [cut, rules, Test.eval]

@[coder_level 0] theorem bounded (f : Fragment) (n : Nat) (h : cut f = some n) :
    n ≤ f.recognized ∧ ∀ p, f.paused = some p → n ≤ p := by
  unfold cut at h
  split at h
  · cases h
    exact ⟨Nat.min_le_left .., fun p hp => by rw [hp]; exact Nat.min_le_right .. ⟩
  · contradiction

-- The prefix can include part of the draft, e.g. a word starting with
-- hexadecimal digits. A known pause protects that part too.
@[coder_level 1] theorem no_loss (report draft : List Nat) (extra : Nat) (boundary : Bool) :
    ((cut ⟨report.length + extra, some report.length, boundary, true, true⟩).map
      (fun n => (report ++ draft).drop n)) = some draft := by
  cases boundary <;> simp [cut, rules, Test.eval, Nat.min_eq_right]

@[coder_level 1] theorem control_boundary (report draft : List Nat) :
    ((cut ⟨report.length, none, true, false, false⟩).map
      (fun n => (report ++ draft).drop n)) = some draft := by
  simp [cut, rules, Test.eval]

-- Complete replies stay separate from keys even if a delay falls
-- between any two reads. A bracketed paste is a single literal event.
@[coder_level 0] inductive Event
  | keys (bytes : List Nat)
  | paste (bytes : List Nat)
  | reply (value : Nat)

@[coder_level 0] def keys : Event → List Nat
  | .keys data => data
  | _ => []

@[coder_level 0] def pasted : Event → List (List Nat)
  | .paste data => [data]
  | _ => []

@[coder_level 0] def reports : Event → List Nat
  | .reply value => [value]
  | _ => []

@[coder_level 0] theorem report_isolation (xs ys : List Event) (r : Nat) :
    (xs ++ .reply r :: ys).flatMap keys = (xs ++ ys).flatMap keys ∧
    (xs ++ .reply r :: ys).flatMap pasted = (xs ++ ys).flatMap pasted := by
  simp [keys,pasted]

@[coder_level 0] theorem paste_isolation (xs ys : List Event) (p : List Nat) :
    (xs ++ .paste p :: ys).flatMap keys = (xs ++ ys).flatMap keys ∧
    (xs ++ .paste p :: ys).flatMap reports = (xs ++ ys).flatMap reports ∧
    (xs ++ .paste p :: ys).flatMap pasted = xs.flatMap pasted ++ [p] ++ ys.flatMap pasted := by
  simp [keys, reports, pasted]

@[coder_level 0] def afterSplit (wire draft : List Nat) (i : Nat) :=
  ((wire.take i ++ wire.drop i) ++ draft).drop wire.length

@[coder_level 0] theorem split (wire draft : List Nat) (i : Nat) : afterSplit wire draft i = draft := by
  simp [afterSplit]

@[coder_level 0] inductive Theme | dark | light | auto

@[coder_level 1] def startupTheme (saved : Option Theme) (lightBackground : Bool) : Bool × Bool :=
  match saved.getD .dark with
  | .dark => (false, false)
  | .light => (true, false)
  | .auto => (lightBackground, true)

example (lightBackground : Bool) : startupTheme none lightBackground = (false, false) := rfl

@[coder_level 1] def learn (old : Option Nat) (mode : Nat) := old.orElse fun _ => some mode
@[coder_level 0] def subscribed (mode : Nat) := decide (1 ≤ mode ∧ mode ≤ 3)
@[coder_level 0] def owns (mode : Nat) := mode == 2

@[coder_level 1] theorem original (mode : Nat) (later : List Nat) :
    (mode :: later).foldl learn none = some mode := by
  change later.foldl learn (some mode) = _
  induction later with
  | nil => rfl
  | cons _ _ ih => exact ih

@[coder_level 0] theorem restore_only_owned (mode : Nat) :
    owns mode = true ↔ mode = 2 ∧ subscribed mode = true := by
  simp [owns,subscribed]
  omega

-- The renderer supplies the hit-test result. A press and release over a
-- different cell or a replaced URL must not activate the new destination.
@[coder_level 1] def followLink (enabled selecting moved changed : Bool) : Bool :=
  enabled && !(selecting || moved || changed)

@[coder_level 1] theorem click_only (enabled selecting moved changed : Bool) :
    followLink enabled selecting moved changed = true ↔
      enabled = true ∧ selecting = false ∧ moved = false ∧ changed = false := by
  simp [followLink, and_assoc]

-- A busy screen keeps one history row, then fits the connector or
-- command and its preview above the status. `below` includes both rules.
@[coder_level 0] def activityLayout (height below details : Nat) : Nat × Nat :=
  let shown := min details (height - below - 2)
  let history := height - below - shown - 1
  (history, history + shown)

@[coder_level 0] theorem status_anchored (height below details : Nat) (room : below + 2 ≤ height) :
    let (history, status) := activityLayout height below details
    1 ≤ history ∧ status + 1 + below = height := by
  simp only [activityLayout]
  omega

-- Single-line input, two rules and a footer. Idle tool slot, command,
-- command with four preview rows, then back to thinking.
@[coder_level 0] def activityRows := [6,8,12,24].flatMap fun h =>
  [1,1,5,1].map fun details =>
    let (history, status) := activityLayout h 4 details
    [h, history, status]

-- Times are milliseconds from the start of each distinct activity. An
-- observed completion wins over a deadline in the same poll.
@[coder_level 1] def transient (duration elapsed : Nat) : Bool :=
  decide (200 ≤ elapsed ∧ elapsed < duration)

@[coder_level 1] theorem short_hidden (duration elapsed : Nat) (short : duration ≤ 200) :
    transient duration elapsed = false := by
  simp [transient]; omega

@[coder_level 1] theorem reveal_only_live (duration elapsed : Nat) :
    transient duration elapsed = true ↔ 200 ≤ elapsed ∧ elapsed < duration := by
  simp [transient]

-- The final column records the first poll requiring an extra paint.
@[coder_level 1] def polls (duration : Nat) (times : List Nat) (previous := false) : List (List Nat) :=
  match times with
  | [] => []
  | t :: rest =>
    let shown := transient duration t
    [t, shown.toNat, (shown && !previous).toNat] :: polls duration rest shown

@[coder_level 1] def activityDelay := [false, true].flatMap fun _expanded =>
  polls 900 [0,199,200] ++ polls 199 [0,199,200,201] ++ polls 201 [0,199,200,201]

-- A frame identity includes the cells and the visible cursor position.
-- A fresh or invalidated display has no previous frame.
@[coder_level 0] abbrev Display := Nat × Option Nat

@[coder_level 0] def writeNeeded (prev : Option Display) (next : Display) := decide (prev ≠ some next)

@[coder_level 0] theorem skip_iff_unchanged (prev : Option Display) (next : Display) :
    writeNeeded prev next = false ↔ prev = some next := by simp [writeNeeded]

@[coder_level 1] structure Totals where
  requested : Nat := 0
  written : Nat := 0
  cells : Nat := 0
  micros : Nat := 0

@[coder_level 1] def record (s : Totals) (write : Bool) (cells micros : Nat) : Totals :=
  ⟨s.requested + 1, s.written + write.toNat, s.cells + cells, s.micros + micros⟩

@[coder_level 1] theorem counts_bounded (s : Totals) (ok : s.written ≤ s.requested)
    (write : Bool) (cells micros : Nat) :
    let t := record s write cells micros
    t.written ≤ t.requested := by
  cases write <;> simp [record] <;> omega

@[coder_level 1] theorem skipped_cost (s : Totals) (micros : Nat) :
    record s false 0 micros = { s with requested := s.requested + 1, micros := s.micros + micros } := by
  simp [record]

-- The backend fixture changes one ASCII cell or only the cursor. Charge a
-- deterministic three microseconds per draw, even if no output was needed.
def writes (prev : Option Display) (s : Totals) : List Display → List (List Nat)
  | [] => []
  | next :: rest =>
    let write := writeNeeded prev next
    let cells := if prev.map Prod.fst = some next.1 then 0 else 1
    let t := record s write cells 3
    [write.toNat, t.requested, t.written, t.cells, t.micros] :: writes (some next) t rest

def frameWrites := writes none {} [(1, some 1), (1, some 1), (1, some 0), (2, some 0),
  (2, none), (2, none), (3, none), (3, some 0)]

/- Use the output PTY when its size can be queried, even if the process
   inherited another controlling terminal. Otherwise keep the backend fallback. -/
@[coder_level 0] abbrev Geometry := Nat × Nat

@[coder_level 1] def window (output fallback : Option Geometry) := output.orElse fun _ => fallback

@[coder_level 1] theorem stdout_priority (pty : Geometry) (fallback : Option Geometry) :
    window (some pty) fallback = some pty := by rfl

@[coder_level 1] theorem window_fallback (fallback : Option Geometry) :
    window none fallback = fallback := by rfl

@[coder_level 1] theorem follows_resize (sizes : List Geometry) (fallback : Option Geometry) :
    sizes.map (fun size => window (some size) fallback) = sizes.map some := by
  simp [stdout_priority]

-- In a settled welcome frame, the footer occupies the last row and the
-- horizontal input rule spans the full width. Rows are one-based here.
@[coder_level 1] def ptyGeometry : List (List Nat) :=
  [(22, 98), (26, 110)].map fun (rows, cols) =>
    let frame := window (some (rows, cols)) (some (24, 80))
    [rows, cols] ++ frame.toList.flatMap fun (footer, width) => [footer, width]

end Coder.Terminal
