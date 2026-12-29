import Coder.System.Levels
/- Deduplication of imported snapshots. The input is already decoded and
   grouped by rollout or message/request ID. none denotes incomplete counts. -/
namespace Coder.Imports

@[coder_level 0] structure Counters where
  input : Nat
  read : Nat
  write : Nat
  output : Nat
  deriving DecidableEq

-- Interpret the same two decisions as Boolean operations and as Rust expressions.
@[coder_level 0] def repeatRule {α : Type} (both : α → α → α) (known same : α) := both known same
@[coder_level 0] def replaceRule {α : Type} (either : α → α → α) (neg : α → α) (old new : α) :=
  either (neg old) new

@[coder_level 1] def repeated (prev now : Option Counters) : Bool :=
  repeatRule (· && ·) prev.isSome (decide (prev = now))

@[coder_level 1] def revise (prev now : Option Counters) : Option Counters :=
  if replaceRule (· || ·) (!·) prev.isSome now.isSome then now else prev

@[coder_level 1] theorem duplicate_iff (a b : Option Counters) :
    repeated a b = true ↔ ∃ c, a = some c ∧ b = some c := by
  cases a <;> cases b <;> simp [repeated, repeatRule, eq_comm]

@[coder_level 1] theorem latest (a : Option Counters) (c : Counters) : revise a (some c) = some c := by
  simp [revise, replaceRule]

theorem last_complete (xs : List (Option Counters)) (start : Option Counters) :
    xs.foldl revise start = ((xs.filterMap id).getLast?).or start := by
  induction xs generalizing start with
  | nil => simp
  | cons head tail ih =>
    cases head with
    | none => simp [ih, show revise start none = start by cases start <;> rfl]
    | some c =>
      simp only [List.foldl_cons, latest, ih]
      cases h : tail.filterMap id <;> simp [h, List.getLast?_cons]

@[coder_level 1] structure State where
  last : Option Counters := none
  calls : Nat := 0
  input : Nat := 0
  output : Nat := 0

-- The additive calculation applies to validated, nondecreasing counters.
@[coder_level 1] def step (s : State) (c : Counters) : State :=
  if repeated s.last (some c) then s else
    let old := s.last.getD ⟨0,0,0,0⟩
    ⟨some c, s.calls + 1, s.input + (c.input - old.input), s.output + (c.output - old.output)⟩

@[coder_level 1] theorem idempotent (s : State) (c : Counters) : step (step s c) c = step s c := by
  unfold step
  split
  · simp
  · simp [repeated, repeatRule]

@[coder_level 1] theorem conserved (s : State) (c : Counters)
    (hi : s.input = (s.last.getD ⟨0,0,0,0⟩).input)
    (ho : s.output = (s.last.getD ⟨0,0,0,0⟩).output)
    (i : s.input ≤ c.input) (o : s.output ≤ c.output) :
    (step s c).input = c.input ∧ (step s c).output = c.output := by
  unfold step
  split
  · rename_i h
    obtain ⟨v, hv, hc⟩ := (duplicate_iff ..).mp h
    cases hc
    simp_all
  · simp
    omega

-- Each fixture uses one session with no price for its model.
@[coder_level 0] private def row (calls input output : Nat) := [calls, input, output, calls, 1]

def runs : List (List Nat) :=
  let a : Counters := ⟨20,3,2,1⟩
  let b : Counters := ⟨30,5,4,3⟩
  let first := [a,a].foldl step {}
  let second := [a,b,b,{b with output := 4}].foldl step {last := first.last}
  let messages := [[some a, some {a with output := 7}, some {a with output := 7}, none],
                   [none, some (⟨4,0,0,2⟩ : Counters)]]
  let saved := messages.filterMap fun events => events.foldl revise none
  [row first.calls first.input first.output, row second.calls second.input second.output,
   row saved.length (saved.map Counters.input).sum (saved.map Counters.output).sum]

@[coder_level 0] def source := r#"//! Decide when imported usage observations describe the same charge.

// Rust guideline compliant 2026-08-12

/// Missing counters cannot establish equality. Count the first explicit zero.
pub(super) fn repeated(previous: Option<[u64; 4]>, current: Option<[u64; 4]>) -> bool {
    "# ++ repeatRule (fun x y => x ++ " && " ++ y) "previous.is_some()" "previous == current" ++ r#"
}

/// For one message ID and request ID, keep the latest complete observation.
pub(super) fn replace(previous_complete: bool, current_complete: bool) -> bool {
    "# ++ replaceRule (fun x y => x ++ " || " ++ y) ("!" ++ ·) "previous_complete" "current_complete" ++ r#"
}
"#

end Coder.Imports
