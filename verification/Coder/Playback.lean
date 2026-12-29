import Coder.System.Levels
/- The provider can return a batch. Both implementations journal execution
   serially. An execution slot is distinct from a reusable provider ID. -/
namespace Coder.Playback

@[coder_level 0] def boundaries : List String :=
  ["user", "assistant", "interrupt", "rewind", "finish", "turn_end", "refusal",
   "session", "request_start", "model_call", "recovery"]

@[coder_level 0] structure Call where
  serial : Nat
  id : Option Nat
  tool : Nat

@[coder_level 0] structure Result where
  id : Option Nat
  tool : Option Nat
  output : Nat

@[coder_level 0] inductive Clause | id | name
@[coder_level 0] def clauses : List Clause := [.id, .name]

@[coder_level 0] def Clause.eval (c : Call) (r : Result) : Clause → Bool
  | .id => c.id == r.id
  | .name => r.tool.isNone || r.tool == some c.tool

@[coder_level 0] def Clause.rust : Clause → String
  | .id => "call_id == result_id"
  | .name => "(reported.is_none() || reported == Some(tool))"

@[coder_level 0] def source : String :=
  "//! Serial journal rules checked against Coder.Playback in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "pub(super) fn boundary(kind: &str) -> bool {\n    matches!(\n        kind,\n        " ++
  String.intercalate "\n            | " (boundaries.map fun b => "\"" ++ b ++ "\"") ++
  "\n    )\n}\n\npub(super) fn accepts(\n    call_id: Option<&str>,\n" ++
  "    result_id: Option<&str>,\n    tool: &str,\n    reported: Option<&str>,\n" ++
  ") -> bool {\n    " ++ String.intercalate " && " (clauses.map Clause.rust) ++ "\n}\n"

@[coder_level 1] def accepts (c : Call) (r : Result) : Bool := clauses.all (Clause.eval c r)

@[coder_level 1] theorem compatible (c : Call) (r : Result) :
    accepts c r = true ↔ c.id = r.id ∧ (r.tool = none ∨ r.tool = some c.tool) := by
  simp [accepts, clauses, Clause.eval]

@[coder_level 1] inductive Event
  | start (c : Call)
  | output (r : Result)
  | mark (kind : String)

@[coder_level 1] structure State where
  active : Option Call := none
  paired : List (Nat × Nat) := []

@[coder_level 1] def step (s : State) : Event → State
  | .start c => {s with active := some c}
  | .mark k => if boundaries.contains k then {s with active := none} else s
  | .output r =>
    match s.active with
    | none => s
    | some c => if accepts c r then ⟨none, (c.serial, r.output) :: s.paired⟩ else s

@[coder_level 1] theorem closes (s : State) (kind : String) (h : kind ∈ boundaries) (r : Result) :
    step (step s (.mark kind)) (.output r) = {s with active := none} := by
  simp [step, h]

@[coder_level 1] theorem rejected (s : State) (c : Call) (r : Result)
    (h : c.id ≠ r.id ∨ (r.tool ≠ none ∧ r.tool ≠ some c.tool)) :
    step (step s (.start c)) (.output r) = step s (.start c) := by
  have bad : ¬ accepts c r = true := by rw [compatible]; grind
  simp [step, bad]

@[coder_level 1] theorem latest (s : State) (c d : Call) (r : Result) (h : accepts d r) :
    step (step (step s (.start c)) (.start d)) (.output r) =
      ⟨none, (d.serial, r.output) :: s.paired⟩ := by simp [step, h]

@[coder_level 1] theorem consumed (s : State) (r : Result) :
    step (step s (.output r)) (.output r) = step s (.output r) := by
  cases h : s.active with
  | none => simp [step, h]
  | some c => by_cases ok : accepts c r <;> simp [step, h, ok]

@[coder_level 0] def starts : Event → Nat
  | .start _ => 1
  | _ => 0

@[coder_level 0] def slots (s : State) := s.paired.length + s.active.isSome.toNat

theorem bounded (s : State) (es : List Event) :
    slots (es.foldl step s) ≤ slots s + (es.map starts).sum := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    have inc : slots (step s e) ≤ slots s + starts e := by
      cases e with
      | start c => simp [slots, step, starts]
      | mark k => by_cases h : k ∈ boundaries <;> simp [slots, step, starts, h]
      | output r =>
        cases h : s.active with
        | none => simp [slots, step, starts, h]
        | some c => by_cases ok : accepts c r <;> simp [slots, step, starts, h, ok]
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    specialize ih (step s e)
    omega

-- Project transcript candidates for one prefix onto distinct value labels.
@[coder_level 0] def agree (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | x :: rest => if rest.all (· == x) then some x else none

@[coder_level 1] def restore (needed : Nat) (xs : List Nat) :=
  if needed ≤ xs.length then agree xs else none

@[coder_level 1] theorem sound (n x : Nat) (xs : List Nat) (h : restore n xs = some x) :
    n ≤ xs.length ∧ x ∈ xs ∧ ∀ y ∈ xs, y = x := by
  unfold restore at h
  split at h
  · cases xs with
    | nil => contradiction
    | cons a ys =>
      simp only [agree] at h
      split at h
      · simp_all [List.all_eq_true]; grind
      · contradiction
  · contradiction

@[coder_level 1] theorem conflict (n x y : Nat) (xs : List Nat)
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) : restore n xs = none := by
  cases h : restore n xs with
  | none => rfl
  | some z =>
    have all := (sound n z xs h).2.2
    exact False.elim (hne ((all x hx).trans (all y hy).symm))

@[coder_level 1] theorem missing (n : Nat) (xs : List Nat) (h : xs.length < n) :
    restore n xs = none := by simp [restore, Nat.not_le.mpr h]

-- The implementation only stores the number seen and a possible shared
-- value. Once a nonempty prefix disagrees, no suffix can undo the conflict.
@[coder_level 1] def add (s : Nat × Option Nat) (x : Nat) : Nat × Option Nat :=
  (s.1 + 1, if s.1 = 0 then some x else if s.2 = some x then s.2 else none)

@[coder_level 1] theorem conflict_sticks (n : Nat) (xs : List Nat) :
    (xs.foldl add (n+1, none)).2 = none := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    simpa [add] using ih (n + 1)

@[coder_level 1] theorem fold_common (n x : Nat) (xs : List Nat) :
    (xs.foldl add (n+1, some x)).2 =
      if xs.all (· == x) then some x else none := by
  induction xs generalizing n with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons]
    by_cases h : x = y
    · subst y
      simpa [add] using ih (n + 1)
    · simpa [add, h, Ne.symm h] using conflict_sticks (n + 1) ys

theorem fold_equiv (xs : List Nat) :
    xs.foldl add (0, none) = (xs.length, agree xs) := by
  apply Prod.ext
  · suffices ∀ s, (xs.foldl add s).1 = s.1 + xs.length by simp [this]
    induction xs with
    | nil => simp
    | cons x xs ih => intro s; simp [ih, add]; omega
  · cases xs with
    | nil => rfl
    | cons x xs => exact fold_common 0 x xs
end Coder.Playback
