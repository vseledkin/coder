import Coder.System.Levels
/- Successive requests retain a common prefix of item hashes. The remaining
   items follow that prefix verbatim, even when a transcript shrinks. -/
namespace Coder.TraceDelta

-- The available multiplicities come from the opposite side of the edit.
def unmatched (available : Nat → Nat) : List Nat → List Nat
  | [] => []
  | key :: tail =>
    if available key = 0 then key :: unmatched available tail
    else unmatched (fun k => if k = key then available k - 1 else available k) tail

theorem unmatched_count (available : Nat → Nat) (keys : List Nat) (k : Nat) :
    (unmatched available keys).count k = keys.count k - available k := by
  induction keys generalizing available with
  | nil => simp [unmatched]
  | cons x xs ih =>
    rw [unmatched]
    by_cases eq : k = x
    · subst x
      split <;> simp [ih] <;> omega
    · split <;> simp [eq, Ne.symm eq, ih]

def missing (a b : List Nat) := unmatched (fun k => b.count k) a

theorem edit_balance (before after : List Nat) (k : Nat) :
    before.count k + (missing after before).count k =
      after.count k + (missing before after).count k := by
  simp only [missing, unmatched_count]
  omega

def edits : List (List Nat) :=
  let before := [1,1,2]
  let after := [1,2,2]
  [missing before after, missing after before, after]

variable {α : Type} [DecidableEq α]

def common : List α → List α → Nat
  | a :: xs, b :: ys => if a = b then common xs ys + 1 else 0
  | _, _ => 0

theorem same_prefix (before after : List α) :
    before.take (common before after) = after.take (common before after) := by
  induction before generalizing after with
  | nil => cases after <;> rfl
  | cons x xs ih =>
    cases after with
    | nil => rfl
    | cons y ys => by_cases h : x = y <;> simp [common, h, ih]

theorem bounded (before after : List α) :
    common before after ≤ before.length ∧ common before after ≤ after.length := by
  induction before generalizing after with
  | nil => cases after <;> simp [common]
  | cons x xs ih =>
    cases after with
    | nil => simp [common]
    | cons y ys => by_cases h : x = y <;> simp [common, h, ih ys]

theorem retry (before : List α) : common before before = before.length := by
  induction before <;> simp_all [common]

def added (before after : List α) := after.drop (common before after)

theorem exact_replay (before after : List α) :
    before.take (common before after) ++ added before after = after := by
  rw [same_prefix, added, List.take_append_drop]

theorem no_duplicates_on_retry (before : List α) : added before before = [] := by
  simp [added, retry]

structure Delta where
  previous : Nat
  len : Nat
  n : Nat
  keep : Nat
  added : Nat
  items : Nat

inductive Check | newer | prefixFits | length
def checks := [Check.newer, .prefixFits, .length]

def Check.test (d : Delta) : Check → Bool
  | .newer => d.n > d.previous
  | .prefixFits => d.keep ≤ d.len
  | .length => d.keep + d.added == d.items

@[coder_level 1] def valid (d : Delta) := checks.all (Check.test d)

@[coder_level 1] theorem valid_iff (d : Delta) : valid d = true ↔
    d.previous < d.n ∧ d.keep ≤ d.len ∧ d.keep + d.added = d.items := by
  simp [valid, checks, Check.test]

def encode (previous : Nat) (before after : List α) : Delta :=
  ⟨previous, before.length, previous+1, common before after, (added before after).length, after.length⟩

@[coder_level 1] theorem accepted (previous : Nat) (before after : List α) :
    valid (encode previous before after) = true := by
  obtain ⟨h, k⟩ := bounded before after
  simp only [valid_iff, encode, added, List.length_drop]
  omega

omit [DecidableEq α] in
theorem verified_size (old suffix : List α) (previous n keep items : Nat)
    (h : valid ⟨previous, old.length, n, keep, suffix.length, items⟩ = true) :
    (old.take keep ++ suffix).length = items := by
  obtain ⟨_, bound, size⟩ := (valid_iff _).mp h
  simp [List.length_take, Nat.min_eq_left bound, size]

-- One input followed by its response and a new prompt. The three crash
-- positions must give exactly the same two request records.
def resume : List (List Nat) :=
  let first := [1]
  let second := [1,2,3]
  [0,1,2].flatMap fun crash =>
    [encode 0 [] first, encode 1 first second].map fun d =>
      [crash, d.n, d.keep, d.added, d.items]

def Check.rust : Check → String
  | .newer => "n > previous"
  | .prefixFits => "keep <= len"
  | .length => "keep.checked_add(added) == Some(items)"

def source :=
  r#"//! Prefix compression for adjacent call trace requests.

// Rust guideline compliant 2026-08-12

pub(super) fn common<T: PartialEq>(before: &[T], after: &[T]) -> usize {
    before.iter().zip(after).take_while(|(a, b)| a == b).count()
}

pub(super) fn valid(
    previous: u64,
    len: usize,
    n: u64,
    keep: usize,
    added: usize,
    items: usize,
) -> bool {
"# ++ "    " ++ String.intercalate " && " (checks.map Check.rust) ++ "\n}\n"

end Coder.TraceDelta
