import Coder.System.Levels
/- Rows belong either to a provisional provider exchange or to the durable
   transcript. Values need not be unique. Log stores the positions of the
   provisional rows and walks those positions once during rollback. -/
namespace Coder.Transcript

@[coder_level 0] abbrev Row := Nat × Bool

@[coder_level 0] def pending (i : Nat) : List Row → List Nat
  | [] => []
  | (_, true) :: xs => i :: pending (i+1) xs
  | (_, false) :: xs => pending (i+1) xs

@[coder_level 1] def scan (i : Nat) (ps : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if ps.head? == some i then scan (i+1) ps.tail xs
    else x :: scan (i+1) ps xs

@[coder_level 0] def keep (xs : List Row) := (xs.filter fun x => !x.2).map Prod.fst

@[coder_level 0] theorem ahead (xs : List Row) (i : Nat) (p : Nat) (h : p ∈ pending i xs) : i ≤ p := by
  induction xs generalizing i with
  | nil => simp [pending] at h
  | cons x xs ih =>
    obtain ⟨v,b⟩ := x
    cases b <;> simp [pending] at h
    · exact Nat.le_of_succ_le (ih _ h)
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (ih _ h)

@[coder_level 0] theorem sorted (xs : List Row) (i : Nat) : (pending i xs).Pairwise (· < ·) := by
  induction xs generalizing i with
  | nil => simp [pending]
  | cons x xs ih =>
    obtain ⟨v,b⟩ := x
    cases b <;> simp [pending, ih]
    exact fun p h => ahead xs (i+1) p h

@[coder_level 0] def shift (ps : List Nat) := ps.filterMap (fun p => if p == 0 then none else some (p-1))

@[coder_level 0] theorem shift_offset (xs : List Row) (i : Nat) :
    shift (pending (i+1) xs) = pending i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,b⟩ := x
    cases b <;> simp [pending, shift] at *
    all_goals exact ih (i+1)

@[coder_level 0] theorem trim (x : Row) (xs : List Row) :
    shift (pending 0 (x :: xs)) = pending 0 xs := by
  obtain ⟨v,b⟩ := x
  cases b <;> exact shift_offset xs 0

theorem rollback (xs : List Row) (i : Nat) :
    scan i (pending i xs) (xs.map Prod.fst) = keep xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,b⟩ := x
    have h : (pending (i+1) xs).head? ≠ some i := by
      intro eq
      have := ahead xs (i+1) i (List.mem_of_mem_head? eq)
      omega
    cases b <;> simp [pending, scan, h, ih, keep]

@[coder_level 1] theorem commit (xs : List Nat) (i : Nat) : scan i [] xs = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [scan, ih]

-- A running command after xs must still receive its output after deletion.
-- partition_point counts precisely the marked positions before the command.
@[coder_level 0] theorem partition (xs ys : List Row) (i : Nat) :
    xs.length = ((pending i (xs ++ ys)).takeWhile (· < i + xs.length)).length +
      (keep xs).length := by
  induction xs generalizing i with
  | nil =>
    cases h : pending i ys with
    | nil => simp [keep, h]
    | cons p ps =>
      have ge := ahead ys i p (by simp [h])
      simp [keep, h, Nat.not_lt_of_ge ge]
  | cons x xs ih =>
    obtain ⟨v,b⟩ := x
    have h := ih (i+1)
    have eq : i + (xs.length + 1) = i+1 + xs.length := by omega
    have lt : i < i+1 + xs.length := by omega
    cases b <;> simp [pending, keep, eq, lt] at * <;> omega

@[coder_level 0] theorem reindex (xs ys : List Row) (i : Nat) :
    xs.length - ((pending i (xs ++ ys)).takeWhile (· < i + xs.length)).length =
      (keep xs).length := by
  have := partition xs ys i
  omega

end Coder.Transcript
