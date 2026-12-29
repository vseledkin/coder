import Coder.System.Levels
/- One submitted draft with resolved attachments. Numbers distinguish
   captured objects and text chunks, including literal marker-like text. -/
namespace Coder.Draft

@[coder_level 0] inductive Part | text (id : Nat) | file (id : Nat) | clipboard (id : Nat) | output (id : Nat)
  deriving DecidableEq

@[coder_level 0] def image : Part → Bool
  | .text _ | .output _ => false
  | _ => true

def reusable : Part → Bool
  | .clipboard _ | .output _ => false
  | _ => true

def historyText (xs : List Part) := xs.filter reusable

theorem no_clipboard (xs : List Part) (n : Nat) : Part.clipboard n ∉ historyText xs := by
  simp [historyText, reusable]

theorem no_output (xs : List Part) (n : Nat) : Part.output n ∉ historyText xs := by
  simp [historyText, reusable]

-- A recovered command is opaque to attachment selection. Expansion can
-- supply any text, including strings that would otherwise name an image.
@[coder_level 0] def expand (payload : Nat → Nat) : Part → Part
  | .output n => .text (payload n)
  | p => p

theorem output_inert (xs : List Part) (payload : Nat → Nat) :
    (xs.map (expand payload)).filter image = xs.filter image := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases p <;> simp [expand, List.filter_cons, image, ih]

theorem restored_selection (xs ys : List Part) (n : Nat) :
    (xs ++ .output n :: ys).filter image = (xs ++ ys).filter image ∧
    historyText (xs ++ .output n :: ys) = historyText (xs ++ ys) := by
  simp [historyText, List.filter_append, image, reusable]

theorem recall_stable (xs : List Part) : historyText (historyText xs) = historyText xs := by
  simp [historyText, List.filter_filter]

@[coder_level 0] def path : Part → Option Nat
  | .file id => some id
  | _ => none

theorem paths_in_order (xs : List Part) :
    (historyText xs).filterMap path = xs.filterMap path := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    unfold historyText at *
    cases p <;> simp only [List.filter_cons, reusable, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, path, ih]

structure State where
  draft : List Part := []
  queued : List Part := []
  outbound : List Part := []

def enter (busy : Bool) (xs : List Part) : State :=
  if busy then
    if xs.any image then {draft := xs} else {queued := xs}
  else {outbound := xs}

@[coder_level 0] def restore (s : State) := s.outbound ++ s.queued ++ s.draft

theorem queue_text_only (busy : Bool) (xs : List Part) :
    (enter busy xs).queued.any image = false := by
  cases busy <;> cases h : xs.any image <;> simp [enter, h]

theorem restore_exact (busy : Bool) (xs : List Part) : restore (enter busy xs) = xs := by
  cases busy <;> cases h : xs.any image <;> simp [restore, enter, h]

-- Repeated attempts that never reach the provider preserve the draft.
@[coder_level 2] theorem retries (attempts : List Bool) (xs : List Part) :
    attempts.foldl (fun d busy => restore (enter busy d)) xs = xs := by
  induction attempts with
  | nil => rfl
  | cons busy rest ih => rw [List.foldl_cons, restore_exact, ih]

-- Positions count backwards from the current draft. Recall rows are
-- submitted inputs, distinct from an explicitly cleared, recoverable draft.
structure HistoryView where
  visible : List Part
  parked : Option (List Part) := none

@[coder_level 0] def original (s : HistoryView) := s.parked.getD s.visible

def browse (s : HistoryView) : Option (List Part) → HistoryView
  | none => ⟨original s, none⟩
  | some row => ⟨historyText row, some (original s)⟩

theorem row_isolated (s : HistoryView) (row : List Part) (id : Nat) :
    Part.clipboard id ∉ (browse s (some row)).visible := no_clipboard row id

@[coder_level 2] theorem navigation_preserves (s : HistoryView) (moves : List (Option (List Part))) :
    original (moves.foldl browse s) = original s := by
  induction moves generalizing s with
  | nil => rfl
  | cons move rest ih =>
    rw [List.foldl_cons, ih]
    cases move <;> rfl

@[coder_level 2] theorem return_to_draft (xs : List Part) (moves : List (Option (List Part))) :
    (browse (moves.foldl browse {visible := xs}) none).visible = xs :=
  navigation_preserves {visible := xs} moves

-- Start after the previous file number and skip any visible markers.
-- The search bound is chosen beyond the largest reserved number.
@[coder_level 0] def fresh (reserved : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => start
  | k + 1 => if reserved start then fresh reserved (start + 1) k else start

@[coder_level 0] theorem first_free (reserved : Nat → Bool) (start fuel : Nat)
    (enough : reserved (start + fuel) = false) :
    start ≤ fresh reserved start fuel ∧ reserved (fresh reserved start fuel) = false ∧
    ∀ i, start ≤ i → i < fresh reserved start fuel → reserved i = true := by
  induction fuel generalizing start with
  | zero => exact ⟨Nat.le_refl _, enough, fun _ lo hi => False.elim (Nat.not_lt_of_le lo hi)⟩
  | succ k ih =>
    cases h : reserved start with
    | false => simp [fresh, h]; intro i lo hi; omega
    | true =>
      simp only [fresh, h, ↓reduceIte]
      have step := ih (start + 1) (by rw [show start + 1 + k = start + (k + 1) by omega]; exact enough)
      refine ⟨by omega, step.2.1, ?_⟩
      intro i lo hi
      by_cases eq : i = start
      · exact eq.symm ▸ h
      · exact step.2.2 i (by omega) hi

-- Under 1 KiB show exact bytes. KB labels truncate, MB labels round
-- to the nearest tenth, choosing the even digit on a tie.
@[coder_level 0] def tenths (n : Nat) :=
  let q := n * 10 / 1048576
  let r := n * 10 % 1048576
  if 524288 < r ∨ (r = 524288 ∧ q % 2 = 1) then q + 1 else q

@[coder_level 0] theorem nearest (n : Nat) :
    tenths n * 1048576 ≤ 10 * n + 524288 ∧
    10 * n ≤ tenths n * 1048576 + 524288 ∧
    (10 * n % 1048576 = 524288 → tenths n % 2 = 0) := by
  unfold tenths
  dsimp
  rw [Nat.mul_comm 10 n]
  have total := Nat.mod_add_div (n * 10) 1048576
  have small := Nat.mod_lt (n * 10) (by decide : 0 < 1048576)
  generalize n * 10 % 1048576 = r at *
  generalize n * 10 / 1048576 = q at *
  generalize n * 10 = b at *
  split <;> omega

@[coder_level 0] def label (n : Nat) : String :=
  if n < 1024 then toString n ++ " bytes"
  else if n < 1048576 then toString (n / 1024) ++ " KB"
  else toString (tenths n / 10) ++ "." ++ toString (tenths n % 10) ++ " MB"

@[coder_level 0] theorem bytes_exact (n : Nat) (small : n < 1024) :
    label n = toString n ++ " bytes" := by simp [label, small]

@[coder_level 0] theorem kilobytes (n : Nat) (lo : 1024 ≤ n) (hi : n < 1048576) :
    label n = toString (n / 1024) ++ " KB" ∧
    (n / 1024) * 1024 ≤ n ∧ n < (n / 1024 + 1) * 1024 := by
  exact ⟨by simp [label, Nat.not_lt.mpr lo, hi], by omega⟩

end Coder.Draft
