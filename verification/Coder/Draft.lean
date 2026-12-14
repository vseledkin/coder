/- One submitted draft with resolved attachments. Numbers distinguish
   captured objects and text chunks, including literal marker-like text. -/
namespace Coder.Draft

inductive Part | text (id : Nat) | file (id : Nat) | clipboard (id : Nat) | output (id : Nat)
  deriving DecidableEq

def image : Part → Bool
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
def expand (payload : Nat → Nat) : Part → Part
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

def path : Part → Option Nat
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

def restore (s : State) := s.outbound ++ s.queued ++ s.draft

theorem queue_text_only (busy : Bool) (xs : List Part) :
    (enter busy xs).queued.any image = false := by
  cases busy <;> cases h : xs.any image <;> simp [enter, h]

theorem restore_exact (busy : Bool) (xs : List Part) : restore (enter busy xs) = xs := by
  cases busy <;> cases h : xs.any image <;> simp [restore, enter, h]

-- Repeated attempts that never reach the provider preserve the draft.
theorem retries (attempts : List Bool) (xs : List Part) :
    attempts.foldl (fun d busy => restore (enter busy d)) xs = xs := by
  induction attempts with
  | nil => rfl
  | cons busy rest ih => rw [List.foldl_cons, restore_exact, ih]

-- Positions count backwards from the current draft. Recall rows are
-- submitted inputs, distinct from an explicitly cleared, recoverable draft.
structure HistoryView where
  visible : List Part
  parked : Option (List Part) := none

def original (s : HistoryView) := s.parked.getD s.visible

def browse (s : HistoryView) : Option (List Part) → HistoryView
  | none => ⟨original s, none⟩
  | some row => ⟨historyText row, some (original s)⟩

theorem row_isolated (s : HistoryView) (row : List Part) (id : Nat) :
    Part.clipboard id ∉ (browse s (some row)).visible := no_clipboard row id

theorem navigation_preserves (s : HistoryView) (moves : List (Option (List Part))) :
    original (moves.foldl browse s) = original s := by
  induction moves generalizing s with
  | nil => rfl
  | cons move rest ih =>
    rw [List.foldl_cons, ih]
    cases move <;> rfl

theorem return_to_draft (xs : List Part) (moves : List (Option (List Part))) :
    (browse (moves.foldl browse {visible := xs}) none).visible = xs :=
  navigation_preserves {visible := xs} moves

end Coder.Draft
