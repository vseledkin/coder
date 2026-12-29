import Coder.System.ReturnDisplay

/-! Explicit non-fork reopen of a clean, already reconciled native chat.
`Session::open_locked` emits a session record; a refresh does not. Model
only successful local storage here. No pending recovery or concurrent edits. -/
namespace Coder.System.ReturnJournal
open ReturnDisplay

@[coder_level 0] inductive Record where
  | line (entry : Entry)
  | resumed (chat : Nat)
  deriving DecidableEq

@[coder_level 1] structure Saved where
  chat : Nat
  items : List Nat
  journal : List Record
  deriving DecidableEq

@[coder_level 1] def lines (s : Saved) : List Entry := s.journal.filterMap fun
  | .line e => some e
  | .resumed _ => none

@[coder_level 2] def reopen (s : Saved) : Saved :=
  {s with journal := s.journal ++ [.resumed s.chat]}

@[coder_level 2] def repeatOpen (s : Saved) : Nat → Saved
  | 0 => s
  | n+1 => reopen (repeatOpen s n)

@[coder_level 2] theorem suffix (s : Saved) (n : Nat) :
    let t := repeatOpen s n
    t.chat = s.chat ∧ t.items = s.items ∧ lines t = lines s ∧
    t.journal = s.journal ++ List.replicate n (.resumed s.chat) := by
  induction n with
  | zero => simp [repeatOpen]
  | succ n ih =>
    obtain ⟨id,items,log,h⟩ := ih
    refine ⟨id,items,?_,?_⟩
    · rw [← log]; simp [repeatOpen,reopen,lines]
    · simp only [repeatOpen,reopen,id,h,List.append_assoc]
      rw [List.replicate_succ']

@[coder_level 3] theorem stable (s : Saved) (n : Nat) (cmd : Option Discovery.Row) :
    let t := repeatOpen s (n+1)
    restore (some (lines t)) ⟨t.items,cmd⟩ = restore (some (lines s)) ⟨s.items,cmd⟩ ∧
    t.journal ≠ s.journal ∧ t.journal.length = s.journal.length + (n+1) := by
  intro t
  obtain ⟨_,items,log,h⟩ := suffix s (n+1)
  have count : t.journal.length = s.journal.length + (n+1) := by
    simp [t,h]
  exact ⟨by simp [t,items,log],fun eq => by rw [eq] at count; omega,count⟩

-- Neither equal counts nor equal text establishes the correct owner.
@[coder_level 2] theorem foreign :
    let s : Saved := ⟨1,[20,21,22],[.line (.assistant 23)]⟩
    let wrong := {s with journal := s.journal ++ [.resumed 2]}
    lines wrong = lines (reopen s) ∧ wrong.journal.length = (reopen s).journal.length ∧
    wrong ≠ reopen s := by decide

end Coder.System.ReturnJournal
