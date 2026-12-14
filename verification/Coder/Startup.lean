/- The standalone runner must take the lock before it attempts to load
   metadata. A failed load can write a diagnostic, never a new transcript. -/
namespace Coder.Startup

inductive Result | accepted | invalid | busy
  deriving DecidableEq

def openTask (busy valid : Bool) : Result :=
  if busy then .busy else if valid then .accepted else .invalid

structure Disk (α : Type) where
  data : α
  diagnostic : Bool

-- The caller supplies the saved contents and the proposed next state.
def commit (d : Disk α) (next : α) : Result → Disk α
  | .busy => d
  | .invalid => {d with diagnostic := true}
  | .accepted => {d with data := next}

theorem busy_untouched (d : Disk α) (next : α) (valid : Bool) :
    commit d next (openTask true valid) = d := rfl

theorem diagnostic_only (d : Disk α) (next : α) :
    commit d next (openTask false false) = {d with diagnostic := true} := rfl

theorem failed_attempts_preserve (d : Disk α) (attempts : List (Result × α))
    (h : ∀ a ∈ attempts, a.1 ≠ .accepted) :
    (attempts.foldl (fun old a => commit old a.2 a.1) d).data = d.data := by
  induction attempts generalizing d with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by intro b hb; exact h b (by simp [hb]))]
    have denied := h a (by simp)
    cases e : a.1 <;> simp_all [commit]

end Coder.Startup
