import Coder.System.Levels
import Coder.Spending
import Coder.Agent

/- In the full-screen editor a completed answer closes its checkpoint.
   Only the messages still pending at that boundary get a new budget.
   Messages delivered before a tool continuation remain in the same turn. -/
namespace Coder.Followup
open Agent

@[coder_level 0] structure Dispatch where
  fresh : Bool := false
  prompts : List (List Nat) := []
  restored : List Nat := []

-- The recorded cost belongs to the session and survives a turn reset.
-- Amounts use one common unit. A missing total cannot authorize a call.
def admit (prior : Turn) (cap spent : Option Nat) : Turn :=
  if Spending.policy cap spent = .allow then prior else { prior with status := .error }

@[coder_level 1] def dispatch (s : Status) (pending : List Nat) : Dispatch :=
  match s with
  | .done => if pending.isEmpty then {} else ⟨true, [pending], []⟩
  | .running => {prompts := pending.map (fun id => [id])}
  | .error | .exhausted => {restored := pending}

@[coder_level 1] theorem order (s : Status) (xs : List Nat) :
    (dispatch s xs).prompts.flatten ++ (dispatch s xs).restored = xs := by
  cases s with
  | running =>
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [dispatch] at ih ⊢; exact ih
  | done => cases xs <;> simp [dispatch]
  | _ => rfl

@[coder_level 1] theorem fresh_iff (s : Status) (xs : List Nat) :
    (dispatch s xs).fresh = true ↔ s = .done ∧ xs ≠ [] := by
  cases s <;> cases xs <;> simp [dispatch]

@[coder_level 1] theorem group (x : Nat) (xs : List Nat) :
    (dispatch .done (x :: xs)).prompts = [x :: xs] := by rfl

@[coder_level 1] theorem stopped (s : Status) (xs : List Nat) (h : s = .error ∨ s = .exhausted) :
    (dispatch s xs).prompts = [] ∧ (dispatch s xs).restored = xs := by
  rcases h with rfl | rfl <;> simp [dispatch]

@[coder_level 3] theorem cost_stop (prior : Turn) (xs : List Nat) (n : Nat) (spent : Option Nat)
    (h : ∀ k ∈ spent, n ≤ k) :
    dispatch (admit prior (some n) spent).status xs = {restored := xs} := by
  cases spent with
  | none => rfl
  | some k =>
    have ge := h k rfl
    simp [admit, Spending.priced, Nat.not_lt_of_ge ge, dispatch]

@[coder_level 3] def resume (limit : Nat) (allow : Bool) (prior : Turn) (pending : List Nat)
    (replies : List Reply) : Turn :=
  let start := if (dispatch prior.status pending).fresh then {} else prior
  replies.foldl (step limit allow) start

theorem fresh_budget (limit : Nat) (allow : Bool) (prior : Turn)
    (pending : List Nat) (replies : List Reply)
    (done : prior.status = .done) (nonempty : pending ≠ []) :
    resume limit allow prior pending replies = run limit allow replies := by
  have h := (fresh_iff prior.status pending).mpr ⟨done, nonempty⟩
  simp [resume, h, run]

theorem unfinished_budget (limit : Nat) (allow : Bool) (before after_ : List Reply)
    (pending : List Nat) (h : (run limit allow before).status ≠ .done) :
    resume limit allow (run limit allow before) pending after_ =
      run limit allow (before ++ after_) := by
  have same : (dispatch (run limit allow before).status pending).fresh ≠ true :=
    fun eq => h ((fresh_iff _ _).mp eq).1
  rw [resume, ite_eq_right same]
  simp only [run, List.foldl_append]

@[coder_level 3] theorem bounded (limit : Nat) (allow : Bool) (before after_ : List Reply) (pending : List Nat) :
    Valid limit allow (resume limit allow (run limit allow before) pending after_) := by
  by_cases done : (run limit allow before).status = .done
  · by_cases nonempty : pending ≠ []
    · rw [fresh_budget _ _ _ _ _ done nonempty]
      exact valid_history _ _ _
    · have eq : pending = [] := by simp_all
      rw [eq]
      simp only [resume, done, dispatch, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true]
      rw [terminal_stable _ _ _ (by simp [done])]
      exact valid_history _ _ _
  · rw [unfinished_budget _ _ _ _ _ done]
    exact valid_history _ _ _

end Coder.Followup
