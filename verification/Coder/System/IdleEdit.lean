import Coder.System.LifeReplay

/-! Inline goal edit can change from a local save to a paid launch while
an idle writer is unlocked. Check permission before routing, not after
saving the new goal. This only protects the change of effect, not every
change of objective text. The screen supplies its last reviewed status. -/
namespace Coder.System.IdleEdit
open Lifecycle AccountedGoal

@[coder_level 1] def complete (s : Joint) : Bool :=
  s.localState.goal.any (·.status == .complete)

@[coder_level 2] def proposal (s : Joint) (seen : Bool) (text : Text)
    (x : Checks) (cap : Option Nat) : Option Proposal :=
  if complete s && !seen then none else some ⟨cap,.command (.edit (some text)) x⟩

@[coder_level 3] def applyEdit (s : Joint) (seen : Bool) (text : Text)
    (x : Checks) (cap : Option Nat) :=
  match proposal s seen text x cap with
  | none => s
  | some p => advance s p

@[coder_level 3] theorem refusal (s : Joint) (text : Text) (x : Checks) (cap : Option Nat)
    (paid : complete s) :
    proposal s false text x cap = none ∧ applyEdit s false text x cap = s := by
  simp [applyEdit,proposal,paid]

@[coder_level 3] theorem launch (s : Joint) (seen : Bool) (text : Text) (x : Checks)
    (cap : Option Nat) (p : Proposal) (post : proposal s seen text x cap = some p)
    (go : result s p = .started) :
    seen ∧ complete s ∧ allowed s.meter cap ∧ x.persist ∧
    (applyEdit s seen text x cap).meter.bill = s.meter.bill := by
  unfold proposal at post
  split at post
  · contradiction
  rename_i check
  cases post
  simp only [result,authorize,Lifecycle.apply,command,inFlight] at go
  cases goal : s.localState.goal with
  | none => simp [goal] at go; split at go <;> contradiction
  | some g =>
    simp only [goal] at go
    split at go
    · contradiction
    split at go
    · contradiction
    split at go
    · rename_i ended
      have done : complete s := by simp [complete,goal,ended]
      simp [done] at check
      simp only [Lifecycle.launch] at go
      split at go
      · contradiction
      rename_i pass
      split at go
      · contradiction
      split at go
      · contradiction
      rename_i saved
      simp [Checks.pass] at pass
      exact ⟨check,done,pass.2.2,by simpa using saved,by simp [applyEdit,proposal,check,advance,authorize,impact,Lifetime.step]⟩
    · simp [store] at go; split at go <;> contradiction

@[coder_level 3] theorem preserve (i : Nat) (s : Joint) (seen : Bool) (text : Text)
    (x : Checks) (cap : Option Nat) (ok : Valid i s) :
    Valid i (applyEdit s seen text x cap) := by
  unfold applyEdit
  split
  · exact ok
  · apply AccountedGoal.preserve <;> assumption


/-- A draft and the status reviewed at Enter belong to the terminal, not
    to the refreshed book. A failed reclaim posts nothing; the same text
    may be resubmitted without acquiring a new completion observation. -/
@[coder_level 2] structure Pending where
  writer : Joint
  shown : Bool
  draft : Option Text

@[coder_level 2] def reclaim (s : Pending) (held : Bool) (x : Checks) (cap : Option Nat) :
    Option Proposal := do
  guard held
  proposal s.writer s.shown (← s.draft) x cap

@[coder_level 3] def submit (s : Pending) (held : Bool) (x : Checks) (cap : Option Nat) : Pending :=
  match reclaim s held x cap with
  | none => s
  | some p => {s with writer := advance s.writer p, draft := none}

@[coder_level 3] def peer (s : Pending) (ps : List Proposal) : Pending :=
  {s with writer := ps.foldl advance s.writer}

@[coder_level 3] theorem failed (s : Pending) (x : Checks) (cap : Option Nat) :
    reclaim s false x cap = none ∧ submit s false x cap = s := by
  exact ⟨rfl,rfl⟩

@[coder_level 3] theorem resubmitted (s : Pending) (before after : List Proposal)
    (x y : Checks) (a b : Option Nat) (unseen : s.shown = false)
    (ended : complete (peer s (before ++ after)).writer) :
    let missed := submit (peer s before) false x a
    let refreshed := peer missed after
    refreshed = peer s (before ++ after) ∧ refreshed.draft = s.draft ∧
    reclaim refreshed true y b = none ∧ submit refreshed true y b = refreshed := by
  intro missed refreshed
  have eq : refreshed = peer s (before ++ after) := by
    simp [refreshed,missed,(failed _ _ _).2,peer,List.foldl_append]
  have no : reclaim refreshed true y b = none := by
    rw [eq]
    have status : (peer s (before ++ after)).shown = false := unseen
    unfold reclaim
    cases (peer s (before ++ after)).draft <;> simp [guard,status,proposal,ended]
  exact ⟨eq,by rw [eq];rfl,no,by simp [submit,no]⟩

end Coder.System.IdleEdit
