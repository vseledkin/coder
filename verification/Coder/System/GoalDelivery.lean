import Coder.System.GoalOnce
import Coder.System.GuardedBusy

/-! Connect a real sample and any later admitted busy command. The run guard
is stronger than a revision check; it also excludes same-revision restarts,
reopens and second uses. The user verb and original screen sample must travel
together. We do not infer user intent from a later display publication. -/
namespace Coder.System.Goal
open Lifecycle AccountedGoal

@[coder_level 2] theorem fixed_objective (s : Lifecycle.State) (a : Event Session.Receipt)
    (same : (next decode s a).revision = s.revision) :
    GuardedBusy.target (next decode s a) = GuardedBusy.target s := by
  cases a with
  | command c x =>
    cases c with
    | pause => exact GuardedBusy.pausing s x
    | _ =>
      cases h : s.goal <;>
        simp only [Lifecycle.next,Lifecycle.apply,command,inFlight,h,launch,store] at same ⊢
      all_goals repeat' split at same
      all_goals simp_all [GuardedBusy.target]
      all_goals split <;> simp [h]
  | dispatch ok => exact GuardedBusy.issuing s ok
  | reply r => exact GuardedBusy.settlement s r
  | stop b => exact GuardedBusy.parking s b
  | reopen => exact GuardedBusy.parking s false

variable {i : Nat} {s : Driver} {k : Token}

@[coder_level 3] theorem stable (ok : Bound i s) (xs : List Input)
    (same : (execute s xs).book.localState.revision = s.book.localState.revision) :
    GuardedBusy.target (execute s xs).book.localState = GuardedBusy.target s.book.localState := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    change (execute (step s e) xs).book.localState.revision = _ at same
    have le : s.book.localState.revision ≤ (step s e).book.localState.revision :=
      (history ok [e]).2.2.1.2.1
    have more := (history (preserve ok e) xs).2.2.1.2.1
    have eq : (step s e).book.localState.revision = s.book.localState.revision := by omega
    refine (ih (preserve ok e) (same.trans eq.symm)).trans ?_
    unfold step at eq ⊢
    cases h : route s e with
    | none => rfl
    | some p =>
      rw [h] at eq
      exact fixed_objective s.book.localState (authorize s.book.meter p.1) eq

@[coder_level 2] def sample (s : Driver) : BusyGoal.Sample :=
  ⟨s.book.localState.goal,s.book.localState.revision⟩

@[coder_level 3] theorem delivery (ok : Bound i s) (live : active s.book.localState)
    (captured : s.slot = some k) (xs : List Input) (v : BusyGoal.Verb) (x : Checks)
    (hit : admits (execute s xs) k true) :
    let t := execute s xs
    let d : BusyGoal.Intent := ⟨v,sample s⟩
    let f : BusyGoal.Frame := ⟨t.book,{delayed := some d}⟩
    let u := step t (.delayed k v true x)
    GuardedBusy.agrees d t.book.localState ∧
      (GuardedBusy.route f (.deliver true x)).notice = .owner (result t.book (commandFor v x)) ∧
      (GuardedBusy.step f (.deliver true x)).book = u.book ∧
      (GuardedBusy.step f (.deliver true x)).ui.delayed = none ∧ u.slot = none ∧
      u.book.meter.bill = t.book.meter.bill := by
  intro t d f u
  have held := ok.2 _ captured
  obtain ⟨_,_,_,_,now,effect,gone,_,bill⟩ := accepted (history ok xs).1 true hit v x
  have eq : t.book.localState.revision = s.book.localState.revision :=
    congrArg Token.revision (now.symm.trans held)
  have present : s.book.localState.goal.isSome := by
    cases h : s.book.localState.goal with
    | some => rfl
    | none => simp [active,h] at live
  have same : GuardedBusy.agrees d t.book.localState := by
    simp only [GuardedBusy.agrees,d,sample,t,present]
    rw [stable ok xs eq]
    simp [GuardedBusy.target]
  obtain ⟨seen,book,clear⟩ := GuardedBusy.current f d x rfl rfl same
  exact ⟨same,seen,book.trans effect.symm,clear,gone,bill⟩

end Coder.System.Goal
