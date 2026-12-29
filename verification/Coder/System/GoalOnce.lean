import Coder.System.GoalAuthority

/-! Any number of delayed copies can be presented. Admission consumes the
slot before the local command, even on a failed metadata write. Lock failure
only drops this delivery, not other copies. -/
namespace Coder.System.Goal
open Lifecycle AccountedGoal
variable {s : Driver} {i : Nat} {k : Token}

@[coder_level 1] theorem management (s : Joint) (v : BusyGoal.Verb) (x : Checks) :
    result s (commandFor v x) ≠ .started ∧
    (advance s (commandFor v x)).localState.run = s.localState.run ∧
    (advance s (commandFor v x)).meter.bill = s.meter.bill := by
  cases v <;> simp [result,advance,commandFor,authorize,BusyGoal.Verb.cmd,Lifecycle.apply,
    Lifecycle.next,command,inFlight,store,impact,Lifetime.step] <;> grind

@[coder_level 3] theorem accepted (ok : Bound i s) (locked : Bool)
    (hit : admits s k locked) (v : BusyGoal.Verb) (x : Checks) :
    let t := step s (.delayed k v locked x)
    locked ∧ s.book.localState.pending = false ∧ active s.book.localState = false ∧
    k.owner = i ∧ k = identity s.book.localState ∧
    t.book = advance s.book (commandFor v x) ∧ t.slot = none ∧
    t.book.localState.run = k.run ∧ t.book.meter.bill = s.book.meter.bill := by
  simp [admits] at hit
  obtain ⟨⟨⟨lease,free⟩,idle⟩,mail⟩ := hit
  have eq := ok.2 k mail
  have keep := management s.book v x
  simp only [step,route,admits,lease,free,idle,mail,commit,beq_iff_eq]
  subst k
  simp [identity,ok.1.1.1,keep]

@[coder_level 2] theorem refused (locked : Bool) (no : ¬ admits s k locked)
    (v : BusyGoal.Verb) (x : Checks) :
    route s (.delayed k v locked x) = none ∧ step s (.delayed k v locked x) = s := by
  simp [route,step,no]

-- A new launch strictly advances run. Carrying or discarding an older slot
-- therefore cannot restore an erased one, even across edit-away/edit-back.
@[coder_level 3] theorem absent (ok : Bound i s) (old : k.run ≤ s.book.localState.run)
    (gone : s.slot ≠ some k) (xs : List Input) : (execute s xs).slot ≠ some k := by
  induction xs generalizing s with
  | nil => exact gone
  | cons e es ih =>
    apply ih (preserve ok e)
    · exact Nat.le_trans old (history ok [e]).2.2.1.2.2.1
    unfold step
    cases route s e with
    | none => exact gone
    | some pair =>
      simp only [commit,beq_iff_eq]
      split
      · rename_i h
        have newer := (started s.book pair.1 h).2.2.1
        intro eq
        have rk := congrArg Token.run (Option.some.inj eq)
        change (advance s.book pair.1).localState.run = k.run at rk
        omega
      · split <;> simp [gone]

@[coder_level 3] theorem once (ok : Bound i s) (locked : Bool) (hit : admits s k locked)
    (v : BusyGoal.Verb) (x : Checks) (xs : List Input) (w : BusyGoal.Verb) (y : Checks) :
    let u := execute (step s (.delayed k v locked x)) xs
    u.slot ≠ some k ∧ step u (.delayed k w true y) = u := by
  intro u
  obtain ⟨_,_,_,_,_,_,gone,same,_⟩ := accepted ok locked hit v x
  have dead : u.slot ≠ some k := absent (preserve ok _) (Nat.le_of_eq same.symm)
    (by rw [gone]; simp) xs
  exact ⟨dead,(refused true (by simp [admits,dead]) w y).2⟩

@[coder_level 2] theorem loaded (s : Driver) (cap : Option Nat) :
    (step s (.work ⟨cap,.reopen⟩)).slot = none := by
  simp [step,route,commit,fromDisk,result,authorize,Lifecycle.apply,park] <;> grind

-- Trace each live identity to a committed, admitted start in the actual
-- prefix. No ordinary queued verb, transport reply or reopen can mint one.
@[coder_level 3] theorem source (s : Driver) (xs : List Input)
    (mail : (execute s xs).slot = some k) :
    s.slot = some k ∨ ∃ pre a post, xs = pre ++ .work a :: post ∧
      let b := (execute s pre).book
      result b a = .started ∧ Explicit (authorize b.meter a) ∧ allowed b.meter a.cap ∧
      k = identity (advance b a).localState := by
  induction xs generalizing s with
  | nil => exact .inl mail
  | cons e es ih =>
    rcases ih (step s e) mail with live | ⟨pre,a,post,eq,birth⟩
    · cases e with
      | delayed seen v lock x =>
        cases h : admits s seen lock with
        | true => simp [step,route,h,commit,(management s.book v x).1] at live
        | false => exact .inl (by simpa [step,route,h] using live)
      | work a =>
        simp only [step,route,commit,beq_iff_eq] at live
        split at live
        · rename_i start
          have h := started _ _ start
          exact .inr ⟨[],a,es,rfl,start,h.1,h.2.1,(Option.some.inj live).symm⟩
        · split at live
          · contradiction
          · exact .inl live
    · exact .inr ⟨e :: pre,a,post,by rw [eq]; rfl,birth⟩

end Coder.System.Goal
