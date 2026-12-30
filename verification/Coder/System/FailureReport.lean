import Coder.System.ResponsesPort
import Coder.System.GoalMeter

/-! Ordinary advised 503s. The optional report is evidence at the transport
boundary, not a proof of server billing. A reported failure has no usable
answer. Only the accounting projection forgets that distinction. -/
namespace Coder.System.FailureReport
open ResponsesPort

@[coder_level 1] inductive Envelope where
  | busy (delay : Nat) (report : Option Session.Receipt)
  | answer (r : Session.Receipt)

@[coder_level 1] structure Terminal where
  failed : Bool
  receipt : Session.Receipt

-- A failed envelope cannot execute a model-supplied goal update.
@[coder_level 1] def report (r : Session.Receipt) : Terminal :=
  ⟨true,{r with update := .progress}⟩

-- Right-hand inputs are offers by the test server, not observed POSTs.
-- Return the consumed delays and the first billing obligation, if any.
@[coder_level 2] def select (q : Request) (ds : List Nat) : List Envelope → Option (List Nat × Terminal)
  | [] => none
  | e :: es => if room q ds then
      match e with
      | .busy d none => select q (ds ++ [d]) es
      | .busy _ (some r) => some (ds,report r)
      | .answer r => some (ds,⟨false,r⟩)
    else none

variable (q : Request)

@[coder_level 2] theorem first {ds waits : List Nat} {es : List Envelope} {t : Terminal}
    (chosen : select q ds es = some (waits,t)) :
    room q waits = true ∧ ∃ more rest, waits = ds ++ more ∧
      ((∃ d r, es = more.map (fun n => Envelope.busy n none) ++ .busy d (some r) :: rest ∧
        t = report r) ∨
       (∃ r, es = more.map (fun n => Envelope.busy n none) ++ .answer r :: rest ∧
        t = ⟨false,r⟩)) := by
  induction es generalizing ds with
  | nil => simp [select] at chosen
  | cons e es ih =>
    rw [select.eq_def] at chosen
    dsimp only at chosen
    split at chosen
    next may =>
      cases e with
      | answer r =>
        cases chosen
        exact ⟨may,[],es,by simp,.inr ⟨r,rfl,rfl⟩⟩
      | busy d usage =>
        cases usage with
        | some r =>
          cases chosen
          exact ⟨may,[],es,by simp,.inl ⟨d,r,rfl,rfl⟩⟩
        | none =>
          obtain ⟨ok,more,rest,h,kind⟩ := ih chosen
          refine ⟨ok,d :: more,rest,by simp [h],?_⟩
          rcases kind with ⟨x,r,word,id⟩ | ⟨r,word,id⟩
          · exact .inl ⟨x,r,congrArg (List.cons _) word,id⟩
          · exact .inr ⟨r,congrArg (List.cons _) word,id⟩
    next => contradiction

@[coder_level 2] theorem barrier (ds : List Nat) (ok : room q ds = true) (d : Nat)
    (r : Session.Receipt) (later : List Envelope) :
    select q ds (.busy d (some r) :: later) = some (ds,report r) ∧
    select q ds (.busy d none :: later) = select q (ds ++ [d]) later := by
  simp [select,ok]

-- An ordinary error stops the controller even when there is still money
-- and the objective has room. Parking cannot erase the debit.
@[coder_level 1] def exit (s : Session.State) : Session.State := {s with goal := Goal.reopen s.goal}

@[coder_level 3] theorem settle (opened : Opened q) (r : Session.Receipt) :
    let a := (report r).receipt
    let s := Session.posted q.cfg q.waiting a
    Session.step q.cfg q.waiting (.post q.visit a) = some s ∧
    Session.Balanced s ∧ (exit s).bill = Accounting.record q.before.bill r.call ∧
    (exit s).bill.calls = q.before.bill.calls + 1 ∧
    (exit s).goal.used = q.before.goal.used + r.amount.getD 0 ∧
    (exit s).estimated = (q.before.estimated || !r.cacheMeasured || r.amount.isNone) ∧
    Session.ticket q.cfg (exit s) = none ∧ Session.nativeTicket q.cfg (exit s) = none ∧
    (∀ j x, Session.step q.cfg (exit s) (.post j x) = none) := by
  intro a s
  obtain ⟨_,on,id,_,bill⟩ := admission q opened
  have post : Session.step q.cfg q.waiting (.post q.visit a) = some s := by
    simp [Session.step,on,id,s]
  have reach : Reachable (Session.machine q.cfg) q.waiting := .next opened.1 opened.2
  have active := (Session.balanced q.cfg reach).1 on
  obtain ⟨_,l,_,eq⟩ := Session.sent q.cfg opened.2
  have stop : (exit s).goal.status ≠ .active := Goal.no_unattended_restart _
  refine ⟨post,Session.balanced q.cfg (.next reach post),?_,?_,?_,?_,
    Session.blocked q.cfg _ (.inr (.inr (.inr (.inl stop)))),?_,?_⟩
  · change Accounting.record q.waiting.bill r.call = _; rw [bill]
  · change q.waiting.bill.calls + 1 = _; rw [bill]
  · have keep (g : Goal.State) : (Goal.reopen g).used = g.used := by unfold Goal.reopen; split <;> rfl
    change (Goal.reopen (Goal.settle q.waiting.goal r.amount .progress)).used = _
    rw [keep]; simp [Goal.settle,active]; rw [eq]; rfl
  · change (q.waiting.estimated || (q.waiting.goal.status == .active &&
        (!r.cacheMeasured || r.amount.isNone))) = _
    rw [active,eq]; simp [Session.dispatched,Bool.or_assoc]
  · simp [Session.nativeTicket,SigilGoal.allowed,stop]
  · intro j x; simp [Session.step,exit,s,Session.posted]

end Coder.System.FailureReport
