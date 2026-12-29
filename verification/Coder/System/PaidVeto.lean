import Coder.System.LateSignal
import Coder.System.Veto

/-! Single measured, already quoted Full text reply. The input at the
Consider cut is an existing pending entry, not a fresh channel receive.
A queued line short-circuits even when cancellation has also arrived. -/
namespace Coder.System.PaidVeto
open Session Handles PendingInputs

@[coder_level 1] def signals (queued cancel : Bool) : List Input :=
  (if queued then [.enqueue] else []) ++ (if cancel then [.cancel] else [])

@[coder_level 1] def box (queued : Bool) : Sample.Inbox :=
  .plain (if queued then [1] else []) []

@[coder_level 0] def text : Receipt := GoalResume.billed .progress 3

@[coder_level 3] def paid (graph : Bool) :=
  Admission.settle Veto.cfg graph {state := initial Veto.cfg} 0 false text

@[coder_level 1] def reply (queued cancel : Bool) : Route.Reply :=
  {receipt := text, inbox := box queued, signals := signals queued cancel}

-- A real post-then-signal prefix reaches the decision input. Here the
-- pending queue has a matching enqueue, so sampling it is idempotent.
@[coder_level 4] theorem cut (graph queued cancel : Bool) :
    let c := Veto.cfg
    let s := initial c
    let t := latched (paid graph).state (signals queued cancel)
    let p := RouteCases.sentState c s
    let r := reply queued cancel
    let id := fresh c s
    let f := expected c.limit 0
    let choice := Decision.choose c graph t (box queued)
    Runs c s (.send id :: .post id text :: (signals queued cancel).map Input.event) t ∧
    t = Route.observe c p r ∧ t.bill.calls = 1 ∧ t.goal.used = 27 ∧ spent t = some 30000000 ∧
    Sample.contents (Decision.remaining (box queued) choice) = Sample.contents (box queued) ∧
    choice = (if queued then .queued else if cancel then .cancelled else .saved) ∧
    (queued || cancel → Blocked c t ∧
      RouteCases.Refused c 0 s p r f (if queued then .skip else .fault)) ∧
    (queued = false → cancel = false → RouteCases.Continue c 0 s p r f r) := by
  intro c s t p r id f choice
  have w : Route.Window c 0 s p {r with signals := []} f :=
    RouteCases.first (by simp [Admissible,c,Veto.cfg,fixture,Option.mem_def])
      ⟨by decide,by decide⟩ (by simp [c,Veto.cfg,Option.mem_def]) _
  obtain ⟨u,trace,_,_,_,_,no⟩ := LateSignal.after_post w (signals queued cancel)
  have same : t = posted c (latched p (signals queued cancel)) text := by
    cases graph <;> cases queued <;> cases cancel <;> rfl
  refine ⟨same.symm ▸ trace,?_,?_,?_,?_,Decision.intact _ _,?_,?_,?_⟩
  · cases graph <;> cases queued <;> cases cancel <;> rfl
  · cases graph <;> rfl
  · cases graph <;> rfl
  · rw [same]; change spent (posted Veto.cfg (RouteCases.sentState Veto.cfg (initial Veto.cfg)) text) = some 30000000
    decide +kernel
  · cases graph <;> cases queued <;> cases cancel <;> rfl
  · intro hit
    have nonempty : signals queued cancel ≠ [] := by cases queued <;> cases cancel <;> first | decide | contradiction
    refine ⟨same.symm ▸ (no nonempty).1,RouteCases.refuse u ?_ ?_⟩
    · change (RouteCases.outcome c p r f).2 = _
      cases queued <;> cases cancel <;> first | contradiction | decide +kernel
    · cases queued <;> decide
  · rintro rfl rfl
    apply RouteCases.advanceWindow u
    decide +kernel

-- Project owner/stamp retention as unchanged session owner and the same
-- sole billed attempt. No UUID inference or price calculation from tokens.
@[coder_level 4] def row (graph queued cancel : Bool) : List Nat :=
  let c := Veto.cfg
  let h := paid graph
  let t := latched h.state (signals queued cancel)
  let q := box queued
  let decision := Decision.choose c graph t q
  let wait := Sample.check q
  let check := if decision == .queued then 0 else if decision == .cancelled then 2 else 1
  let price := if Decision.checked decision then Admission.decision (Spending.policy c.cap (spent t)) else 0
  let saved := (decision == .saved).toNat
  let f := expected c.limit 0
  let fault := callback c t == .fault
  let interrupted := decision == .cancelled
  let finalGoal := Goal.reopen t.goal
  [graph.toNat,queued.toNat,cancel.toNat,2,(Sample.contents q).length,
   (Sample.contents wait.2).length,0,1 + wait.1.toNat,
   if wait.1 then 0 else 1 + (t.goal.status == .active).toNat,check,price,saved,
   if graph then f.answer.visit + 1 else 0,if graph then f.answer.visit + 2 else 0,
   if graph then 1 + fault.toNat else 0,t.goal.turn,if graph then h.starts else 0,
   t.tickets.used.length,h.attempts,h.starts,h.billed,t.bill.calls,(spent t).getD 0 / 10000000,
   finalGoal.used,h.reminders + saved,interrupted.toNat,1 + interrupted.toNat,Decision.status finalGoal.status,
   (t.view == some c.owner).toNat,(h.accepted == h.billed && t.bill.calls == h.billed).toNat]

end Coder.System.PaidVeto

@[coder_level 4] def Coder.foregroundPaid := [false,true].flatMap fun graph =>
  [(false,true),(true,false),(true,true)].map fun (q,b) => System.PaidVeto.row graph q b
