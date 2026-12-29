import Coder.System.SummaryIntent

/-! A real /goal progress receipt followed by a held summary POST and
process loss, not a seeded paused goal. The first cost is a reported
provider charge (no local tariff). The second is unknown. -/
namespace Coder.System.IntentReplay
open SummaryIntent

-- A negative spending answer must reach the command interpreter, not
-- just a stand-alone policy check. An outstanding *new* intent instead
-- blocks the whole command; a cleared objective has nothing to resume.
@[coder_level 4] theorem capped_resume {i : Nat} {s : State} {p : Intent} {xs : List Input}
    (ok : Valid i s) (slot : s.pending = some p) (legal : Legal (step s .recover) xs)
    (limit : Nat) (checks : Lifecycle.Checks) :
    let t := execute (step s .recover) xs
    step t (.span [.command (.command .resume checks) (some limit)]) = t ∧
    (t.pending = none → t.joint.localState.goal.isSome →
      AccountedGoal.result t.joint ⟨some limit,.command .resume checks⟩ = .preflight) := by
  intro t
  have ready : MultiWindow.Ready i t.joint := (history (one ok .recover trivial).2.1 legal).2.1.1
  have deny : AccountedGoal.allowed t.joint.meter (some limit) = false :=
    ((crash_sticky ok slot legal).2.2.2.2 limit true).2
  cases pending : t.pending with
  | some q => exact ⟨by simpa [step,select,pending] using stutter t, by simp⟩
  | none =>
    have free := ready.2
    have keep : AccountedGoal.advance t.joint ⟨some limit,.command .resume checks⟩ = t.joint := by
      cases goal : t.joint.localState.goal <;>
        simp [AccountedGoal.advance,AccountedGoal.authorize,deny,AccountedGoal.impact,
          Lifecycle.next,Lifecycle.apply,Lifecycle.command,free,goal,Lifecycle.launch,Lifecycle.Checks.pass,Lifetime.step]
    constructor
    · unfold step
      rw [show select t (.span [.command (.command .resume checks) (some limit)]) =
        .span [.command (.command .resume checks) (some limit)] by simp [select,pending]]
      change State.mk (AccountedGoal.advance t.joint ⟨some limit,.command .resume checks⟩)
        (t.closed ++ []) t.pending = t
      rw [keep,List.append_nil]
    · cases goal : t.joint.localState.goal <;>
        simp [AccountedGoal.result,AccountedGoal.authorize,deny,Lifecycle.apply,Lifecycle.command,
          free,goal,Lifecycle.launch,Lifecycle.Checks.pass]

@[coder_level 1] def progress : Session.Receipt :=
  ⟨some ⟨1000,980,5,0⟩,some 7,some 20000000,.progress,some 20000000,true⟩

@[coder_level 2] def start (budgeted : Bool) : State :=
  let limit := if budgeted then some 300 else none
  let s := MultiWindow.step (AccountedGoal.start 17)
    (.boundary (.command (.replace ⟨9,17⟩ limit .plain) {}) none)
  let j : MultiWindow.Job := ⟨⟨17,1,1,1⟩,[],⟨progress,[]⟩,none,true⟩
  {joint := MultiWindow.step s (.turn j)}

@[coder_level 1] def request : Intent := ⟨⟨71,26,8⟩,⟨none,true⟩⟩
@[coder_level 2] def held (budgeted : Bool) := step (start budgeted) (.submit request)
@[coder_level 1] def resume : AccountedGoal.Proposal := ⟨some 100000000000,.command .resume {}⟩

@[coder_level 3] def snapshot (s : State) (estimated denied : Bool) : List Nat :=
  let l := s.joint.localState
  let b := s.joint.meter.bill
  [l.goal.any (fun g => g.status == .usageLimited) |>.toNat,Lifecycle.used l,estimated.toNat,
   l.issued,b.calls,b.complete.toNat,b.priced.toNat,b.cost / 1000,(paid s.closed).length,
   1 + (charges s.closed).length,(unresolved s.closed).length,denied.toNat]

@[coder_level 4] def row (graph budgeted : Bool) : List Nat :=
  let s := held budgeted
  let t := step s .recover
  let u := step t .recover
  let v := step (step u .recover) (.span [.command (.command .resume {}) resume.cap])
  let denied := AccountedGoal.result (step u .recover).joint resume == .preflight
  let est := SummaryCut.estimated false s.joint SummaryCut.absent
  let calls := s.joint.meter.bill.calls
  [graph.toNat,budgeted.toNat,calls + s.pending.toList.length,calls] ++
    snapshot t est false ++ snapshot u est false ++ snapshot v est denied

@[coder_level 4] theorem witnesses (budgeted : Bool) :
    let s := held budgeted
    let t := step s .recover
    Valid 17 s ∧ s.pending = some request ∧ t.joint.meter.bill.calls = 2 ∧
    Lifecycle.used t.joint.localState = 27 ∧
    t.joint.localState.goal.map Goal.State.status =
      some (if budgeted then .usageLimited else .paused) ∧
    step t .recover = t ∧ AccountedGoal.result t.joint resume = .preflight ∧
    step t (.callback request.stamp.id (.response progress true)) = t := by
  intro s t
  have ready : MultiWindow.Ready 17 (start budgeted).joint := by
    let limit := if budgeted then some 300 else none
    exact (MultiWindow.history (MultiWindow.initial 17)
      [.boundary (.command (.replace ⟨9,17⟩ limit .plain) {}) none,
       .turn ⟨⟨17,1,1,1⟩,[],⟨progress,[]⟩,none,true⟩]).1
  have ok : Valid 17 s := (one (initial (s := start budgeted) ready rfl rfl) (.submit request) trivial).2.1
  have slot : s.pending = some request := by cases budgeted <;> rfl
  have h := recovery_cut ok slot SummaryAttempts.initial
  refine ⟨ok,slot,?_,?_,?_,h.2.2.2.2.2.2.2,?_,?_⟩ <;> cases budgeted <;> rfl

-- The spending check matters: remove only the cap and the recovered
-- unbudgeted objective can restart, without repairing old uncertainty.
@[coder_level 4] theorem cap_matters :
    let t := step (held false) .recover
    let launch := fun cap => step t (.span [.command (.command .resume {}) cap])
    let u := launch none
    Lifecycle.active (launch resume.cap).joint.localState = false ∧
    Lifecycle.active u.joint.localState = true ∧ u.joint.meter.bill.priced = false ∧
    Lifecycle.used u.joint.localState = 27 ∧ u.joint.meter.bill.calls = 2 ∧
    unresolved u.closed = [(request.stamp.prompt,request.stamp.id)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.IntentReplay

@[coder_level 4] def Coder.goalSummaryInterrupted := [false,true].flatMap fun graph =>
  [false,true].map (System.IntentReplay.row graph)
