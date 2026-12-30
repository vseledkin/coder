import Coder.System.PendingDraft

/-! Full text terminal, no shell and no retries. One queued text draft
and one possible ordinary follow-up. A held unanswered POST is not a
receipt, even one with unknown cost. Charges are supplied by the fixture. -/
namespace Coder.System.ForegroundInput
open Session PendingInputs

-- The text belongs to the editor even when transport has not returned.
-- Abandonment cannot turn it into a second prompt, charge or late post.
@[coder_level 3] theorem abandoned (c : Config) {s t : State} {id : Sigil.Visit}
    (reach : Reachable (machine c) s) (send : step c s (.send id) = some t)
    (xs : List Input) (cancelled : .cancel ∈ xs) (models : List Nat)
    (history : models.length = s.bill.calls) (parts : List Draft.Part) (r : Receipt) :
    let p := (exitRun (latched t xs) models).state
    let h := routeDraft p parts
    h.editor = parts ∧ h.ordinary = [] ∧ ordinary p h r = p ∧ p.bill = s.bill ∧
    p.goal.used = s.goal.used ∧ p.goal.status = .paused ∧
    (∀ k, step c p (.send k) = none) ∧ (∀ k extra, step c p (.post k extra) = none) := by
  intro p h
  obtain ⟨_,_,stop,units,bill,_,latch,_,_,late,off⟩ :=
    interrupted c reach send xs cancelled models history
  obtain ⟨editor,user⟩ := (retainedDraft p parts).2.2.2 latch
  exact ⟨editor,user,(parked p parts r).2.1 latch,bill,units,stop,off,late⟩

-- Contrast a measured reply and a pending draft with the unanswered
-- request. Only the first receipt can debit this goal.
@[coder_level 3] theorem separate (c : Config) {s t : State} {id : Sigil.Visit}
    (reach : Reachable (machine c) s) (send : step c s (.send id) = some t)
    (r next : Receipt) (chunk : Nat) :
    let w := latched t [.enqueue]
    let u := posted c w r
    let p := {u with goal := Goal.reopen u.goal}
    let h := routeDraft p [.text chunk]
    let v := ordinary p h next
    step c w (.post id r) = some u ∧ Blocked c u ∧
    h.ordinary = [.text chunk] ∧ h.editor = [] ∧ v.goal = Goal.reopen u.goal ∧
    v.bill = Accounting.record (Accounting.record s.bill r.call) next.call ∧
    v.bill.calls = s.bill.calls + 2 := by
  intro w u p h v
  obtain ⟨hit,out⟩ := settlement c reach send [.enqueue] r
  obtain ⟨blocked,ledger,carry⟩ := queue_handoff c out (by simp) [.text chunk] rfl
  have same : h = routeDraft u [.text chunk] := rfl
  simp only [List.mem_singleton,reduceCtorEq,ite_false] at carry
  have draft : h.ordinary = [.text chunk] := same ▸ carry.2
  have two : v.bill = Accounting.record (Accounting.record s.bill r.call) next.call := by
    simp only [v,ordinary,draft,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    exact congrArg (fun b => Accounting.record b next.call) ledger
  exact ⟨hit,blocked,draft,carry.1,(parked p [.text chunk] next).1,two,by rw [two]; rfl⟩

@[coder_level 0] inductive Case | abort | queue | restore deriving DecidableEq

@[coder_level 0] def signals : Case → List Input
  | .abort => [.cancel]
  | .queue => [.enqueue]
  | .restore => [.enqueue,.cancel]

@[coder_level 0] def writes (r : Receipt) := (r.sample.map (·.written)).getD 0

@[coder_level 4] def row (graph : Bool) (k : Case) : List Nat :=
  let c := {fixture 100 with cap := some 1000000000}
  let s := initial c
  let grant := if graph then ticket c s else nativeTicket c s
  let wait := (grant.map (dispatched s)).getD s
  let w := latched wait (signals k)
  let first := GoalResume.billed .progress 1
  let next : Receipt := ⟨some ⟨12,4,2,0⟩,some 3,some 20000000,.progress,some 20000000,true⟩
  let run := if w.cancelled then (exitRun w []).state
    else (step c w (.post (fresh c s) first)).getD w
  let permit := if graph then ticket c run else nativeTicket c run
  let p := {run with goal := Goal.reopen run.goal}
  let h := routeDraft p (if w.queued then [.text 41] else [])
  let v := ordinary p h next
  let follow := (!h.ordinary.isEmpty).toNat
  let sends := wait.tickets.used.length
  let n := sends + follow
  let tools (t : State) := (SigilGoal.offer (t.goal.status == .active) false).length
  let bill := v.bill
  [graph.toNat,k.ctorIdx,w.queued.toNat,(!h.editor.isEmpty).toNat,1,sends,w.bill.calls,
   n,tools s,follow * tools p,1 + follow,permit.isSome.toNat,run.bill.calls + follow,bill.calls,
   n,run.cancelled.toNat,graph.toNat * n,v.goal.used,(v.goal.status == .paused).toNat,
   bill.calls,bill.input,bill.cached,run.bill.calls * writes first + follow * writes next,
   bill.output,bill.cost / 10000000]

end Coder.System.ForegroundInput

open Coder.System.ForegroundInput in
@[coder_level 4] def Coder.foregroundInput := [false,true].flatMap fun graph =>
  [.abort,.queue,.restore].map (row graph)
