import Coder.System.PrefixReplay
import Coder.System.RefusedPost

/-! A deliberate mismatch at Perform, after the durable pending result.
Compare early parking to the intended settlement order. One fresh charge,
no partial output, no interrupt, no edit, no retry or re-execution. -/
namespace Coder.System.Authority.ParkReplay
open PrefixReplay (job point cuts reads turn message rank)

@[coder_level 2] def mismatch :=
  let x := cuts true
  {x with perform := {point with paths := x.final},before := x.final}
@[coder_level 2] def pending := LaunchBridge.disk PrefixReplay.origin turn mismatch message.stamp
@[coder_level 2] def record : Recovery.Job :=
  ⟨turn.config,turn.state,turn.receipt,message.stamp,⟨0,⟨0,0⟩,0⟩⟩

@[coder_level 2] def atCut (early : Bool) (i : Nat) : Recovery.Disk :=
  let r := Recovery.interrupt record .reserved
  let t := {r with session := Recovery.park r.session}
  let fixed := Recovery.reopen record (if early then t else r)
  if i = 0 then {r with pending := false}
  else if i < 3 then r
  else if i < 5 then t
  else if i = 5 then fixed
  else Recovery.reopen record fixed

@[coder_level 3] theorem difference :
    (pending.pending.map (·.stamp)) = some message.stamp ∧ pending.audit = [.turn] ∧
    pending.tail = [] ∧ (atCut true 6).session.bill = (atCut false 6).session.bill ∧
    (atCut true 6).session.bill.calls = 1 ∧ (atCut true 6).session.goal.used = 0 ∧
    (atCut false 6).session.goal.used = 34 ∧ (atCut false 6).session.goal.status = .paused := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 1] def status : Goal.Status → Nat
  | .active => 1 | .paused => 2 | .budgetLimited => 3 | .usageLimited => 4
  | .complete => 5 | .blocked => 6

@[coder_level 3] def settledAt (i : Nat) : Recovery.Disk :=
  if i < 3 then atCut true i
  else (List.replicate (i - 4) record).foldl (fun d t => Recovery.reopen t d)
    (RefusedPost.image record .parked)

@[coder_level 3] theorem stable (n : Nat) :
    settledAt (n+4) = RefusedPost.image record .parked ∧
    (settledAt (n+4)).session.goal.used = 34 ∧ (settledAt (n+4)).repairs = 0 ∧
    (settledAt (n+4)).session.bill.calls = 1 := by
  have eq : settledAt (n+4) = RefusedPost.image record .parked := by
    unfold settledAt
    rw [ite_eq_right (by omega),RefusedPost.repeated]
  rw [eq]; exact ⟨rfl,rfl,rfl,rfl⟩

@[coder_level 3] def row (i : Nat) : List Nat :=
  let s := settledAt i
  let prev := settledAt (i-1)
  let g := s.session.goal
  let l := s.session.bill
  let b := s.billing
  let t := s.transcript
  let done := decide (i ≥ 3)
  let fresh := decide (i > 0)
  let opens := i - 4
  let log := if done then pending.audit else []
  let last := (b.last == some message.stamp).toNat
  let lost := t.replies
  let tools := ToolOrigin.tools (TerminalRecheck.initial PrefixReplay.origin) turn.state
  let uses := b.entries
  let failed := (done && pending.pending.isSome).toNat
  let locks := BoundRequest.samples job
  [i,locks[0]?.getD 0,locks[if done then 4 else i+1]?.getD 0,if i < 2 then 1 else 2,
    if done then 2 else 1,turn.state.tickets.used.length,tools.length,rank tools .shell,
    rank tools .read,rank tools .update,s.pending.toNat,s.pending.toNat,t.generation,
    status g.status,g.budget.getD 0,g.used,s.session.estimated.toNat,
    if done then 2 else 1,1+opens,opens,1,1,0,0,failed,failed,
    uses,uses-prev.billing.entries,s.repairs,s.repairs-prev.repairs,last,b.receipt.toNat,
    l.calls,l.calls,t.totals.tools,t.totals.bash,l.input,l.cached,0,l.output,l.complete.toNat,
    l.priced.toNat,1+2*lost,lost,lost,log.count .turn,log.count (.effect turn.id),0,1,
    (fresh && g == prev.session.goal).toNat,(fresh && l.calls == prev.session.bill.calls).toNat,1]

end Coder.System.Authority.ParkReplay
namespace Coder
@[coder_level 3] def ttyPark := (List.range 7).map System.Authority.ParkReplay.row
end Coder
