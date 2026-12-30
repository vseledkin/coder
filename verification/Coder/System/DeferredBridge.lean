import Coder.System.PrefixSafety
import Coder.System.DeferredGoal

/-! Failed Perform after a successful Reserve. The writer settlement is
an abstract endpoint, not an assertion of a live pre-recovery debit. -/
namespace Coder.System.Authority.BoundRequest
open TerminalRecheck
variable (j : Job)

@[coder_level 2] def recovery (base : Journal.Ledger) : Recovery.Job :=
  ⟨(turn j).config,(turn j).state,(paid j).payload,(paid j).stamp,base⟩

@[coder_level 3] theorem pending (base : Journal.Ledger) : DeferredGoal.Pending (recovery j base) :=
  ⟨(sync j).2.1,rfl⟩

@[coder_level 2] theorem budget (base : Journal.Ledger) :
    (recovery j base).source.goal.budget = some j.budget := by
  change j.profile.cfg.budget = _
  rw [j.config]; rfl

@[coder_level 3] theorem interrupted {p : Probe} (base : Journal.Ledger)
    (seen : observe j p = .response .performRejected)
    (miss : LaunchWindow.check .graph (ToolOrigin.selected (initial (origin j))).active
      (pin (origin j)) (TerminalRecheck.seen p.reply.perform.paths) = false) :
    let task := recovery j base
    let disk := LaunchBridge.disk (origin j) (turn j) p.reply j.stamp
    let live := (closed j).writer
    let restored := DeferredGoal.correct task
    let wrong := DeferredGoal.early task
    Current (EnrolledWriter.ctx j.profile) (debt j) (right j) ∧
    (∀ x ∈ checks p, Aligned j x) ∧ Aligned j p.reply.reserve ∧
    DeferredGoal.restore task disk = some task ∧
    disk.tail = [] ∧ disk.audit = [.turn] ∧ disk.bill.entries = 0 ∧
    live.journal = [paid j] ∧ live.goal.meter.bill = restored.session.bill ∧
    Lifecycle.used live.goal.localState = restored.session.goal.used ∧
    DeferredGoal.Settled task restored ∧ Recovery.Durable task wrong ∧
    (DeferredGoal.Settled task wrong ↔ j.receipt.amount = some 0) := by
  intro task disk live restored wrong
  obtain ⟨_,_,synced,_,_,_,_,_,_,_,now,_,all⟩ := source j seen
  obtain ⟨_,_,_,obs⟩ := (response j p _).mp seen
  have good : validate (origin j) p.reply.reserve := by
    unfold run at obs
    split at obs
    · contradiction
    split at obs
    · contradiction
    · simpa using ‹¬(!validate (origin j) p.reply.reserve) = true›
  obtain ⟨_,empty,_,tail,audit,orig,_⟩ := DeferredGoal.failed task _ _ _ _
    [LaunchBridge.observed (turn j) p.reply] miss
  obtain ⟨_,_,_,_,_,_,_,_,_,bill,units,log,_⟩ := synced
  refine ⟨now,all,aligned j _ good,orig,tail,audit,empty,log,?_,?_,
    DeferredGoal.once task (pending j base),DeferredGoal.weak task (pending j base),
    DeferredGoal.detects task (pending j base) (budget j base)⟩
  · unfold restored; rw [(DeferredGoal.normal task).1]; exact bill
  · unfold restored; rw [(DeferredGoal.normal task).1]
    rw [units]
    change (Goal.settle (turn j).state.goal j.receipt.amount j.receipt.update).used =
      (Goal.reopen (Goal.settle (turn j).state.goal j.receipt.amount .progress)).used
    rw [j.single]
    unfold Goal.reopen; split <;> rfl

end Coder.System.Authority.BoundRequest
