import Coder.System.FineDebt

/-! A stopped goal may veto dispatch inside Perform, but a failed binding
check precedes that veto. Join the retained stamp to the writer, ledger and
goal even if the rejected path no longer projects to a coarse refusal. -/
namespace Coder.System.Authority.BoundRequest
open TerminalRecheck (validate)
variable (j : Job) (p : Probe) (base : Journal.Ledger)

@[coder_level 3] theorem recovered (rejected : observe j p = .response .performRejected)
    (k : RefusedPost.Cut) :
    let task := recovery j base
    let w := (closed j).writer
    let d := Recovery.reopen task (RefusedPost.image task k)
    (cleanup j p).bind (DeferredGoal.restore task) = some task ∧
    d.session = Recovery.park (posted j) ∧
    d.session.bill = w.goal.meter.bill ∧
    d.session.goal.used = Lifecycle.used w.goal.localState ∧
    d.session.goal.status ≠ .active ∧ d.session.bill.calls = 1 ∧
    d.billing.last = some (paid j).stamp ∧ w.journal = [paid j] ∧
    d.billing.entries = 1 ∧ d.billing.merged = 1 ∧
    d.saved = false ∧ d.pending = false ∧ Recovery.reopen task d = d := by
  intro task w d
  have fresh : (cleanup j p).bind (DeferredGoal.restore task) = some task := by
    rw [(cleanup_iff j p rejected).mpr rfl]; rfl
  have eq : d = {Recovery.settled task .reserved with repairs := RefusedPost.repairs k} := by
    unfold d; rw [RefusedPost.eq,(DeferredGoal.normal task).1]
  have session : d.session = Recovery.park (posted j) := by
    rw [eq]
    change Recovery.park (Session.posted j.profile.cfg (turn j).state {j.receipt with update := .progress}) = _
    rw [← j.single]; rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,bill,used,log,calls,_⟩ := sync j
  have idle : Recovery.reopen task d = d := by
    rw [eq]
    exact congrArg (fun s : Recovery.Disk => {s with repairs := RefusedPost.repairs k})
      (Recovery.idempotent task .reserved)
  refine ⟨fresh,session,?_,?_,?_,?_,?_,log,?_,?_,?_,?_,idle⟩
  · rw [session]; exact bill.symm
  · rw [session]; change (Goal.reopen (posted j).goal).used = _
    unfold Goal.reopen; split <;> exact used.symm
  · rw [session]; exact Goal.no_unattended_restart _
  · rw [session]; exact calls
  all_goals rw [eq]; rfl

-- Vary *only* the Perform sample. If the goal is already at a stopping
-- preview, neither branch enters the shell. Only a refusal leaves the
-- original reservation with the caller; an ordinary skip returns a result.
@[coder_level 3] theorem stopping {r : TerminalRecheck.Result}
    (seen : observe j p = .response r) (ok : validate (origin j) p.reply.reserve)
    (stop : (posted j).goal.status ≠ .active) :
    (if validate (origin j) p.reply.perform then
      r = .goalStopped ∧ cleanup j p = none ∧ (TerminalRecheck.effects r).tail = .returned
    else
      r = .performRejected ∧ cleanup j p = some (atRefusal j p) ∧
        (TerminalRecheck.effects r).tail = .retained) ∧
    (TerminalRecheck.effects r).enteredShell = false ∧
    (TerminalRecheck.effects r).hookStage = false ∧
    (closed j).writer.journal = [paid j] := by
  have a := (through j seen).2.2.2.2
  have outcome := (response j p r).mp seen |>.2.2.2
  have clear : (turn j).state.cancelled = false := rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,log,_⟩ := sync j
  cases h : validate (origin j) p.reply.perform with
  | false =>
    have hit : r = .performRejected := by simpa [TerminalRecheck.run,a,ok,h] using outcome.symm
    rw [hit]; simp [h,cleanup,ok,TerminalRecheck.effects,log]
  | true =>
    have no := mt (TerminalRecheck.dispatch_iff a ok h).mp (by rw [preview]; exact stop)
    have hit : r = .goalStopped := by simpa [TerminalRecheck.run,a,ok,h,clear,no] using outcome.symm
    rw [hit]; simp [h,cleanup,ok,TerminalRecheck.effects,log]

end Coder.System.Authority.BoundRequest
