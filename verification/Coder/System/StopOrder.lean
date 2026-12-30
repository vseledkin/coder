import Coder.System.DirtyLease

/-! A returned Perform error is not process loss. The console can still
publish an interruption note and park the goal. A note advances the
transcript generation independently of the charge's billing identity. -/
namespace Coder.System.StopOrder
open Recovery

@[coder_level 2] def note (cancel : Bool) (d : Disk) :=
  if cancel then DirtyRefresh.advance d else d

@[coder_level 2] def finish (cancel : Bool) (d : Disk) : Disk :=
  {note cancel d with session := park d.session}

variable (j : Job)

-- No cancellation: posting still happens on Resume but against a paused
-- objective. With cancellation, the competing save suppresses it entirely.
@[coder_level 3] theorem before (p : DeferredGoal.Pending j) {cap : Nat}
    (budget : j.source.goal.budget = some cap) :
    let d := interrupt j .reserved
    let plain := reopen j (finish false d)
    let cancelled := reopen j (finish true d)
    (DeferredGoal.Settled j plain ↔ j.receipt.amount = some 0) ∧
    plain.billing.entries = 1 ∧ plain.session.goal.used = j.source.goal.used ∧
    cancelled.pending = false ∧ cancelled.billing.entries = 0 ∧ cancelled.billing.merged = 0 ∧
    cancelled.session.bill = j.source.bill ∧ cancelled.session.pending ∧
    ¬ Session.Balanced cancelled.session := by
  intro d plain cancelled
  have same : plain = DeferredGoal.early j := rfl
  have lost : cancelled = {finish true d with pending := false,session := park (park j.source)} := by
    simp [cancelled,d,reopen,interrupt,finish,note,DirtyRefresh.advance,repair,Billing.clear,Billing.append]
  rw [same,lost]
  have o := DeferredGoal.orders j p
  rw [o.earlyGoal,o.billing]
  exact ⟨(DeferredGoal.detects j p budget),o.correctOnce.entries,rfl,rfl,rfl,rfl,rfl,p.owed,
    fun h => Goal.no_unattended_restart _ (h.1 p.owed)⟩

@[coder_level 2] theorem parked (s : Session.State) : park (park s) = park s := by
  have h (g : Goal.State) : Goal.reopen (Goal.reopen g) = Goal.reopen g :=
    ite_eq_right (Goal.no_unattended_restart g)
  simp [park,h]

-- The final transaction is permitted to change generation, not rewrite
-- the receipt, reallocate an attempt, or erase an interrupted result.
@[coder_level 3] theorem after (cut : Cut) (p : DeferredGoal.Pending j) (cancel : Bool) :
    let paid := reopen j (interrupt j cut)
    let final := finish cancel paid
    final = note cancel (settled j cut) ∧ final.billing = paid.billing ∧
    final.session = paid.session ∧ final.pending = false ∧
    final.transcript.generation = paid.transcript.generation + cancel.toNat ∧
    final.session.bill.calls = j.source.bill.calls + 1 ∧
    final.session.goal.used = j.source.goal.used + j.receipt.amount.getD 0 ∧
    final.billing.entries = 1 ∧ final.billing.merged = 1 ∧
    Session.Balanced final.session ∧ reopen j final = final := by
  intro paid final
  have bal := balanced j cut p.reach p.owed
  have use := usage_once j cut (DeferredGoal.active j p)
  have closed : park paid.session = paid.session := by
    unfold paid; rw [normalize]; exact parked _
  have same : final.session = paid.session := closed
  have eq : final = note cancel (settled j cut) := by
    unfold final finish
    rw [closed, ← normalize]
    cases cancel <;> rfl
  refine ⟨eq,?_,same,?_,?_,?_,?_,?_,?_,same.symm ▸ bal,?_⟩
  · rw [eq]; unfold paid; rw [normalize]; cases cancel <;> rfl
  · rw [eq]; cases cancel <;> rfl
  · rw [eq]; unfold paid; rw [normalize]; cases cancel <;> rfl
  · rw [same]; unfold paid; rw [use.2.1]; rfl
  · rw [same]; exact use.1
  · rw [eq]; cases cancel <;> rfl
  · rw [eq]; cases cancel <;> rfl
  · rw [eq]; cases cancel <;>
      simp [note,DirtyRefresh.advance,reopen,repair,settled,Billing.clear,Billing.append,parked]

end Coder.System.StopOrder
