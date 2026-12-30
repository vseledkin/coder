import Coder.System.MissingWindow
import Coder.System.Basis
import Coder.System.Veto

/-! Spending denial belongs to the active path. Unknown cost on a goal
already stopped for missing usage does not cause a second failure. -/
namespace Coder.System.PriceWindow
open Session Route RouteCases Handles

-- An unpriced receipt poisons the protected total regardless of its
-- counter evidence and the prior subtotal. Every subsequent attempt is
-- frozen; the denial site still depends on the earlier guards.
@[coder_level 3] theorem capped {c : Config} {i : Nat} {s p : State} {r : Reply} {f : Frame}
    (w : Window c i s p r f) {n : Nat} (cap : c.cap = some n)
    (unknown : r.receipt.charge = none) :
    let u := observe c p r
    spent u = none ∧ u.bill.cost = s.bill.cost ∧ u.bill.calls = s.bill.calls + 1 ∧
    (∀ graph, Admission.grant c graph u = none) ∧
    (∀ es, Continuation.Frozen c u (List.foldl (Progress.attempt c) u es)) ∧
    (i+1 < c.limit → u.queued = false →
      Refused c i s p r f (if u.goal.status = .active then .fault else .skip)) := by
  intro u
  obtain ⟨live,hit,_,aligned⟩ := align w
  obtain ⟨_,out⟩ := PendingInputs.settlement c live hit r.signals r.receipt
  obtain ⟨_,_,bill,_⟩ := Sample.settled c (out.settled i) (r.changes.foldl Sample.apply r.inbox)
  have pay : u.bill = Accounting.record s.bill r.receipt.call := bill.trans out.ledger
  have missing : spent u = none := by
    simp [spent,pay,Accounting.record,Accounting.publish,Receipt.call,unknown]
  have veto : Spending.policy c.cap (spent u) ≠ .allow := by rw [cap,missing]; exact fun h => nomatch h
  have dead : ticket c u = none := blocked c u (.inr (.inr (.inr (.inr (.inr veto)))))
  obtain ⟨_,_,_,_,ticketed,_,_,_,no⟩ := decision aligned
  have off : close c u f ≠ some (idle (i+1) c.limit,.delivered) := by
    intro eq
    have yes : (ticket c u).isSome = true := ticketed.mp eq
    rw [dead] at yes; contradiction
  refine ⟨missing,by simp [pay,Accounting.record,Receipt.call,unknown],by rw [pay]; rfl,
    fun g => (Admission.common_grant g aligned.settled.1).trans dead,fun es => (no off es).1,?_⟩
  intro room clear
  apply refuse w _ (by split <;> decide)
  rw [classify w,ite_eq_right (Nat.not_le_of_gt room)]
  change callback c u = _
  by_cases active : u.goal.status = .active <;> simp [callback,clear,active,veto]

end Coder.System.PriceWindow
