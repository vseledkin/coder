import Coder.System.UnitHistory
import Coder.System.EstimateRestart

/-! One recovery boundary for both partitions. The suffix begins at recovery
itself, not after it: a still-open reservation can create a missing row.
The monetary and token projections must use precisely the same receipts. -/
namespace Coder.System.RecoveryUnits
open SummaryIntent EstimateRestart UnitHistory
open Session (Receipt)

@[coder_level 3] theorem splice {i : Nat} {s : State} {xs ys : List Input}
    (ok : Valid i s) (legal : Legal s xs) (prior : Bool) (model : Basis.Tariff)
    (more : Legal (restore (save s prior xs) model).image.read ys) :
    let d := save s prior xs
    let r := restore d model
    let t := save r.image.read r.image.seen ys
    let suffix := Input.recover :: ys
    let fresh := billed d.read suffix
    t = save s prior (xs ++ suffix) ∧
    billed s (xs ++ suffix) = billed s xs ++ fresh ∧
    total t.read.joint = total d.read.joint + PartFuel.units fresh ∧
    Split d.meter (Lifecycle.used d.owner) (UnitHistory.trail d.read suffix) (pair t.read.joint) ∧
    t.meter.bill = (fresh.map Receipt.call).foldl Accounting.record d.meter.bill ∧
    t.meter.bill.calls = d.meter.bill.calls + fresh.length ∧
    (t.meter.bill.complete = true ↔ d.meter.bill.complete = true ∧
      ∀ a ∈ fresh, a.amount.isSome = true) ∧
    (EstimatedTrail.Same d.read.joint (EstimatedTrail.trail d.read suffix) →
      t.seen = (d.seen || ((EstimatedTrail.trail d.read suffix).flatMap EstimatedTrail.evidence).any
        EstimatedTrail.gap)) ∧
    (∀ id ∈ d.closed.map Closure.id, ∀ a, step t.read (.callback id a) = t.read) := by
  intro d r t suffix fresh
  have valid : Valid i d.read := (checkpoint ok legal prior).2.1
  have tail : Legal d.read suffix := ⟨trivial,more⟩
  obtain ⟨_,whole,eq⟩ := EstimateRestart.restart ok legal prior model more
  have split := UnitHistory.splice ok whole
  obtain ⟨sum,parts,_,money,_,calls,complete⟩ := UnitHistory.history valid tail
  have dom := (EstimateRestart.frozen valid model more).2.2.2.2
  have joined : t = save d.read d.seen suffix := EstimateRestart.splice valid
    (xs := [.recover]) (ys := ys) ⟨trivial,trivial⟩ more d.seen
  refine ⟨eq,split.2.1,?_,?_,?_,?_,?_,?_,dom⟩
  all_goals rw [joined]
  · exact sum
  · exact parts
  · exact money
  · exact calls
  · exact complete
  · exact (checkpoint valid tail d.seen).2.2.2

end Coder.System.RecoveryUnits
