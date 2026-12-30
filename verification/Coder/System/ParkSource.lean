import Coder.System.ParkReplay
import Coder.System.DeferredBridge

namespace Coder.System.Authority.ParkReplay
open PrefixReplay (job reads)
open BoundRequest (observe)

@[coder_level 3] theorem contrast :
    let p := {(reads false) with reply := mismatch}
    observe job p = .response .performRejected ∧
    DeferredGoal.restore record pending = some record ∧ pending.bill.entries = 0 ∧
    (BoundRequest.closed job).writer.goal.meter.bill = (atCut false 5).session.bill ∧
    Lifecycle.used (BoundRequest.closed job).writer.goal.localState = (atCut false 5).session.goal.used ∧
    DeferredGoal.Settled record (atCut false 5) ∧
    Recovery.Durable record (atCut true 5) ∧ ¬ DeferredGoal.Settled record (atCut true 5) := by
  intro p
  have failed : observe job p = .response .performRejected := rfl
  obtain ⟨_,_,_,restored,_,_,empty,_,bill,used,good,weak,bad⟩ :=
    BoundRequest.interrupted job (p := p) record.base failed rfl
  exact ⟨failed,restored,empty,bill,used,good,weak,fun h => by cases bad.mp h⟩

end Coder.System.Authority.ParkReplay
