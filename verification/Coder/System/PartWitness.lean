import Coder.System.PartReach

/-! Tie the generated cuts to exact, ordered, legally admitted receipts.
The concluding inspection and refused restart are included in the run. -/
namespace Coder.System.PartReplay
open SummaryIntent EstimateRestart

@[coder_level 3] def finalDisk (mode : Nat) := applyInputs seed (history mode)
@[coder_level 1] def bills (mode : Nat) :=
  let endModel := if mode < 2 then temporary else saved
  [Basis.receipt saved opening,reply temporary 2 mode] ++
    (if mode < 2 then [reply temporary 3 mode] else []) ++
    [Basis.receipt endModel (closing endModel)]

-- Evidence test on status and owner, not just a scalar total. The two
-- failed-part histories agree on units but disagree on lifetime pricing.
set_option maxRecDepth 4096 in
@[coder_level 3] theorem effects (mode : Nat) :
    let d := finalDisk mode
    let bs := (trace seed.read (history mode)).flatMap Decision.blocks
    Valid 17 d.read ∧ (bs.flatMap SummarySequence.Block.turns).Nodup ∧
    d.meter.bill = ((bs.flatMap SummarySequence.Block.billed).map Session.Receipt.call).foldl Accounting.record {} := by
  intro d bs
  have ok : Valid 17 seed.read := initial (MultiWindow.initial 17) rfl rfl
  have eff := (accounting ok (schedule mode)).1
  exact ⟨(SummaryIntent.history ok (schedule mode)).2.1,eff.2.2.2.2.2.1,eff.2.2.1⟩

set_option maxRecDepth 4096 in
@[coder_level 3] theorem exactBills {mode : Nat} (test : mode < 4) :
    let bs := (trace seed.read (history mode)).flatMap Decision.blocks
    bs.flatMap SummarySequence.Block.billed = bills mode := by
  have cases : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> rfl

set_option maxRecDepth 4096 in
@[coder_level 3] theorem settled {mode : Nat} (test : mode < 4) :
    let d := finalDisk mode
    let ds := trace seed.read (history mode)
    let bs := ds.flatMap Decision.blocks
    d.debt.isNone ∧ d.owner.revision = 1 ∧
    (bs.flatMap SummarySequence.Block.turns).length = 2 ∧
    paid d.closed = (if mode < 2 then [2,3] else [2]) ∧ unresolved d.closed = [] ∧
    d.seen = decide (2 ≤ mode) ∧ d.meter.bill.priced = decide (mode ≠ 3) ∧
    d.owner.goal = some ⟨9,if mode = 1 then .complete else .budgetLimited,some (budget mode),44,1⟩ := by
  have testCases : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases testCases with rfl|rfl|rfl|rfl <;> decide +kernel

end Coder.System.PartReplay
