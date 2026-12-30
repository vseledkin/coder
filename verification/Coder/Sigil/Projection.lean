import Coder.System.Levels
import Coder.ContextPolicies
import Coder.Sigil.Compaction

namespace Coder.SigilProjection
open SigilCompaction

-- The one-shot latch is per invocation, not per task directory. A second
-- marker is parsed as a note with empty visible output, not a second grant.
@[coder_level 1] def mayRecall (used marker : Bool) := marker && !used

@[coder_level 1] theorem not_twice (used marker next : Bool) (h : mayRecall used marker = true) :
    mayRecall (used || mayRecall used marker) next = false := by rw [h]; simp [mayRecall]

@[coder_level 1] def row (mode : Mode) (pinTooLarge marker : Bool) (spare := true) :=
  let state : Context := ⟨mode,false,true,mode == .projected⟩
  let send := !(mode == .checkpoint && pinTooLarge)
  let restored := send && mayRecall false marker
  let afterBlank := restored && !mayRecall restored marker && spare
  let sends := send.toNat + restored.toNat + afterBlank.toNat
  -- Main HTTP, receipts, automatic summary eligibility, restorations,
  -- requests carrying original assistant evidence and actual archives.
  [sends, sends, (eligible state .automatic).toNat, restored.toNat, restored.toNat, 0]

@[coder_level 1] theorem pinned_no_send : row .checkpoint true false = [0,0,0,0,0,0] := by decide

-- A provider may still reject a locally fitting pinned request. No receipt
-- is delivered, and the overflow cannot authorize a summary or retry.
@[coder_level 1] def remote :=
  let state : Context := ⟨.checkpoint,false,false,false⟩
  [1,0,(eligible state .overflow).toNat,0,0,0]

def cases := ContextPolicies.replay ++
  [row .projected false false, row .projected false true false, row .projected false true] ++
  List.replicate 3 (row .checkpoint true false) ++ List.replicate 3 remote
end Coder.SigilProjection

def Coder.sigilProjection := SigilProjection.cases
