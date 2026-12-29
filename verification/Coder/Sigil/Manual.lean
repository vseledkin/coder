import Coder.System.Levels
import Coder.Sigil.Compaction

/-! Manual retry belongs to the caller, not to a program port. A pending
prompt blocks automation, but does not imply the original attempt was free. -/
namespace Coder.SigilManual
open SigilCompaction

def allowed (manual admitted : Bool) (hash id : Nat) :=
  let ctx : Context := ⟨.full,false,true,false⟩
  admitted && preflight ctx (if manual then .manual else .automatic) [(hash,id)] [hash]

theorem only_caller (manual admitted : Bool) (hash id : Nat) :
    allowed manual admitted hash id = true ↔ manual = true ∧ admitted = true := by
  cases manual <;> cases admitted <;> simp [allowed, preflight, eligible, Billing.automatic]

-- Initial answer, lost summary, refused ordinary response, explicit retry.
-- Physical summaries, reported summaries, lost submissions, ordinary receipts,
-- archives. Unknown cost stays unknown; no financial amount is inferred.
@[coder_level 1] def row (admitted : Bool) :=
  let retry := (allowed true admitted 1 1).toNat
  [1 + retry, retry, 1, 2, retry]
end Coder.SigilManual

@[coder_level 1] def Coder.sigilManual := [SigilManual.row true, SigilManual.row false]
