import Coder.System.Levels
import Coder.Sigil.Repair

/-! A completed exchange, a fresh CLI facing a transport rejection, and a
third process submitting a new prompt. Each accepted answer has one posting.
Rejection itself has none. No other transport retries occur in this profile. -/
namespace Coder.SigilHistory
open SigilRepair

@[coder_level 0] inductive Entry | original | prior | edited | followup | repaired
  deriving DecidableEq

@[coder_level 0] def accepted := [Entry.original, .prior]

-- Removing the current attachment preserves the edit. Restoring the accepted
-- checkpoint instead preserves the answer that preceded the edit.
@[coder_level 1] def retained (action : Decision) : List Entry :=
  if action == .strip then [.edited] else accepted

@[coder_level 1] def history (action : Decision) (ok : Bool) :=
  retained action ++ [.followup] ++ (if ok then [.repaired] else [])

@[coder_level 1] theorem prompt_once (a : Decision) (ok : Bool) :
    (history a ok).count .followup = 1 ∧
    (history a ok).count .prior = (a != .strip).toNat ∧
    (history a ok).count .repaired = ok.toNat := by
  cases a <;> cases ok <;> decide

@[coder_level 1] def nextTurn (a : Decision) := a == .restore || a == .strip

@[coder_level 1] def resend (a : Decision) (spare : Bool) :=
  a == .resend || (nextTurn a && spare)

@[coder_level 1] theorem exhausted (w : World) (f : Fault) :
    resend (choose w f) false = true ↔ f = .reasoning ∧ w.encrypted ∧ ¬w.retried := by
  cases f <;> simp [resend, choose] <;> split <;> simp_all <;> split <;> simp_all

@[coder_level 3] theorem restore_or_strip (w : World) (edit : w.edited) (image : w.image) (ok : Bool) :
    (history (choose w (.image 400)) ok).count .prior = 1 ∧
    (history (choose w (.image 422)) ok).count .prior = 0 := by
  rw [(prompt_once _ _).2.1, (prompt_once _ _).2.1]
  simp [choose, edit, image]

-- Three invocations each admit one initial outer turn. Only a successful
-- repair attempt adds a billed answer between the two control exchanges.
@[coder_level 3] def row (w : World) (fault : Fault) (spare repeatFault : Bool) :=
  let a := choose w fault
  let send := resend a spare
  let ok := send && !repeatFault
  let items := history a ok
  let status := if ok then 0 else if nextTurn a && !spare then 2 else 1
  [status, 3 + send.toNat, 3 + (nextTurn a && spare).toNat, 2 + ok.toNat,
   (a == .resend).toNat, (a == .restore).toNat, (a == .strip).toNat,
   items.count .prior, items.count .followup, items.count .repaired]

end Coder.SigilHistory

open Coder.SigilHistory in
@[coder_level 3] def Coder.sigilHistory :=
  let r : SigilRepair.World := {encrypted := true}
  let e : SigilRepair.World := {edited := true, image := true}
  [row r .reasoning false false, row r .reasoning false true,
   row e .input true false, row e .input false false, row e (.image 400) true false,
   row e (.image 422) true false, row e (.image 422) false false]
