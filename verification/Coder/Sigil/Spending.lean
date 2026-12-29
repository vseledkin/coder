import Coder.System.Levels
import Coder.Followup
import Coder.SigilCoder

/-! Host admission and an empty-reply retry use the same cumulative ledger.
The fixture supplies provider quotes in cents, not a token tariff. Absence of
usage and a complete but unpriced receipt both leave the total unknown. -/
namespace Coder.SigilSpending
open Spending

@[coder_level 0] structure Receipt where
  quote : Option Nat
  measured : Bool := true

-- Prompt IDs 1 and 2. The extra send for an empty answer belongs to 1.
@[coder_level 1] def retry (cap : Option Nat) (blank : Bool) (s : Session) : Session :=
  if blank then submit cap s ⟨1, some 1⟩ else s

@[coder_level 2] theorem blocked_across_restart (cap : Option Nat) (s : Session) (blank : Bool)
    (blocked : policy cap s.spent ≠ .allow) :
    retry cap blank s = s ∧ submit cap (retry cap blank s) ⟨2, some 1⟩ = s := by
  cases blank <;> simp [retry, submit, blocked]

@[coder_level 1] theorem retry_requires_room (limit : Nat) (s : Session)
    (sent : (retry (some limit) true s).prompts ≠ s.prompts) :
    ∃ total ∈ s.spent, total < limit :=
  safe_history limit [⟨1, some 1⟩] s sent

@[coder_level 1] theorem unpriced_no_retry (limit : Nat) (prior : List Nat) (blank : Bool) :
    retry (some limit) blank ⟨none, prior⟩ = ⟨none, prior⟩ :=
  (blocked_across_restart (some limit) ⟨none, prior⟩ blank (by simp [policy, rules, Pattern.test])).1

@[coder_level 0] def code : Decision → Nat
  | .allow => 0
  | .reached => 1
  | .unknown => 2

@[coder_level 2] def row (cap : Option Nat) (r : Receipt) (blank : Bool) :=
  let first := submit cap ⟨some 0, []⟩ ⟨1, r.quote⟩
  let before := retry cap blank first
  let after := submit cap before ⟨2, some 1⟩
  let admitted := (after.prompts.count 2)
  [if blank then code (policy cap first.spent) else 0, code (policy cap before.spent),
   before.prompts.length, admitted, after.prompts.length, 1 + admitted,
   after.spent.isSome.toNat, r.measured.toNat, r.measured.toNat,
   if r.measured then 8 else 0]

-- The fully rendered answer closes prompt 1. The queued prompt gets a new
-- turn budget but does not get a new spending budget.
def deferred (turn : Agent.Turn) (limit : Nat) (spent : Option Nat) (pending : List Nat) :=
  Followup.dispatch (Followup.admit turn (some limit) spent).status pending

theorem restore_exactly (turn : Agent.Turn) (limit : Nat) (spent : Option Nat)
    (pending : List Nat) (noRoom : ∀ k ∈ spent, limit ≤ k) :
    deferred turn limit spent pending = {restored := pending} :=
  Followup.cost_stop turn pending limit spent noRoom

def terminal (t : Agent.Turn) :=
  let ledger := submit (some 2) ⟨some 0, []⟩ ⟨1, some 2⟩
  let d := deferred t 2 ledger.spent [2]
  [ledger.prompts.length, t.calls, (t.status == .done).toNat,
    d.restored.count 2, d.prompts.flatten.count 2]

end Coder.SigilSpending

def Coder.sigilDeferred :=
  [SigilSpending.terminal (Agent.run 3 false [.answer]),
   SigilSpending.terminal (SigilCoder.advance 3 false {} .answer)]

open Coder.SigilSpending in
@[coder_level 2] def Coder.sigilSpending :=
  let cases : List (Option Nat × Receipt) := [
    (some 2, ⟨some 2, true⟩), (some 2, ⟨some 3, true⟩), (some 2, ⟨some 1, true⟩),
    (some 2, ⟨none, false⟩), (some 2, ⟨none, true⟩), (none, ⟨none, false⟩)]
  cases.flatMap fun (cap, r) => [row cap r false, row cap r true]
