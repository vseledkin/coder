import Coder.CheckpointRisk

/-! Published tiers in integer microdollars per token. Cache samples are
measured; fully warm later demand is a hypothesis of the checkpoint policy,
not an observation. Rust reports picodollars at this boundary. -/
namespace Coder.TierCrossing
open ProviderCache CheckpointRisk

@[coder_level 0] def rates (longOutput n : Nat) : List Int :=
  if n > 512 then [20,2,24,40,longOutput] else [10,1,12,20,40]

@[coder_level 1] def request (longOutput n : Nat) (hits : Option Nat) (w e out : Nat) : Request :=
  ⟨n,hits,w,e,out,rates longOutput n⟩

@[coder_level 1] theorem split_price (l n h w e out : Nat) :
    charge (request l n (some h) w e out) =
      if n > 512 then quote n h w e out [20,2,24,40,l]
      else quote n h w e out [10,1,12,20,40] := by
  by_cases long : n > 512 <;> simp [charge,request,rates,long]

-- The sample disappears on a malformed split, not on an absent read count.
@[coder_level 2] def sample (n : Nat) (hits : Option Nat) (w e : Nat) :=
  let q := request 60 n hits w e 2
  let valid := (Pricing.split ⟨n,hits.getD 0,w,e⟩).isSome
  let amount := meter q
  [n, valid.toNat, (valid && hits.isSome).toNat, if valid then hits.getD 0 else 0,
    if valid then w else 0, amount.isSome.toNat, amount.getD 0 * 1000000]

@[coder_level 1] def branch (l n hits out : Nat) : Branch :=
  ⟨request l n (some hits) 0 0 out,request l n (some n) 0 0 out⟩

-- Evaluate input-only estimates separately: a fixed number of output tokens
-- need not have the same price in the two branches.
@[coder_level 3] def comparison (l out : Nat) : Option (List Nat) := do
  let keep := branch l 513 384 out
  let reset := branch l 512 0 out
  let f := costs keep reset
  let tails := [0,1,7]
  let amounts := [← charge {keep.first with output := 0}, ← charge {reset.first with output := 0},
    ← charge keep.first, ← charge keep.later, ← charge reset.first, ← charge reset.later,
    ← f .keep tails, ← f .reset tails, ← downside f tails]
  return [l,out] ++ amounts.map (· * 1000000) ++
    [(accept f tails 0).toNat,(accept f tails 1).toNat]

@[coder_level 3] theorem reversal :
    let fixed := costs (branch 40 513 384 100) (branch 40 512 0 100)
    let changed := costs (branch 60 513 384 100) (branch 60 512 0 100)
    let tails := [0,1,7]
    forecast 513 (some 384) 0 512 (rates 40 513) (rates 40 512) = false ∧
    forecast 513 (some 384) 0 512 (rates 60 513) (rates 60 512) = false ∧
    accept fixed tails 0 = false ∧ accept changed tails 0 = true ∧
    accept fixed tails 1 = false ∧ accept changed tails 1 = true := by decide

-- A fixed horizon can mask the reversal: economic always uses [7],
-- while hybrid weights the supplied samples with a downside penalty.
@[coder_level 3] theorem horizons :
    let keep := fun l => branch l 513 384 100
    let reset := fun l => branch l 512 0 100
    let tails := [0,1,7]
    native .economic false 0 (keep 40) (reset 40) tails = true ∧
    native .economic false 0 (keep 60) (reset 60) tails = true ∧
    native .hybrid false 0 (keep 40) (reset 40) tails = false ∧
    native .hybrid false 0 (keep 60) (reset 60) tails = true := by decide

@[coder_level 2] theorem distinct :
    sample 511 none 0 0 = [511,1,0,0,0,1,5190000000] ∧
    sample 511 (some 0) 0 0 = [511,1,1,0,0,1,5190000000] ∧
    sample 513 (some 384) 25 26 = [513,0,0,0,0,0,0] ∧
    charge (request 60 511 none 0 0 2) = none := by decide

end Coder.TierCrossing

open Coder.TierCrossing in
@[coder_level 3] def Coder.tierCrossing :=
  [sample 511 (some 384) 25 5, sample 512 (some 384) 25 5, sample 513 (some 384) 25 5,
   sample 511 none 0 0, sample 511 (some 0) 0 0, sample 513 (some 384) 25 26] ++
   [(40,0),(60,0),(40,100),(60,100)].map fun (l,out) => (comparison l out).getD []
