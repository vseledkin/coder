import Coder.System.ActiveReplay
import Coder.System.RewindReplay

/-! The goal-summary and rewind fixtures report only short writes. Reuse
those exact normalized catalogs on inputs with long writes too. A missing
12-hour price defaults to twice the short rate, not to the short rate.
The explicit override need not exceed the short rate. -/
namespace Coder.WriteDefaults
open ProviderCache

/-- The total write count is inclusive. A changed long rate affects only
    that subset, even when plain, read, short and output rates all differ. -/
@[coder_level 1] theorem difference (n h w e out p r s a b o : Nat)
    (ok : Pricing.Valid ⟨n,h,w,e⟩) :
    ∃ x y, quote n h w e out [p,r,s,a,o] = some x ∧
      quote n h w e out [p,r,s,b,o] = some y ∧ x + e*b = y + e*a := by
  simp [quote,Pricing.estimate,Pricing.valid_split _ ok,Pricing.approved,guard]
  omega

@[coder_level 1] def rates (rewind explicit : Bool) : List Int :=
  let base := if rewind then System.RewindReplay.tariff.rates else System.ActiveReplay.tariff
  if explicit then base.set 3 17 else base

@[coder_level 1] def cost (rewind explicit : Bool) (e : Nat) :=
  charge ⟨11,some 4,3,e,2,rates rewind explicit⟩

@[coder_level 2] theorem default_rates :
    rates false false = [100,10,200,400,300] ∧ rates true false = [10,2,12,24,30] ∧
    cost false false 0 = cost false true 0 ∧ cost true false 0 = cost true true 0 ∧
    cost false false 1 = some 1840 ∧ cost false true 1 = some 1457 ∧
    cost true false 1 = some 156 ∧ cost true true 1 = some 149 ∧
    cost false false 4 = none ∧ cost true true 4 = none := by decide

@[coder_level 2] def row (rewind explicit : Bool) (e : Nat) :=
  let valid := (Pricing.split ⟨11,4,3,e⟩).isSome
  let paid := cost rewind explicit e
  [rewind.toNat,explicit.toNat,e,valid.toNat,paid.isSome.toNat,paid.getD 0 * 1000000]

end Coder.WriteDefaults

@[coder_level 3] def Coder.writeDefaults := [false,true].flatMap fun rewind =>
  [false,true].flatMap fun explicit => [0,1,3,4].map (WriteDefaults.row rewind explicit)
