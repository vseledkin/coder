import Coder.System.Levels
import Coder.ProviderCache

/-! Contract for the synthetic usage-repair benchmark. These rates are not a
provider tariff. A checkpoint covers a prefix of the ordered payment journal. -/
namespace Coder.UsageRepair

def price (input : Nat) (reads : Option Nat) (writes extended output : Nat) : Option Nat := do
  let hits ← reads
  ProviderCache.quote input hits writes extended output
    (if input > 128 then [8,2,12,18,20] else [4,1,6,9,12])

theorem missing (i w e o : Nat) : price i none w e o = none := rfl

@[coder_level 0] def restore (total covered : Nat) (journal : List Nat) :=
  total + (journal.drop covered).sum

@[coder_level 0] theorem exactly_once (before after : List Nat) :
    restore before.sum before.length (before ++ after) = (before ++ after).sum := by
  simp [restore]

-- Singleton for a known amount (including zero); empty for an unknown one.
def observations := [
  price 10 (some 6) 0 0 2, price 12 (some 0) 8 3 1, price 9 none 0 0 1,
  price 128 (some 0) 0 0 1, some (restore 18 2 [11,7,13]),
  price 129 (some 80) 25 5 2, price 0 (some 0) 0 0 0,
  price 4 (some 3) 2 0 0, price 5 (some 0) 2 3 0,
  some (restore 0 0 [11,7]), some (restore 18 2 [11,7]),
  price 9 (some 0) 0 0 1, price 127 (some 0) 0 0 1,
  price 14 (some 4) 8 8 3].map Option.toList
end Coder.UsageRepair

def Coder.usageRepair := Coder.UsageRepair.observations
