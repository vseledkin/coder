import Coder.System.Levels
import Coder.ProviderCache

/-! A two-coordinate order on already accounted observations, not a new
pricing formula. A strict improvement is required, so equal points coexist. -/
namespace Coder.Pareto

@[coder_level 0] structure Point where
  cost : Nat
  time : Nat
  passed : Bool

def dominates (a b : Point) :=
  a.passed && a.cost ≤ b.cost && a.time ≤ b.time && (a.cost < b.cost || a.time < b.time)

def optimal (xs : List Point) (p : Point) := p.passed && !xs.any (dominates · p)

theorem sound (xs : List Point) (p : Point) (h : optimal xs p) :
    p.passed ∧ ∀ q ∈ xs, dominates q p = false := by
  simpa [optimal, List.any_eq_true] using h

@[coder_level 0] theorem tie (a b : Point) (c : a.cost = b.cost) (t : a.time = b.time) :
    dominates a b = false := by simp [dominates,c,t]

-- Cache-priced cases exercise mixed trade-offs, cold reads, equal coordinates,
-- failures and single-axis improvements. Missing telemetry never enters a plot.
def examplePoint (reads ms : Nat) (passed : Bool) : Point :=
  let quote := ProviderCache.quote 10 reads 0 0 1 [4,1,6,9,12]
  ⟨quote.getD 0,ms,passed && quote.isSome⟩

@[coder_level 2] def observations :=
  let points := [examplePoint 0 2 true, examplePoint 4 4 true,
    examplePoint 4 4 true, examplePoint 0 3 true, examplePoint 3 4 true,
    examplePoint 10 1 false, examplePoint 0 6 true]
  points.map fun p => [p.cost,p.time,p.passed.toNat,(optimal points p).toNat]
end Coder.Pareto

@[coder_level 2] def Coder.paretoFront := Coder.Pareto.observations
