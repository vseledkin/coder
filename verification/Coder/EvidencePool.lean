import Coder.System.Levels
/-! A producer owns a bundle of named outputs. Work can finish in any order;
publication follows the plan, and the pool reserves extra slots for nested jobs.
OS scheduling and the independence of the actual producers are tested assumptions. -/
namespace Coder.EvidencePool

@[coder_level 0] def extra (cost : List Nat) : Nat := (cost.map (· - 1)).sum

@[coder_level 0] private theorem reservation (live plan : List Nat) (sub : live.Sublist plan) :
    live.sum ≤ live.length + extra plan := by
  induction sub with
  | slnil => simp [extra]
  | cons a _ ih => simp [extra] at *; omega
  | cons_cons a _ ih => simp [extra] at *; omega

@[coder_level 0] theorem bounded (live plan : List Nat) (workers : Nat) (sub : live.Sublist plan)
    (active : live.length ≤ workers) (reserved : workers + extra plan ≤ 10) :
    live.sum ≤ 10 := by
  have := reservation live plan sub
  omega

-- With unique output owners and deterministic results, gathering by owner
-- recovers the serial receipt, including its order and multiplicity.
theorem serial_equivalent {α : Type} (plan : List Nat) (produce : Nat → α)
    (finished report : List (Nat × α))
    (ran : finished.Perm (plan.map (fun i => (i, produce i))))
    (gathered : report.Perm finished) (order : report.map Prod.fst = plan) :
    report.map Prod.snd = plan.map produce := by
  rw [← order, List.map_map]
  apply List.map_congr_left
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ((gathered.trans ran).mem_iff.mp hx)
  rfl

@[coder_level 0] def slots := [4,3,1,1,1,1,1,1,1,1,1,1,1,1]

@[coder_level 0] theorem five_workers (live : List Nat) (sub : live.Sublist slots) (n : live.length ≤ 5) :
    live.sum ≤ 10 := bounded live slots 5 sub n (by decide)

-- Full: primary + 17 companions. Sigil replay: primary, graph, frames.
@[coder_level 0] def runs : List (List Nat) := [slots, [18,1,1,1,3,1,1,1,1,1,1,1,1,1]]

-- Serial and two uneven groupings of the trajectory example's test inputs.
@[coder_level 0] def fixtureOrder : List (List Nat) := List.replicate 3 [7,4,7,2,5,1,3]

end Coder.EvidencePool
