import Coder.System.Levels
import Coder.SemanticMemory

/-! One-call structured-context trial. Journal IDs bind the order and identity
of fixture records, not the truth of their natural-language descriptions. -/
namespace Coder.MemoryTrial
open SemanticMemory

@[coder_level 0] inductive View | full | latest | slice | core | tail
  deriving DecidableEq

@[coder_level 0] def views := [View.full, .latest, .slice, .core, .tail]

-- A full history is chronological. Projected views preserve that order.
def render (view : View) (events : List Fact) (rev : Nat) : List Fact :=
  let live := current rev (ledger events)
  match view with
  | .full => events
  | .tail => events.drop (events.length - 4)
  | _ =>
    let selected := if view = .latest then live else project (view == .core) live
    events.filterMap fun f => (selected f.key).filter (·.value == f.value)

@[coder_level 0] def trial : List Fact := [
  ⟨.rule, .constraint, 1, false, [], none⟩,
  ⟨.goal, .objective, 2, false, [.tests, .shipping], none⟩,
  ⟨.tests, .observation, 3, true, [], some 1⟩,
  ⟨.trace, .reference, 4, true, [], some 1⟩,
  ⟨.source, .reference, 5, false, [], some 2⟩,
  ⟨.budget, .decision, 6, false, [], none⟩,
  ⟨.price, .observation, 7, false, [], none⟩,
  ⟨.price, .observation, 8, false, [], none⟩,
  ⟨.shipping, .observation, 9, true, [.budget, .price], none⟩,
  ⟨.tests, .observation, 10, true, [.source], some 2⟩,
  ⟨.scratch, .hypothesis, 11, true, [], none⟩]

@[coder_level 0] def required : List Key := [.rule,.goal,.source,.budget,.price,.shipping,.tests]
def snapshot (v : View) := current 2 (ledger (render v trial 2))

set_option maxHeartbeats 2000000 in
theorem trial_agreement :
    (views.map fun v => readIds (snapshot v) required) =
    List.replicate 4 (some [1,2,5,6,8,9,10]) ++ [none] := by decide

-- A loop with a missing dependency cannot be repaired by inventing a value.
@[coder_level 0] def cycle : List Fact := [
  ⟨.goal,.pending,12,false,[.source],none⟩,
  ⟨.source,.reference,13,true,[.goal,.price],none⟩]

theorem missing : readIds (ledger (render .core cycle 2)) [.goal,.source,.price] = none := by decide

-- Ground truth for the masked expressions uses the existing pricing model.
@[coder_level 0] def charges := [Pricing.split ⟨83,22,38,19⟩, Pricing.split ⟨9,8,3,1⟩, Pricing.split ⟨9,0,3,4⟩]

@[coder_level 1] def quotes (qty limit days : Nat) : List (Nat × Nat) :=
  [(1,10 + 12*qty,4), (2,4 + 11*qty,5), (3,6 + 13*qty,3)].filterMap fun (id,total,eta) =>
    if total ≤ limit ∧ eta ≤ days then some (id,total) else none

@[coder_level 1] theorem answers : charges = [some [23,22,19,19], none, none] ∧
    quotes 11 160 4 = [(1,142),(3,149)] ∧ 142 < 149 := by decide

-- Core and detail presence at the serialized prompt boundary, in wire order.
@[coder_level 0] def receipt (fs : List Fact) := fs.flatMap fun f => [f.value, f.detail.toNat]

def observations := (views.map fun v => receipt (render v trial 2)) ++
  [receipt (render .core cycle 2), receipt (render .slice [] 2)] ++
  (charges.map fun v => v.getD []) ++ [(quotes 11 160 4).flatMap fun (id, cost) => [id,cost]]
end Coder.MemoryTrial

def Coder.semanticReplay := Coder.MemoryTrial.observations
