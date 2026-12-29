import Coder.System.LifeReplay

/-! Two-row, unfiltered, single-selection replacement prompt. Navigation
alone is not consent. Every invocation starts at Keep. The spending check
uses the existing session bill even when confirmation grants replacement. -/
namespace Coder.System.Confirmation
open Lifecycle AccountedGoal

@[coder_level 0] inductive Move | up | down
@[coder_level 1] def selection (moves : List Move) : Bool :=
  moves.foldl (fun _ m => match m with | .up => false | .down => true) false

@[coder_level 1] structure Dialog where
  moves : List Move
  enter : Bool
  text : Text
  budget : Nat

@[coder_level 1] def choice (d : Dialog) : Choice :=
  if d.enter && selection d.moves then .confirm else .keep

@[coder_level 2] def proposal (cap : Option Nat) (d : Dialog) : Proposal :=
  ⟨cap,.command (.replace d.text (some d.budget) (choice d)) {}⟩

@[coder_level 3] theorem requires_both (s : Joint) (cap : Option Nat) (d : Dialog)
    (old : s.localState.goal.any (·.status != .complete) = true)
    (yes : result s (proposal cap d) = .started) :
    d.enter ∧ selection d.moves ∧ allowed s.meter cap := by
  have auth := admission s _ (.inl yes)
  simp only [proposal,result,authorize,apply] at yes
  have approved := (start_authority _ _ _ yes).2.2.2.2 old
  simp [choice] at approved
  exact ⟨approved.1,approved.2,auth⟩

@[coder_level 3] theorem denied (s : Joint) (cap : Option Nat) (d : Dialog)
    (old : s.localState.goal.any (·.status != .complete) = true)
    (no : ¬ (d.enter ∧ selection d.moves ∧ allowed s.meter cap)) :
    advance s (proposal cap d) = s := by
  have failed : result s (proposal cap d) ≠ .started := fun h => no (requires_both _ _ _ old h)
  refine rejected _ _ _ _ ⟨failed,?_⟩
  simp [result,authorize,apply,command,inFlight,launch]; grind

@[coder_level 1] def script : List Dialog := [
  ⟨[.down,.up],true,⟨2,11⟩,41⟩,⟨[.down],false,⟨3,11⟩,48⟩,⟨[.down],true,⟨4,12⟩,55⟩]

@[coder_level 4] def seed (cap : Option Nat) : Joint :=
  let s := advance (start 17) ⟨cap,.command (.replace ⟨1,13⟩ (some 100) .plain) {}⟩
  (LifeReplay.turn cap {joint := s} (.pause,1)).joint

@[coder_level 4] def observe (graph tight : Bool) (cap : Option Nat) (n : Nat) (s : Joint) :
    List Dialog → List (List Nat)
  | [] => []
  | d :: rest =>
    let a := proposal cap d
    let v := result s a
    let next := advance s a
    let sample : LifeReplay.Sample := {joint := next}
    let t := if v = .started then LifeReplay.turn cap sample (.complete,2) else sample
    let unchanged := decide (s.localState = t.joint.localState) && s.meter.bill.calls == t.joint.meter.bill.calls
    let admission := match t.first with
      | none => [0,0,0,0]
      | some h => [t.rooms[0]?.getD 0,used h.localState] ++ LifeReplay.bill h
    let goal := match t.joint.localState.goal with
      | none => [0,0,0,0]
      | some g => [g.objective,LifeReplay.status g.status,g.used,g.budget.getD 0]
    let row := [graph.toNat,tight.toNat,n,(selection d.moves).toNat,(decide (v = .preflight)).toNat,
      unchanged.toNat,t.rooms.length] ++ admission ++ goal ++ LifeReplay.bill t.joint
    row :: observe graph tight cap (n+1) t.joint rest

@[coder_level 4] theorem witnesses :
    let cap := some 10000000
    let s := seed cap
    let yes : Dialog := ⟨[.down],true,⟨4,12⟩,55⟩
    result s (proposal cap yes) = .preflight ∧
    result s (proposal none {yes with enter := false}) = .kept ∧
    result s (proposal none {yes with moves := []}) = .kept ∧
    result s (proposal none yes) = .started := by exact ⟨rfl,rfl,rfl,rfl⟩

end Coder.System.Confirmation

@[coder_level 4] def Coder.goalConfirmation := [false,true].flatMap fun graph =>
  [false,true].flatMap fun tight =>
    let cap := some (if tight then 10000000 else 30000000)
    System.Confirmation.observe graph tight cap 1 (System.Confirmation.seed cap) System.Confirmation.script
