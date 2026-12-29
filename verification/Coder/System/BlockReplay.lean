import Coder.System.Exchanges
import Coder.System.GoalResume

/-! Five physical exchanges in three turns: an early block attempt needs
another reply in the same turn. Only final text earns a continuation.
All prices come from the supplied one-cent provider receipts. -/
namespace Coder.System.BlockReplay
open Lifecycle Exchanges

@[coder_level 1] def attempt : Packet :=
  ⟨GoalResume.billed .progress 1,[.update .blocked]⟩
@[coder_level 1] def text : Packet := ⟨GoalResume.billed .progress 1,[]⟩

@[coder_level 1] structure Trace where
  state : AccountedGoal.Joint
  prompts : List Nat := []
  outcomes : List Nat := []
  journal : Nat := 0
  sent : Nat := 0
  reminders : Nat := 0

@[coder_level 0] def code : Goal.Status → Nat
  | .blocked => 1 | .budgetLimited => 2 | _ => 3

@[coder_level 3] def play (s : Trace) : Trace :=
  let ask : AccountedGoal.Proposal := ⟨none,.dispatch true⟩
  if AccountedGoal.result s.state ask ≠ .sent then s else
  let held := AccountedGoal.advance s.state ask
  match held.localState.goal with
  | none => s
  | some g =>
    let w : Window := ⟨g,held.meter⟩
    let after := pay w attempt
    let error := (batch g attempt).rejected != 0
    let more := error && after.goal.status == .active
    let xs := if more then [attempt] else []
    let last := if more then text else attempt
    let t := (xs ++ [last]).foldl pay w
    let done := receive decode held.localState (logical held.localState g xs last)
    let room := g.budget.getD 0 - g.used
    let prompt := if g.turn == 1 then [room] else [g.turn, room]
    {state := ⟨done.2,t.meter⟩,prompts := s.prompts ++ prompt,
     outcomes := s.outcomes ++ [if error then 0 else code after.goal.status],
     journal := s.journal + (xs ++ [last]).length, sent := s.sent + (t.meter.bill.calls - w.meter.bill.calls),
     reminders := s.reminders + (decide (g.turn ≠ 1)).toNat}

@[coder_level 3] def drive (s : AccountedGoal.Joint) (journal : Nat) (cmd : Command) : Trace :=
  let req : AccountedGoal.Proposal := ⟨none,.command cmd {}⟩
  let seed : Trace := {state := AccountedGoal.advance s req,journal}
  if AccountedGoal.result s req = .started then play (play (play seed)) else seed

@[coder_level 4] def row (graph : Bool) (budget n : Nat) (s : Trace) : List Nat :=
  let m := s.state.meter.bill
  let g := s.state.localState.goal
  [graph.toNat,budget,n,s.sent] ++ s.prompts ++ s.outcomes ++
    [(g.map fun a => code a.status).getD 0,m.calls,used s.state.localState,m.cost / 10000000,
     s.journal,s.reminders,(graph && s.sent != 0).toNat]

@[coder_level 4] def rows (graph : Bool) (budget : Nat) :=
  let first := drive (AccountedGoal.start 17) 0 (.replace ⟨1,19⟩ (some budget) .plain)
  let saved := AccountedGoal.advance first.state ⟨none,.stop false⟩
  let opened := AccountedGoal.advance saved ⟨none,.reopen⟩
  let status := AccountedGoal.advance opened ⟨none,.command .inspect {}⟩
  let second := drive (AccountedGoal.advance status ⟨none,.reopen⟩) first.journal .resume
  [row graph budget 1 first,row graph budget 2 second]

end Coder.System.BlockReplay

@[coder_level 4] def Coder.goalBlocker := [false,true].flatMap fun graph =>
  [271,270].flatMap (System.BlockReplay.rows graph)
