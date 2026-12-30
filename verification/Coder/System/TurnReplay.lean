import Coder.System.Turns

/-! Real prompt tags for the bounded foreground fixture. The native loop
and reviewed graph share the same objective and continuation budget. -/
namespace Coder.System.Turns
open Session

@[coder_level 0] def note (g : Goal.State) (budget : Nat) := [g.turn + 1,budget - g.used]

-- A reminder is formed from the preceding settlement, not from the reply it
-- will elicit. It must have strictly positive remaining room.
@[coder_level 3] theorem reminder (c : Config) (s : State) (v : Nat) (xs : List Round)
    (r : Round) (ys : List Round) (budget : Nat) (cap : c.budget = some budget)
    (start : Delivery.Settled c ⟨s,v⟩) (run : Chain c s v (xs ++ r :: ys)) :
    let t := xs.foldl (next c) s
    let used := s.goal.used + (xs.map fun a => a.receipt.amount.getD 0).sum
    t.goal.objective = s.goal.objective ∧ t.goal.budget = some budget ∧ used < budget ∧
      note t.goal budget = [s.bill.calls + xs.length + 1,budget - used] := by
  obtain ⟨first,last⟩ := split c s v xs (r :: ys) run
  obtain ⟨settled,_,calls,_,_,debit,_⟩ := history c s v xs start first
  obtain ⟨goal,_,turn,count,_⟩ := (safe c).reachable settled.1
  have old := ((safe c).reachable start.1).1.1
  cases last with
  | cons view host _ =>
    have active := (admitted c _ r (by rw [view]; exact settled) host).2.1.2.2.2.2.1
    have bound := goal.2.1.trans cap
    have room := goal.2.2 active budget bound
    refine ⟨goal.1.trans old.symm,bound,by rw [← debit]; exact room,?_⟩
    have idle := settled.2.1
    dsimp only at turn count idle
    simp [note,turn,count,idle,calls,debit]

-- Simulate the fixed response policy, not a requested number of sends.
-- Denied advances do not append an offer, a reminder or a debit.
@[coder_level 3] def drive (c : Config) (graph : Bool) (completeAt budget : Nat)
    (acc : Trace × List Nat) (_ : Nat) : Trace × List Nat :=
  let s := acc.1.state
  let action := if s.bill.calls + 1 = completeAt then Goal.Update.complete else .progress
  let t := advance c graph acc.1 (measured action)
  let append := 0 < s.bill.calls && s.bill.calls < t.state.bill.calls
  (t,if append then acc.2 ++ note s.goal budget else acc.2)

def row (graph : Bool) (budget limit completeAt : Nat) :=
  let c := {fixture budget with limit}
  let (t,notes) := (List.range limit).foldl (drive c graph completeAt budget) ({state := initial c},[])
  let s := t.state
  -- Ending the run parks an unfinished active goal; a budget stop wins
  -- over a completion update in the same settlement.
  let status := match (Goal.reopen s.goal).status with
    | .complete => 0 | .budgetLimited => 1 | .paused => 2 | _ => 3
  [graph.toNat,budget,limit,completeAt,t.offers.length,s.bill.calls,s.goal.used,status,
    t.journal.count 20,t.journal.count 30] ++ notes

end Coder.System.Turns

open Coder.System.Turns in
def Coder.systemTurns := [false,true].flatMap fun graph =>
  [row graph 100 4 3,row graph 81 4 3,row graph 81 4 0,
   row graph 100 3 0,row graph 100 2 0,row graph 100 4 1]
