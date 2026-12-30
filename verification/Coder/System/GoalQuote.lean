import Coder.System.Replay
import Coder.Pricing

/-! Local Responses fixture: measured cache reads, included short and extended
writes, one published rate tier. Pricing.call accepts microdollars; the session
ledger and its cap use nanodollars. A quote is not an additional charge. -/
namespace Coder.System.GoalQuote
open Session

@[coder_level 0] def config : Config := {fixture 100 with cap := some 40000000}

@[coder_level 1] def receipt (extended : Nat) (reported : Option Nat) (update : Goal.Update) : Receipt :=
  let counts : Pricing.Counts := ⟨100,80,5,extended⟩
  let priced := Pricing.call (some counts) 7 [100,10,200,400,300] reported
  { counts := some counts, output := some 7, charge := priced.charge, update,
    quote := reported.map (· * 1000) }

@[coder_level 2] def first (graph : Bool) (q : Nat) :=
  advance config graph {state := initial config} (receipt 2 (some q) .progress)

@[coder_level 2] theorem reachable (graph : Bool) (q : Nat) :
    Reachable (machine config) (first graph q).state := by
  apply advance_reachable
  exact .start ⟨rfl,by simp [config,fixture,Admissible,Option.mem_def]⟩

-- A larger quote can close admission without changing tokens or the subtotal.
@[coder_level 3] theorem witnesses :
    let below := (first false 30000).state
    let equal := (first true 40000).state
    below.goal = equal.goal ∧ below.goal.used = 27 ∧ below.goal.status = .active ∧
    below.bill.cost = equal.bill.cost ∧ below.bill.cost = 5800000 ∧
    (ticket config below).isSome = true ∧ (nativeTicket config below).isSome = true ∧
    (ticket config equal).isSome = false ∧ (nativeTicket config equal).isSome = false := by
  decide

def row (graph : Bool) (q : Nat) : List Nat :=
  let start := first graph q
  let done := advance config graph start (receipt 0 none .complete)
  let b := done.state.bill
  [graph.toNat,q,start.state.bill.cost / 1000,done.offers.length,b.calls,done.state.goal.used,
   b.cost / 1000,b.extra / 1000,(done.state.goal.status == .complete).toNat]

end Coder.System.GoalQuote

def Coder.goalQuoteBoundary := [false,true].flatMap fun graph =>
  [30000,40000,50000].map (System.GoalQuote.row graph)
