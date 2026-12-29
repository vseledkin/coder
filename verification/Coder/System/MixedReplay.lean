import Coder.System.QuotedPart
import Coder.System.SummarySignal

/-! One automatic summary retry inside a live goal. Trace turns advance
on the preceding model answer; only main charges advance the saved turn.
Use the first terminal callback, not the last script element or a supplied
estimate. Reopening here observes the saved ledger without a new event. -/
namespace Coder.System.MixedReplay
open SummaryIntent SummarySignal
open Session (Receipt)

@[coder_level 0] def sample (mode : Nat) : ProviderCache.Request :=
  ⟨200,if mode == 0 then some 0 else if mode == 1 then none else some 191,
   10,0,16,ActiveReplay.tariff⟩

@[coder_level 1] def part (mode : Nat) := QuotedPart.receipt (sample mode) 30000
@[coder_level 0] def intent : Intent := ⟨⟨2,26,71⟩,⟨none,true⟩⟩
@[coder_level 1] def script (mode : Nat) : List Packet :=
  [⟨.bare 429,true⟩,⟨.report 200 (part mode) true,false⟩]
@[coder_level 3] def start (budget : Nat) : State := {joint := ActiveReplay.beginState budget}
@[coder_level 3] def actions (mode budget : Nat) := inputs (start budget) intent 1 (script mode)
@[coder_level 3] def settled (mode budget : Nat) := execute (start budget) (actions mode budget)

@[coder_level 1] def debit (post turn stamp : Nat) (r : Receipt) :=
  [post,turn,stamp,r.call.input,r.call.cached,(r.sample.map (·.written)).getD 0,r.call.output,
   r.cacheMeasured.toNat,r.call.counted.toNat,r.call.quote / 1000,r.charge.getD 0 / 1000]

@[coder_level 4] def row (graph : Bool) (mode budget cut : Nat) : List Nat := Id.run do
  let s := start budget
  let u := settled mode budget
  let some (id,r) := (charges u.closed).head? | return []
  let visits := (flight intent.stamp 1 (script mode)).visits.length
  let job := ActiveReplay.main u.joint ⟨ActiveReplay.last,[.update .complete]⟩
  let gate := SummaryGuard.check graph s.joint u.joint job
  let t := MultiWindow.step u.joint (.turn job)
  let saved := if cut < 3 then s.joint else if cut == 3 then u.joint else t
  let b := saved.meter.bill
  let some goal := saved.localState.goal | return []
  let status := match goal.status with
    | .active => 1 | .complete => 2 | .budgetLimited => 3 | .usageLimited => 4 | _ => 0
  let prior := EstimatedTrail.gap ActiveReplay.first
  let est := EstimatedTrail.scan s.joint prior (EstimatedTrail.trail s (actions mode budget))
  let estimated := if cut < 3 then prior else est || (cut > 3 &&
    (MultiWindow.receipts u.joint (.turn job)).any EstimatedTrail.gap)
  let posts := 1 + visits + gate.dispatched.toNat
  let turn := s.joint.localState.issued
  let wire := match cut with
    | 1 => [1,turn,200,0]
    | 2 => [2,turn+1,429,id]
    | 3 => [1+visits,turn+1,200,id]
    | 4 => [posts,turn+1,200,0]
    | _ => [0,0,0,0]
  let payment := match cut with
    | 1 => debit 1 turn s.joint.meter.bill.calls ActiveReplay.first
    | 3 => debit (1+visits) turn id r
    | 4 => debit posts (turn+1) b.calls ActiveReplay.last
    | _ => List.replicate 11 0
  return [graph.toNat,mode,budget,cut] ++ wire ++ payment ++
    [saved.localState.issued,b.calls,goal.used,estimated.toNat,status,b.priced.toNat,b.complete.toNat,
     b.cost / 1000,b.extra / 1000,b.calls,if cut < 3 then 0 else r.charge.getD 0 * 1000,
     posts,1+gate.prepared.toNat,t.meter.bill.calls,graph.toNat+gate.changed.toNat,
     gate.changed.toNat,visits - 1]

@[coder_level 4] def rows (graph : Bool) (mode budget : Nat) :=
  let cuts := if mode == 2 then [1,2,3,5] else [1,2,3,4,5]
  cuts.map (row graph mode budget)

end Coder.System.MixedReplay

@[coder_level 4] def Coder.goalSummaryMixed := [false,true].flatMap fun graph =>
  [(0,277),(0,278),(1,277),(1,278),(2,278)].flatMap fun (mode,budget) =>
    System.MixedReplay.rows graph mode budget
