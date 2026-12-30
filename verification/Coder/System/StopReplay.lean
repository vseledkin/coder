import Coder.System.StopOrder
import Coder.System.DirtyReplay

/-! Native returned error, no partial stream, untouched generation and
successful later writes. Ordered journal digits are separate from the
transcript: a completed visible message is not another partial item. -/
namespace Coder.System.StopOrder.Replay
open Recovery DirtyRefresh.Replay

@[coder_level 1] def items (visible noted : Bool) (d : Disk) : Nat :=
  let xs := if d.billing.merged == 0 then 1 else if visible then 1234 else 134
  if noted then 10*xs + 5 else xs

@[coder_level 3] def row (i k : Nat) (d : Disk) (prev resultCalls : Nat) (events : List Nat) : List Nat :=
  let cancel := i % 2 == 1
  let visible := decide (i >= 2)
  let check := k == 3
  let idle := k >= 4
  let restored := events.count 9 > 0
  let stateCode := if !idle || (restored && resultCalls == 0) then 1 else if cancel then 3 else 2
  let b := d.billing
  let x := job.receipt.call
  let g := d.session.goal
  let n := b.meter.turns
  let same := d.transcript.generation == job.base.generation
  let seq := items visible (idle && cancel) d
  let ok := n == 1 && b.entries == 1 && b.last == some job.stamp && b.merged == 1 &&
    !d.pending && !b.receipt && g.used == 27 && g.status == .budgetLimited && !d.session.estimated
  [i,k,cancel.toNat,visible.toNat,if idle then 1 else 2,if k == 2 || check then 2 else 1,
   (k == 4).toNat,k-4,check.toNat,(check && cancel).toNat,0,if check then 1+cancel.toNat else 0,
   d.transcript.generation-job.base.generation,stateCode,status g.status,g.budget.getD 0,g.used,
   d.session.estimated.toNat,g.budget.getD 0 - g.used,n,b.meter.calls,0,0,n*x.input,n*x.cached,
   n*5,n*x.output,b.last.getD 0,b.receipt.toNat,d.pending.toNat,(d.pending && same).toNat,0,
   seq,1,(prev == seq).toNat] ++ [1,2,3,4].map (fun a => events.count a) ++
   [0,events.count 5,0,events.count 6,events.count 7,events.count 9,events.count 8,
    if idle then 1+cancel.toNat else 0,resultCalls,b.entries,b.entries,
    events.foldl (fun t a => t*10+a) 0,ok.toNat]

@[coder_level 3] def rows (guarded : Bool) (i : Nat) : List (List Nat) :=
  let cancel := i % 2 == 1
  let visible := decide (i >= 2)
  let d := interrupt job .reserved
  let before := if guarded then reopen job d else d
  let idle := finish cancel before
  let first := reopen job idle
  let second := reopen job first
  let n := idle.billing.meter.calls
  let start := [1,2,3]
  let reply := start ++ (if visible then [4] else [])
  let entered := reply ++ [5]
  let result := entered ++ (if before.repairs > 0 then [7,9] else []) ++
    (if cancel then [6] else []) ++ [8]
  let resumed := result ++ [1] ++ (if first.repairs > idle.repairs then [7,9] else [])
  [row i 0 {d with pending := false} 0 0 start,row i 1 d 1 0 reply,
   row i 2 d 1 0 entered,row i 3 d 1 0 entered,row i 4 idle 1 n result,
   row i 5 idle (items visible cancel idle) n result,
   row i 6 first (items visible cancel idle) n resumed,
   row i 7 second (items visible cancel first) n (resumed ++ [1])]

end Coder.System.StopOrder.Replay

@[coder_level 3] def Coder.consoleReturned := (List.range 4).flatMap (System.StopOrder.Replay.rows true)
