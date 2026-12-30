import Coder.System.Delivery

/-! L4 fixtures. Run the first delivery window of the reviewed Full graph
or one changed edge. Visit IDs count *all* graph nodes, not just callbacks.
No assertion here identifies a logical ticket with a runtime visit. -/
namespace Coder.System.Delivery.Replay
open Session

@[coder_level 1] structure Capture where
  id : Nat := 0
  visits : List Nat := []
  callbacks : List Nat := []
  failed : Bool := false

-- Seven intervening nodes between turn and ask: edit, budget, drain,
-- gate, progress, context, fit. Five between ask and final: prior, decode,
-- accept, classify, finish. OpenSession occupies the first visit.
@[coder_level 1] def mark (s : Capture) (site : Nat) (r : Result) : Capture :=
  let id := s.id + 1 + (if site = 4 ∧ r = .sent then 7 else 0)
  let failed := r == .stale
  let notify := !failed && r != .limit && r != .revoked
  ⟨id,s.visits ++ [site,id,(!failed).toNat],
    s.callbacks ++ (if notify then [site] else []),s.failed || failed⟩

@[coder_level 0] def site : Action → Nat
  | .finish .. => 1 | .deliver .. => 2 | .beginTurn => 3 | .ask => 4 | .exhaust => 5

@[coder_level 0] def schedule (i : Nat) : List Action :=
  let finishView := Action.finish 1 1
  let queue := Action.deliver 0
  match i with
  | 0 => [finishView,queue,.beginTurn,.ask]
  | 3 => [queue]
  | 4 => [finishView,queue,queue]
  | 5 => [finishView,queue,.ask]
  | 6 => [finishView,finishView]
  | 7 => [finishView,.exhaust,queue]
  | 8 => [finishView,.deliver 1]
  | _ => [finishView,queue]

@[coder_level 2] def window (c : Config) (w : Window) (s : Capture) (actions : List Action) :=
  let start := {s with id := s.id + 5}
  let endState := actions.foldl (fun (p,acc) op =>
    -- The foreign handle comes from a second OpenSession, not the first turn.
    let acc := if op = .deliver 1 then
      {acc with id := acc.id + 1, visits := acc.visits ++ [6,acc.id+1,1]} else acc
    let (out,next) := applyAction c w p op
    (next, mark acc (site op) out)) (Phase.pending,start)
  endState.2

def row (i : Nat) : List Nat :=
  let limit := if i = 1 then 1 else 2
  let cfg := config limit
  let first := answer limit (i == 2)
  let start := mark (mark {id := 1} 3 .began) 4 .sent
  let r := window cfg first start (schedule i)
  let r := if r.callbacks.count 4 = 2 then
      let next := advance cfg true {state := first.session} (measured .progress)
      window cfg ⟨next.state,2⟩ r [.finish 2 2,.deliver 0]
    else r
  [i,(!r.failed).toNat,r.callbacks.count 4,r.callbacks.count 2] ++ r.visits ++ [0] ++ r.callbacks

end Coder.System.Delivery.Replay

def Coder.deliveryWindow := (List.range 9).map System.Delivery.Replay.row
