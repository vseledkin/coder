import Coder.System.PendingDraft

namespace Coder.System.PendingInputs
open Session

-- The four scenarios are external inputs, not reported output counts.
@[coder_level 0] inductive Case | abort | stopTool | text | textStop deriving DecidableEq

@[coder_level 0] def Case.arrivals : Case → List Input
  | .abort | .stopTool => [.cancel]
  | .text => [.enqueue]
  | .textStop => [.enqueue,.cancel]

def row (graph : Bool) (k : Case) : List Nat :=
  let c := fixture 100
  let start := initial c
  let grant := if graph then ticket c start else nativeTicket c start
  let wait := grant.map (dispatched start) |>.getD start
  let w := latched wait k.arrivals
  let goalReply := measured .progress
  let tool := k == .stopTool || k == .textStop
  let stamp := tool && w.pending
  let run := if k == .abort then (exitRun w []).state
    else (step c w (.post (fresh c start) goalReply)).getD w
  let reminder := if graph then (ticket c run).isSome else (nativeTicket c run).isSome
  let parkedState := {run with goal := Goal.reopen run.goal}
  let draft := if w.queued then [Draft.Part.text 44] else []
  let out := routeDraft parkedState draft
  let follow := (!out.ordinary.isEmpty).toNat
  let ordinaryReply : Receipt := ⟨some ⟨12,4,2,0⟩,some 3,none,.progress,none,true⟩
  let final := ordinary parkedState out ordinaryReply
  [graph.toNat,k.ctorIdx,wait.tickets.used.length,w.bill.calls,stamp.toNat,w.queued.toNat,
   (!out.editor.isEmpty).toNat,wait.tickets.used.length + follow,run.bill.calls,final.goal.used,
   (final.goal.status == .paused).toNat,run.cancelled.toNat,reminder.toNat,1 + follow,
   final.bill.calls,run.bill.calls + follow]

end Coder.System.PendingInputs

open Coder.System.PendingInputs in
def Coder.goalPending : List (List Nat) :=
  [false,true].flatMap fun graph => [.abort,.stopTool,.text,.textStop].map (row graph)
