import Coder.System.VisitBridge

/-! Predictions for the live Full foreground observer. Use the admission-order
report to schedule the nested observer events, then sample host and wire state
inside the corresponding dispatch. Native has no synthetic visit handles. -/
namespace Coder.System.VisitReplay
open Session VisitBridge

@[coder_level 0] def sites := ["open","turn","edit","budget","drain","gate","auto","measure","recheck",
  "progress","context","fit","ask","prior","decode","accept","classify","reserve","tools","finish","final","queue"]
@[coder_level 0] def outcomes := ["ready","allowed","probe","fits","done","returned","drained","valid",
  "final","tools","durable","completed","delivered"]

@[coder_level 1] structure Sample where
  state : State
  items : Nat := 1
  starts : Nat := 0
  reminders : Nat := 0
  attempts : Nat := 0
  accepted : Nat := 0
  billed : Nat := 0

@[coder_level 0] def fields (p : Nat) (s : Sample) : List Nat :=
  let k := s.state.bill.calls
  let g := s.state.goal
  let status := match g.status with
    | .active => 1 | .budgetLimited => 2 | .complete => 3 | .paused => 4 | _ => 0
  [1,1,k+s.reminders,s.items,s.starts,k,k,k,g.used,s.reminders,status,
   if p = 9 then 2 else (k != 0).toNat,s.attempts,s.accepted,s.billed]

@[coder_level 0] def point (e : Option Entry) (p result : Nat) (s : Option Sample) :=
  let address := match e with
    | none => [0,0,0]
    | some v => [sites.idxOf v.site + 1,v.id,v.frame]
  p :: address ++ [result] ++ match s with
    | none => List.replicate 15 0
    | some sample => fields p sample

@[coder_level 0] def enter (e : Entry) := point (some e) 1 0 none
@[coder_level 0] def leave (e : Entry) := point (some e) 2 (outcomes.idxOf e.outcome + 1) none

@[coder_level 0] abbrev Samples := List (Nat × Nat × Sample)

@[coder_level 2] def visits (graph : Bool) (host : String → Samples) : List Entry → List (List Nat)
  | [] => []
  | e :: rest =>
    let body := (host e.site).map fun (p,r,s) => point (if graph then some e else none) p r (some s)
    let rows := if !graph then body else if e.site == "auto" then [enter e]
      else if e.site == "measure" then [enter e,leave e,leave (root e.frame "auto" "done")]
      else enter e :: body ++ [leave e]
    rows ++ visits graph host rest

@[coder_level 0] structure Schedule where
  budget : Nat
  limit : Nat := 3
  retry : Bool := false
  completeAt : Option Nat := none

@[coder_level 0] def schedules : List Schedule :=
  [{budget:=54},{budget:=27},{budget:=100,limit:=1},{budget:=54,retry:=true},
   {budget:=100,completeAt:=some 2},{budget:=100,completeAt:=some 1}]

@[coder_level 1] def queue (graph room more : Bool) (paid saved : Sample) : Samples :=
  if graph then
    if !room then []
    else [(11,0,paid),(14,0,paid)] ++
      (if more then [(16,0,saved),(12,0,saved)] else [(15,0,paid),(13,0,paid)])
  else if more then [(14,0,paid),(16,0,saved)] else [(17,0,paid)]

-- End the predictions at two successful calls. Never infer a second logical
-- ticket from the repeated physical attempt. The peer samples precede receipt.
@[coder_level 4] def turns (graph : Bool) (plan : Schedule) (c : Config) (n : Nat) (s : Sample) :
    Nat → List (List Nat)
  | 0 => []
  | fuel+1 =>
    let k := s.starts + 1
    let tool := plan.completeAt == some k
    let retry := plan.retry && k == 1
    let started := {s with starts := k}
    let attempt := {started with attempts := s.attempts + 1}
    let sent := {attempt with attempts := attempt.attempts + retry.toNat}
    let received := {sent with accepted := sent.attempts}
    let reply := measured (if tool then .complete else .progress)
    let t := (advance c graph {state := s.state} reply).state
    let paid := {received with state := t, billed := received.accepted, items := s.items + 1 + tool.toNat}
    let more := if graph then SigilGoal.signal t.goal (gate c t) else SigilGoal.allowed t.goal (gate c t)
    let saved := {paid with items := paid.items + 1, reminders := paid.reminders + 1}
    let host : String → Samples := fun site => match site with
      | "turn" => [(5,if graph then 0 else k,s)]
      | "context" => [(6,0,started)]
      | "ask" => [(7,0,started)] ++ (if retry then [(18,503,attempt)] else []) ++
          [(18,200,sent),(8,0,received)]
      | "finish" => [(9,if tool then 2 else 1,paid)]
      | "final" => [(10,0,paid)]
      | "queue" => queue graph (decide (t.bill.calls < c.limit)) more paid saved
      | _ => []
    let finish := n + 17 + 2 * tool.toNat
    let rows := visits graph host (before n ++ after (n+12) tool ++ closeView finish more)
    let idle := {paid with state := {t with goal := Goal.reopen t.goal}}
    rows ++ if more then turns graph plan c (finish+2) saved fuel else
      (if graph then [point none 19 1 (some paid)] else []) ++ [point none 20 1 (some idle)]

@[coder_level 4] def history (graph : Bool) (i : Nat) (plan : Schedule) :=
  let c := {fixture plan.budget with limit := plan.limit}
  let s : Sample := {state := initial c}
  let opened := visits graph (fun _ => [(4,0,s)]) [root 1 "open" "ready"]
  let rows := (if graph then opened else []) ++ turns graph plan c 2 s 2
  rows.mapIdx fun j row => graph.toNat :: i :: (j+1) :: row

end Coder.System.VisitReplay

open Coder.System.VisitReplay in
@[coder_level 4] def Coder.foregroundDelivery := [false,true].flatMap fun graph =>
  (schedules.mapIdx (history graph)).flatten
