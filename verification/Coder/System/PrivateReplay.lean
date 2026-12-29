import Coder.System.Handles

/-! Selected private ports in a scripted interpreter, not authentication of
an external session. Deliberately change producers in the Full graph. The VM
may consume a mismatched token on failure; the run always stops on error. -/
namespace Coder.System.PrivateReplay
open Session Handles Handles.Completion

@[coder_level 0] def config (i : Nat) :=
  {fixture 100 with limit := if i = 1 then 1 else if i = 2 ∨ i = 3 then 2 else 3}

-- Use the same mixed route as the live proof, including visits not sampled.
@[coder_level 2] def script (i : Nat) := VisitSettlement.report.flatMap fun e =>
  match e.site with
  | "final" => match i with
    | 2 => [] | 3 => ["final","final"] | 6 | 7 => ["final","other"] | _ => ["final"]
  | "queue" => match i with
    | 4 => ["queue","queue"] | 5 => ["queue","ask"] | _ => ["queue"]
  | "context" => if i ≥ 8 then ["context","again"] else ["context"]
  | site => [site]

@[coder_level 0] def op : String → Nat
  | "open" | "other" => 1 | "turn" => 2 | "context" | "again" => 3
  | "ask" => 4 | "finish" => 5 | "final" => 6 | "queue" => 7 | _ => 0

@[coder_level 1] structure Registers where
  host : Host := {}
  obj : Value := .session 0
  other : Value := .session 0
  turn : Value := .turn 0
  old : Value := .view 0 0
  view : Value := .view 0 0
  attempt : Value := .attempt 0 0
  state : State

@[coder_level 1] def operand (i : Nat) (s : Registers) (k : Nat) :=
  (if i = 6 ∧ k = 7 then s.other else s.obj, if i = 8 ∧ k = 4 then s.old else s.view)

@[coder_level 3] def complete (h : Host) (s : Registers) (paid : State) : Option (Host × Value) := do
  guard (attemptOK h s.turn s.attempt)
  if h.calls = 1 then
    let decoded ← decode h s.turn s.attempt
    let accepted ← accept h s.turn s.view decoded
    finish h s.turn (← classify h s.turn accepted)
  else
    let goal := s.state.goal.status == .active
    let (res,calls) ← acceptTools h s.turn s.view (.toolReply h.turns) goal
    let held ← act h s.turn calls goal false .accepted
    let ran ← act h s.turn calls goal true held
    finalTool h s.turn res ran goal paid

-- Return code, callback presence, new registers and any produced handle.
-- An invalid delivery is not a stutter if its index comparison took the token.
@[coder_level 3] def execute (i k : Nat) (s : Registers) : Option (Nat × Bool × Registers × Option Value) := do
  let h := s.host
  let c := config i
  let (obj,view) := operand i s k
  match k with
  | 1 =>
    let (t,v) := allocate h
    let updated := if h.slots = 0 then {s with host := t, obj := v} else {s with host := t, other := v}
    return (1,true,updated,some v)
  | 2 =>
    let (t,.ready v) := beginTurn h obj c.limit c.limit | none
    return (1,true,{s with host := t,turn := v},some v)
  | 3 =>
    let (t,v) ← prepare h s.turn
    return (1,true,{s with host := t,old := s.view,view := v},some v)
  | 4 =>
    let (t,v) ← send h s.turn view true (s.state.goal.status == .active)
    return (2,true,{s with host := t,attempt := v},some v)
  | 5 =>
    let reply := measured (if h.calls = 1 then .progress else .complete)
    let paid := (advance c true {state := s.state} reply).state
    let (t,v) ← complete h s paid
    return (3,true,{s with host := t,state := paid},some v)
  | 6 =>
    let t ← finishView h s.turn view
    return (1,true,{s with host := t},none)
  | 7 =>
    let (t,out) := queue c s.state h obj
    let (code,callback) := match out with
      | .invalid => (103,false) | .limit => (5,false) | .skip => (5,true)
      | .delivered => (4,true) | .fault => (104,true)
    return (code,callback,{s with host := t},none)
  | _ => none

@[coder_level 0] def relation (x : Option Nat) (n : Nat) :=
  match x with | none => 0 | some m => if m = n then 1 else 2

@[coder_level 1] def snapshot (h : Host) :=
  [relation h.active 0,relation h.pendingView h.turns,relation h.delivery 0,
   relation (if h.through = 0 then none else some h.through) h.turns]

@[coder_level 1] def output (h t : Host) (v : Option Value) := match v with
  | some (.session x) => x == h.slots && t.slots == x+1
  | some (.turn n) => t.turns == n && n == h.turns+1 && t.active == some 0
  | some (.view n x) => t.turns == n && t.views == x && x == h.views+1
  | some (.attempt n x) => t.turns == n && t.calls == x && x == h.calls+1
  | some (.answer n) => t.turns == n
  | _ => false

@[coder_level 2] def run (i j : Nat) (s : Registers) : List String → List (List Nat)
  | [] => []
  | site :: rest =>
    let k := op site
    if k = 0 then run i (j+1) s rest else
    let (obj,view) := operand i s k
    let h := s.host
    let (code,called,t,v) := (execute i k s).getD (103,false,s,none)
    let session := if k == 2 || k == 7 then if obj == s.obj then 1 else 2 else 0
    let turn := if 3 ≤ k ∧ k ≤ 6 then if s.turn == .turn h.turns then 1 else 2 else 0
    let (a,b) := if k = 4 ∨ k = 6 then match view with
      | .view n x => (relation (some n) h.turns,relation (some x) h.views)
      | _ => (0,0)
      else (0,0)
    let row := [i,j,k,code,if called then k else 0,session,turn,a,b,(k == 7 && h.turns < h.bound).toNat]
      ++ snapshot h ++ snapshot t.host ++ [(output h t.host v).toNat]
    row :: if code == 5 || code ≥ 100 then [] else run i (j+1) t rest

@[coder_level 4] def replay (i : Nat) := run i 1 {state := initial (config i)} (script i)

@[coder_level 4] theorem cases_checked :
    (List.range 10).map (fun i => (replay i).length) = [13,7,6,7,8,8,8,15,5,15] ∧
    (List.range 10).map (fun i => ((replay i).getLast?.getD []).drop 3 |>.take 2) =
      [[5,7],[5,0],[103,0],[103,0],[103,0],[103,0],[103,0],[5,7],[103,0],[5,7]] := by
  decide +kernel

end Coder.System.PrivateReplay

open Coder.System.PrivateReplay in
@[coder_level 4] def Coder.privateHandles := (List.range 10).flatMap replay
