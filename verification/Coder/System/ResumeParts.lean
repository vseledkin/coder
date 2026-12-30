import Lean.Elab.Tactic.Basic
import Coder.System.PartLimit

/-! Paused A → temporary B → saved A. One admitted attempt per part,
no transport retries. Ordinals count requests in this serialized session;
turns count main deliveries across invocations, not the per-run goal turn. -/
namespace Coder.System.PartReplay
open SummaryIntent EstimateRestart
open Basis (Tariff Usage)
open SettledTurns (Segment Cut)

@[coder_level 0] def saved : Tariff := {model := "local", provider := "responses", rates := ActiveReplay.tariff}
@[coder_level 0] def temporary := {saved with model := "local-next"}
@[coder_level 0] def budget (mode : Nat) := if mode == 1 then 45 else 44
@[coder_level 0] def opening : Usage := ⟨100,some 80,5,0,7,some 10000⟩
@[coder_level 0] def closing (model : Tariff) : Usage :=
  if model.model == saved.model then ⟨10,some 0,2,0,7,some 40000⟩ else ⟨10,some 9,1,0,2,some 40000⟩

@[coder_level 1] def reply (model : Tariff) (n mode : Nat) : Session.Receipt :=
  if n == 3 then QuotedPart.receipt ⟨20,some 18,1,0,3,model.rates⟩ 30000
  else if mode == 3 then SummaryCut.absent
  else QuotedPart.receipt ⟨10,some 8,if mode == 2 then 3 else 2,0,7,model.rates⟩ 20000

@[coder_level 0] def intent (n : Nat) : Intent := ⟨⟨n,n+25,91⟩,⟨none,true⟩⟩
@[coder_level 1] def part (model : Tariff) (n mode : Nat) : List Input :=
  [.submit (intent n),.callback n (.response (reply model n mode) true)]
@[coder_level 1] def wakeAt (cap : Option Nat) : Input := .span [.command (.command .resume {}) cap]

@[coder_level 3] def segment (d : Disk) (cap : Option Nat) (g : Goal.State) (packet : Exchanges.Packet) : Segment :=
  let h := AccountedGoal.advance d.read.joint ⟨cap,.dispatch true⟩
  let u := Posting.beginTurn h {g with turn := d.owner.issued + 1} d.seen
  ⟨cap,true,[(.ask true,.send (Physical.stamp u))],{u with phase := .owed},packet⟩

@[coder_level 3] def dispatch (d : Disk) (cap : Option Nat) (packet : Exchanges.Packet) : List Input :=
  match d.owner.goal with
  | none => []
  | some g =>
    let b := segment d cap g packet
    if (MultiWindow.admit d.read.joint b.job).isSome then [.span [.delivered b]] else []

@[coder_level 1] def seed := save {joint := AccountedGoal.start 17} false []
@[coder_level 3] def applyInputs (d : Disk) (xs : List Input) := save d.read d.seen xs
@[coder_level 1] def launch (mode : Nat) : List Input := [.span [ActiveReplay.Witness.launch (budget mode)]]
@[coder_level 3] def begin (mode : Nat) := launch mode ++
  dispatch (applyInputs seed (launch mode)) none ⟨Basis.receipt saved opening,[]⟩ ++
  [.span [.command (.stop false) none]]

@[coder_level 1] structure Stage where
  model : Tariff
  cap : Option Nat
  inputs : List Input

@[coder_level 3] def complete (l : Live) (cap : Option Nat) (restart : Bool) : Stage :=
  let pre := if restart then [Input.recover,wakeAt cap] else []
  let d := if restart then applyInputs l.image [wakeAt cap] else l.image
  ⟨l.current,cap,pre ++ dispatch d cap ⟨Basis.receipt l.current (closing l.current),[.update .complete]⟩⟩

@[coder_level 3] def stages (mode : Nat) : List Stage :=
  let a := begin mode
  let d := applyInputs seed a
  let b := restore d temporary
  let first := [Input.recover,wakeAt none] ++ part b.current 2 mode
  let e := applyInputs d first
  let second := part b.current 3 mode
  let f := applyInputs e second
  let held := [Stage.mk saved none a,⟨b.current,none,first⟩]
  let last := Stage.mk saved none [.recover,wakeAt none]
  if Lifecycle.active e.owner then
    held ++ [⟨b.current,none,second⟩,complete ⟨f,b.current⟩ none false,last]
  else
    let low := some (if mode == 2 then 28000000 else 40000000)
    let high := if mode == 2 then some 40000000 else none
    let attempt := complete (restore f saved) low true
    let next := applyInputs f attempt.inputs
    held ++ [{attempt with inputs := second ++ attempt.inputs},complete (restore next saved) high true,last]

@[coder_level 0] def status : Goal.Status → Nat
  | .active => 1 | .paused => 2 | .usageLimited => 3 | .budgetLimited => 4 | .complete => 5 | _ => 0

@[coder_level 4] def observe (graph : Bool) (mode : Nat) (cut posts turns : Nat) (d : Disk) :
    List Stage → List (List Nat)
  | [] => []
  | x :: xs => Id.run do
    let ds := trace d.read x.inputs
    let bs := ds.flatMap Decision.blocks
    let main := (bs.flatMap SummarySequence.Block.turns).length
    let summaries := (ds.flatMap Decision.started).length
    let count := posts + main + summaries
    let turn := turns + main
    let t := applyInputs d x.inputs
    let b := t.meter.bill
    let some g := t.owner.goal | return []
    let kind := main + summaries * 2
    let model := if x.model.model == saved.model then 1 else 2
    let paid := bs.flatMap SummarySequence.Block.billed
    let debit := (paid.head?.bind (·.charge)).getD 0
    let row := [graph.toNat,mode,budget mode,cut,count,if kind == 0 then 0 else model,kind,
      x.cap.getD 0 / 1000,b.calls,if paid.isEmpty then 0 else count,if paid.isEmpty then 0 else model,
      debit / 1000,turn,t.closed.length,g.used,t.seen.toNat,status g.status,b.priced.toNat,b.cost / 1000,
      (Accounting.publish b.priced (b.cost + b.extra)).getD 0 / 1000]
    return row :: observe graph mode (cut+1) count turn t xs

@[coder_level 4] def rows (graph : Bool) (mode : Nat) := observe graph mode 1 0 0 seed (stages mode)
end Coder.System.PartReplay

@[coder_level 4] def Coder.System.PartReplay.forecast := [false,true].flatMap fun graph =>
  [0,1,2,3].flatMap (System.PartReplay.rows graph)

-- Re-evaluating the full disk and pricing history for every altered cell
-- exceeds the elaborator's reduction budget. Reify only the Lean model's
-- prediction and require a kernel proof before exposing the projection.
-- Neither the reifier nor an external fixture is trusted for the equality.
set_option maxHeartbeats 2500000 in
@[coder_level 4] def Coder.goalResumeParts : List (List Nat) :=
  (show { table // table = Coder.System.PartReplay.forecast } from
    ⟨by run_tac Lean.Elab.Tactic.closeMainGoal `forecast (Lean.toExpr Coder.System.PartReplay.forecast),
      by decide +kernel⟩).val

set_option maxHeartbeats 2500000 in
@[coder_level 4] theorem Coder.System.PartReplay.exactForecast :
    Coder.goalResumeParts = Coder.System.PartReplay.forecast := by decide +kernel
