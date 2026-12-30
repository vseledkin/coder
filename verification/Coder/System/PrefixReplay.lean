import Coder.System.LockSamples
import Coder.System.LaunchReplay

/-! One active goal in an explicitly bound graph terminal. Positive pre-hook
barrier, one optional change to the *saved* connection. Assume successful
I/O and a normally exiting command if the last launch gate passes. -/
namespace Coder.System.Authority.PrefixReplay
open EnrolledWriter
open TerminalRecheck (Check Samples Turn)
open LaunchWindow (Mark)

@[coder_level 1] def host : Enroll.Host :=
  let anchor := TerminalRecheck.Controls.site (fun _ => none)
  ⟨{anchor.request with limit := 1},{anchor.binding with lease := ⟨8,3⟩},anchor.path,14,
    ⟨15,.responses,0,false⟩,anchor.saved,2,⟨3,4⟩,true,true,true⟩

@[coder_level 1] def text : Lifecycle.Text := ⟨23,12⟩
@[coder_level 2] def profile : Profile :=
  ⟨host,"workspace",true,⟨17,4,23,some 35,1,none⟩,rfl,rfl,1,rfl,by
    simp [Session.Admissible],by decide,rfl⟩

@[coder_level 2] def job : BoundRequest.Job :=
  ⟨profile,[],[true],text,35,50,LaunchWindow.Replay.answer,7,0,rfl,rfl,rfl,
    by decide,by decide,rfl⟩
@[coder_level 3] def origin := BoundRequest.origin job
@[coder_level 2] def point : Check := {TerminalRecheck.Controls.point with epoch := epoch profile []}
@[coder_level 2] def cuts (swap : Bool) : Samples :=
  ⟨point,point,point.paths,{point.paths with savedConnection := if swap then 15 else 14},.clear⟩
@[coder_level 2] def turn := BoundRequest.turn job
@[coder_level 2] def message := BoundRequest.paid job
@[coder_level 1] def raw := {point with action := .workspace}
@[coder_level 2] def reads (swap : Bool) : BoundRequest.Probe :=
  ⟨raw,raw,⟨raw,point,point,point⟩,cuts swap⟩
@[coder_level 3] def disk (swap : Bool) := LaunchBridge.disk origin turn (cuts swap) message.stamp

@[coder_level 4] theorem contrast :
    BoundRequest.observe job (reads false) = .response .spawnGate ∧
    BoundRequest.observe job (reads true) = .response .lastRefusal ∧
    TerminalRecheck.run origin turn (cuts false) = .spawnGate ∧
    TerminalRecheck.run origin turn (cuts true) = .lastRefusal ∧
    (disk false).audit = [.pre,.returned,.effect 0,.post,.turn] ∧
    (disk true).audit = [.pre,.returned,.turn] ∧
    (disk false).bill.entries = 1 ∧ (disk true).bill.entries = 1 ∧
    turn.receipt.amount = some 34 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 1] def rank (tools : List SigilGoal.Tool) (k : SigilGoal.Tool) :=
  if k ∈ tools then tools.idxOf k + 1 else 0

@[coder_level 3] def row (swap : Bool) : List Nat :=
  let x := cuts swap
  let d := disk swap
  let sent := turn.state
  let posted := Session.posted turn.config sent turn.receipt
  let goal := Goal.reopen posted.goal
  let tools := ToolOrigin.tools (TerminalRecheck.initial origin) sent
  let e := TerminalRecheck.effects (TerminalRecheck.run origin turn x)
  let first := d.tail[0]?.map LaunchWindow.Entry.outcome
  let uid := fun k => if k == origin.connection then 1 else 2
  let ran := d.audit.count (.effect turn.id)
  let status := LaunchWindow.Replay.status d
  let ok := (TerminalRecheck.accepted origin turn && TerminalRecheck.validate origin x.reserve).toNat
  let busy := (sent.pending && sent.goal.status == .active && sent.goal.used == 0).toNat
  [swap.toNat,(Enroll.eligible host).toNat,uid x.reserve.paths.savedConnection,sent.tickets.used.length,
    tools.length,rank tools .shell,rank tools .read,rank tools .update,busy,1,
    message.tools.length,1,ok,0,0,e.hookStage.toNat,e.started.toNat,ok,busy,
    uid x.final.savedConnection,d.audit.count .returned,ran,d.audit.count .post,d.audit.count .turn,
    LaunchWindow.Replay.file first,d.tail.length,LaunchWindow.Replay.slot first,ran,d.tail.length,ran,
    1,sent.tickets.used.length,d.ledger.calls,d.bill.entries,(d.bill.last == some message.stamp).toNat,
    d.pending.isSome.toNat,d.ledger.input,d.ledger.cached,(message.payload.counts.map (·.written)).getD 0,
    d.ledger.output,status,LaunchWindow.Replay.marker .graph d,
    (match goal.status with | .paused => 1 | .budgetLimited => 2 | .usageLimited => 3 | _ => 4),
    goal.used,posted.estimated.toNat,1,uid x.final.savedConnection,(Session.ticket turn.config posted).isNone.toNat]
    ++ BoundRequest.samples job

end Coder.System.Authority.PrefixReplay
namespace Coder
@[coder_level 3] def ttyPrefix := [false,true].map System.Authority.PrefixReplay.row
end Coder
