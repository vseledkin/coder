import Coder.System.ResponseSeries
import Coder.System.PendingDraft
import Coder.System.LifeReplay

/-! A visible countdown is a cut after receipt of retry advice, not
an additional POST. An unsubmitted editor draft is not an enqueue. -/
namespace Coder.System.RetryScreen
open Session PendingInputs

@[coder_level 0] inductive Schedule where
  | backoff | restore | interrupt | clean | edit | submit
  deriving DecidableEq

@[coder_level 0] def cfg := {fixture 54 with limit := 4,cap := some 1000000000}
@[coder_level 1] def req : ResponsesPort.Request :=
  let s := initial cfg
  ⟨cfg,s,fresh cfg s,dispatched s ⟨3,[fresh cfg s]⟩,1,some 600000⟩
@[coder_level 1] def waits (x : Schedule) := x == .backoff || x == .restore
@[coder_level 1] def samples : Schedule → List Input
  | .backoff | .interrupt => [.cancel]
  | .restore => [.enqueue,.cancel]
  | .submit => [.enqueue]
  | _ => []

@[coder_level 0] def delay (x : Schedule) := if waits x then 600000 else 0
@[coder_level 0] def retry (x : Schedule) := ResponsesPort.key req [delay x]
@[coder_level 1] def events (x : Schedule) : List ResponseInputs.Event :=
  let ms := delay x
  let j := retry x
  let busy := PortHistory.cycle (ResponsesPort.key req [],ResponsesPort.Reply.busy ms)
  let start := busy.flatMap ResponseInputs.checked
  let launch := if waits x then [] else
    [ResponseInputs.Event.op (.issue j),.poll j,.op (.launch j)]
  let back := if (samples x).contains .cancel then [] else
    ResponseInputs.returnWord j (GoalResume.billed .progress 1)
  start ++ launch ++ (samples x).map ResponseInputs.Event.sample ++ back

@[coder_level 1] def cut (x : Schedule) := latched req.waiting (samples x)
@[coder_level 2] def result (x : Schedule) :=
  if (cut x).cancelled then (exitRun (cut x) []).state
  else posted cfg (cut x) (GoalResume.billed .progress 1)

-- The trace ends before the interrupted client disposes its pending
-- operation. Only a measured return has a local posting in this word.
@[coder_level 4] theorem histories (x : Schedule) :
    ∃ t, ResponseInputs.Trace req (ResponseInputs.start req) (events x) t ∧
      t.inputs = samples x ∧
      (if (cut x).cancelled then (exitRun (ResponseInputs.live t) []).state
       else ResponseInputs.live t) = result x := by
  let d := delay x
  let j := retry x
  let s := ResponsesPort.idle req [d]
  have opened : ResponsesPort.Opened req := ⟨.start ⟨rfl,by simp [req,cfg,fixture,Admissible,Option.mem_def]⟩,rfl⟩
  have init := (ResponsesPort.safe req).initial _ ⟨opened,rfl⟩
  have pre := ResponseInputs.lift req init (ResponsesPort.busy req opened (ds := []) rfl d)
  let a : ResponsesPort.State := {s with io := {s.io with slot := some (j,.issued),issued := 2}}
  let b := {a with io := {a.io with slot := some (j,.working)}}
  have room : ResponsesPort.room req [d] = true := by cases x <;> rfl
  have go : ResponseInputs.Trace req ⟨s,[],none⟩ [.op (.issue j),.poll j,.op (.launch j)] ⟨b,[],none⟩ := by
    have issue : ResponsesPort.Step req s (.issue j) a :=
      ⟨⟨rfl,rfl,rfl,room⟩,.issue rfl,rfl,rfl⟩
    have launch : ResponsesPort.Step req a (.launch j) b := ⟨trivial,.launch rfl,rfl,rfl⟩
    exact .cons (ResponseInputs.Step.op rfl issue) (.cons (ResponseInputs.Step.poll rfl rfl)
      (.cons (ResponseInputs.Step.op rfl launch) .nil))
  let r := GoalResume.billed .progress 1
  let c := {b with io := {b.io with slot := some (j,.answered (.ok r))}}
  let u := ResponsesPort.queued req [d] (.ok r)
  let v := ResponsesPort.done req [d] r
  have pay (xs : List Input) : ResponseInputs.Trace req ⟨b,xs,none⟩ (ResponseInputs.returnWord j r)
      ⟨v,xs,none⟩ := by
    have produce : ResponsesPort.Step req b (.produce j (.ok r)) c :=
      ⟨⟨rfl,rfl⟩,.produce rfl,rfl,rfl⟩
    have enqueue : ResponsesPort.Step req c (.enqueue j (.ok r)) u := ⟨trivial,.enqueue rfl rfl,rfl,rfl⟩
    have consume : ResponsesPort.Step req u (.consume j (.ok r)) v := ⟨trivial,.consume rfl,rfl,rfl⟩
    exact .cons (ResponseInputs.Step.op trivial produce) (.cons (ResponseInputs.Step.op trivial enqueue)
      (.cons (ResponseInputs.Step.op trivial consume) .nil))
  have path := ResponseInputs.append req pre go
  have cancel := ResponseInputs.append req pre (.cons (ResponseInputs.Step.input .cancel rfl) .nil)
  have restore := ResponseInputs.append req pre (.cons (ResponseInputs.Step.input .enqueue rfl)
      (.cons (ResponseInputs.Step.input .cancel rfl) .nil))
  have interrupt := ResponseInputs.append req path (.cons (ResponseInputs.Step.input .cancel rfl) .nil)
  have clean := ResponseInputs.append req path (pay [])
  have submit := ResponseInputs.append req path (.cons (ResponseInputs.Step.input .enqueue rfl) (pay [.enqueue]))
  cases x with
  | backoff => exact ⟨_,cancel,rfl,rfl⟩
  | restore => exact ⟨_,restore,rfl,rfl⟩
  | interrupt => exact ⟨_,interrupt,rfl,rfl⟩
  | clean | edit => exact ⟨_,clean,rfl,rfl⟩
  | submit => exact ⟨_,submit,rfl,rfl⟩

@[coder_level 4] def row (graph : Bool) (x : Schedule) : List Nat :=
  let w := cut x
  let s := result x
  let wire := (events x).filterMap ResponseInputs.transport
  let tries := (wire.filterMap ResponsesPort.wire).length
  let grant := if graph then ticket cfg s else nativeTicket cfg s
  let next := (advance cfg graph {state := s} (GoalResume.billed .progress 2)).state
  let parked := {next with goal := Goal.reopen next.goal}
  let hand := routeDraft parked (if w.queued then [.text 8] else [])
  let t := ordinary parked hand (GoalResume.billed .progress 2)
  let extra := (!hand.ordinary.isEmpty).toNat
  let results := 1 + extra
  let follow := grant.isSome.toNat + extra
  let launches := tries + follow
  let tools := SigilGoal.offer grant.isSome false
  [graph.toNat,x.ctorIdx,(delay x > 0 : Bool).toNat,w.queued.toNat,(x == .edit).toNat,
   (!hand.editor.isEmpty).toNat,launches,503,if tries < 2 then 0 else w.goal.turn,
   if tries < 2 then 0 else 1 + s.bill.calls,if follow = 0 then 0 else 1 + tools.length,
   tries-1,1+extra,w.tickets.used.length+follow,t.bill.calls,(wire.filterMap ResponsesBook.paid).length+follow,
   grant.isSome.toNat,w.cancelled.toNat,results,graph.toNat*results,
   if s.bill.calls = 0 then 0 else tries,if follow = 0 then 0 else launches,
   LifeReplay.status t.goal.status,t.goal.used,t.bill.calls,if t.bill.calls = 0 then 0 else 1+t.bill.cost/10000000,
   w.cancelled.toNat]

end Coder.System.RetryScreen

open Coder.System.RetryScreen in
@[coder_level 4] def Coder.goalRetryScreen := [false,true].flatMap fun graph =>
  [Schedule.backoff,.restore,.interrupt,.clean,.edit,.submit].map (row graph)
