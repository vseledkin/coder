import Coder.System.ForegroundSpine
import Coder.System.PairReplay
import Coder.System.LifeReplay
import Coder.System.PendingDraft

namespace Coder.System.ScreenReplay
open SecondWriter ForegroundSpine

@[coder_level 1] def profile (graph : Bool) : Bridge.Profile :=
  {PairReplay.profile graph with
    cfg := {Session.fixture 54 with limit := 4,cap := some 1000000000},
    admissible := by simp [Session.Admissible,Session.fixture,Option.mem_def]}

@[coder_level 1] def plan : Plan :=
  {PairReplay.plan with turn := ⟨173,Delivery.success Mixed.cfg ⟨Mixed.progress,173⟩,
    GoalResume.billed .progress 2⟩}

@[coder_level 0] def edits (up : Bool) : List InputSource.Event :=
  [.line 1] ++ if up then [.withdraw 0] else []

@[coder_level 1] def paid (graph up : Bool) : State :=
  let p := profile graph
  let a := PairAuthority.Controls.registered
  ⟨⟨(WriterStop.desk p,.paid),[some a,some a],true⟩,middle p plan,edits up⟩

-- Native and Sigil use the same queue choice. Only the latter is enrolled
-- in the paired writer's reviewed Sigil scope.
@[coder_level 4] theorem witness (up : Bool) :
    let p := profile true
    let a := PairAuthority.Controls.registered
    let s := paid true up
    Reachable (system p plan a true) s ∧
      (next p plan a true s .send).isSome = up ∧
      (up = false → ¬ Allowed p plan a true s .send) ∧
      ∀ graph, choose (profile graph) true (paid graph up) = if up then .saved else .queued := by
  intro p a s
  let d := WriterStop.desk p
  let m := system p plan a true
  let start : State := ⟨⟨(d,.first),[some a],false⟩,waiting p plan,[]⟩
  have enroll : PairAuthority.Enrolled p plan a := by
    simp [PairAuthority.Enrolled,PairAuthority.request,p,profile,PairReplay.profile,plan,PairReplay.plan,
      a,PairAuthority.Controls.registered,WriterStop.key,Example.profile,Mixed.origin,Session.fixture,SigilSession.admit]
  have grant : Session.ticket p.cfg (Session.initial p.cfg) = some plan.first := rfl
  have launch : Launch p plan d := ⟨⟨_,(WriterStop.reload p grant).1⟩,rfl,grant⟩
  have initial : Reachable m start := .start ⟨⟨enroll,⟨launch,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
  have queued : Reachable m {start with edits := [.line 1]} :=
    .next initial (show m.step start (.input (.line 1)) _ from rfl)
  have edited : Reachable m {start with edits := edits up} := by
    cases up
    · exact queued
    · exact .next queued (show m.step _ (.input (.withdraw 0)) _ from rfl)
  have reach : Reachable m s := by
    let post : State := ⟨⟨(d,.paid),[some a],false⟩,middle p plan,edits up⟩
    have done : m.step {start with edits := edits up} .answer post := rfl
    exact .next (.next edited done) (show m.step post (.sample (some a)) s from rfl)
  refine ⟨reach,?_,?_,?_⟩
  · cases up <;> rfl
  · rintro rfl h
    exact absurd (h.2.2.2 rfl) (by decide +kernel)
  · intro graph; cases graph <;> cases up <;> rfl

-- Both variants receive the same two priced text replies. In the queued
-- case the second turn belongs to the user, outside the paired writer.
@[coder_level 4] def row (graph up : Bool) : List Nat :=
  let p := profile graph
  let i := inputs true (edits up)
  let pending := !(WriterGate.lines i).isEmpty
  let s := WriterGate.observed p plan i
  let draft := PendingInputs.routeDraft s [.text 1]
  let follow := !draft.ordinary.isEmpty
  let cont := choose p true (paid graph up) == .saved
  let mid := if cont then s else {s with goal := Goal.reopen s.goal}
  let turn := if cont then Session.step p.cfg mid (.send (two p plan)) else none
  let finish := match turn with
    | some sent => Session.posted p.cfg sent plan.turn.receipt
    | none => PendingInputs.ordinary mid draft plan.turn.receipt
  let first := waiting p plan
  let runs := 1 + follow.toNat
  [graph.toNat,up.toNat,(!((WriterGate.lines (inputs true (edits false))).isEmpty)).toNat,
   pending.toNat,(!draft.editor.isEmpty).toNat,first.tickets.used.length,first.bill.calls,
   first.tickets.used.length + turn.isSome.toNat + follow.toNat,cont.toNat,follow.toNat,
   (Continuation.tools mid).length,LifeReplay.status mid.goal.status,mid.goal.used,
   mid.bill.calls,mid.bill.cost / 10000000,turn.isSome.toNat,runs,follow.toNat,
   finish.bill.calls,runs,finish.cancelled.toNat,graph.toNat * runs,
   LifeReplay.status finish.goal.status,finish.goal.used,finish.bill.calls,finish.bill.cost / 10000000]

end Coder.System.ScreenReplay

@[coder_level 4] def Coder.foregroundScreen :=
  [false,true].flatMap fun graph => [false,true].map (System.ScreenReplay.row graph)
