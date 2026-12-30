import Coder.System.FreshPair
import Coder.System.RetryPair
import Coder.System.WriterReplay

/-! One request per admitted visit. Request numbers and billing stamps
remain separate. The projected cache is only consulted after a reload;
the Rust peer begins with no goal, not Bridge's paused goal. -/
namespace Coder.System.PairReplay
open Session SecondWriter

@[coder_level 1] def profile (graph : Bool) : Bridge.Profile :=
  {Example.profile graph with
    cfg := {fixture 100 with limit := 4,cap := some 1000000000},
    admissible := by simp [Admissible,fixture,Option.mem_def]}

@[coder_level 1] def plan : Plan :=
  ⟨WriterStop.key,⟨3,[Mixed.first]⟩,GoalResume.billed .progress 1,
    ⟨17,Delivery.success Mixed.cfg ⟨Mixed.progress,17⟩,
     {GoalResume.billed .complete 2 with counts := some ⟨12,4,2,0⟩,output := some 3}⟩⟩

@[coder_level 0] def ledger : Sigil.Ledger := ⟨2,[Mixed.second,Mixed.first]⟩

@[coder_level 4] theorem example_run (graph : Bool) :
    let p := profile graph
    let d := WriterStop.desk p
    let i := PublishPair.image p plan ledger
    let t := PublishPair.close d plan.key i
    let u := RetryPair.reload p t 9
    Reachable (system p plan) (d,.held ledger) ∧
    PublishPair.Submit p plan (d,.done ledger) plan.key i true t ∧
    Reachable (AccountedGoal.system p.cfg.owner) (FreshPair.joint p (final p plan ledger)) ∧
    Refresh.Trace p.fd p.cfg (Bridge.seed p) d [WriterStop.busy 9] d ∧
    (u.localView 9).saved = i.saved ∧ i.saved.state.goal.used = 38 ∧
    i.saved.state.goal.status = .complete ∧ (∀ c model r,
      GoalResume.submit c graph (u.localView 9).saved model r = i.saved) := by
  intro p d i t u
  have grant : ticket p.cfg (initial p.cfg) = some plan.first := rfl
  have start : Launch p plan d := ⟨⟨_,(WriterStop.reload p grant).1⟩,rfl,grant⟩
  have ready : SigilGoal.allowed (middle p plan).goal (gate p.cfg (middle p plan)) = true := by cases graph <;> decide
  have host : Turns.Delivered p.cfg (middle p plan) plan.turn :=
    Turns.enabled p.cfg (middle p plan) 17 plan.turn.receipt ready
  have admitted : ticket p.cfg (middle p plan) = some ledger := by
    have settled := (progress p plan start rfl).2
    rw [native_agrees p.cfg settled.1,nativeTicket]
    simp only [ready,↓reduceIte]
    <;> rfl
  have hit : Reachable (system p plan) (d,.held ledger) :=
    .next (.next (progress p plan start rfl).1 (Step.deliver start.2.1 host admitted))
      (Step.reserve start.2.1 rfl)
  have submit : PublishPair.Submit p plan (d,.done ledger) plan.key i true t :=
    .saved ⟨rfl,(bound p plan hit).owner,ledger,rfl,rfl⟩
  have life := FreshPair.joined p plan hit (n := 16) (by decide) (by simp [p,profile,fixture,Option.mem_def]) submit
  obtain ⟨_,_,_,_,_,view,deny,_⟩ := RetryPair.retry p plan hit (n := 11) rfl submit 9 (by decide)
    WriterStop.change ⟨rfl,rfl⟩ rfl rfl
  exact ⟨hit,submit,life.2.1,((RetryPair.contend p plan hit [9]).2.1 d).mpr rfl,view,rfl,rfl,
    fun c model r => deny c graph model r⟩

-- Byte equality and real OS lock ownership are additional Rust checks.
-- A successful inspection contributes one session-open, no model call.
@[coder_level 4] def row (graph : Bool) : List Nat :=
  let p := profile graph
  let c := p.cfg
  let d := WriterStop.desk p
  let first := waiting p plan
  let next := pending p plan ledger
  let (verdict,lock) := LockIdentity.apply p.fd c d.lock (.reclaim 9 .missing)
  let busy := verdict == .lease .busy
  let draft := Draft.enter true [Draft.Part.text 1]
  let returned := if busy then Draft.restore draft else []
  let stable := lock.core.held.map Lease.Writer.key == some plan.key &&
    lock.core.disk.state.goal == d.lock.core.disk.state.goal && lock.core.epoch == d.lock.core.epoch
  let run := [plan.text,plan.turn.receipt].foldl (advance c graph) (seedTrace p plan d)
  let image := PublishPair.image p plan ledger
  let stamps := image.journal.map Lineage.Entry.stamp
  let released := PublishPair.close d plan.key image
  let peer := RetryPair.reload p released 9
  let current := (peer.localView 9).saved
  let attempt := GoalResume.submit c graph current p.model plan.text
  let after := Lease.next c (Refresh.close peer attempt).lock.core (.acquire 10 true)
  let goal := image.saved.state.goal
  let noChange := attempt.state.goal == goal && attempt.models == image.saved.models
  let same := after.disk.models == image.saved.models && after.disk.state.goal == goal &&
    after.disk.state.bill.calls == image.journal.length
  let tools := [plan.turn.receipt.update]
  [graph.toNat,(AccountedGoal.start c.owner).localState.goal.isNone.toNat,
    d.lock.core.held.isSome.toNat,first.bill.calls,d.lock.core.held.isSome.toNat,next.bill.calls,
    next.goal.used,(one p).serial,1 + 2 * next.bill.calls,next.goal.turn,
    next.goal.budget.getD 0 - next.goal.used,busy.toNat,returned.length,stable.toNat,
    lock.core.held.isSome.toNat,released.lock.core.held.isNone.toNat,run.offers.length,
    (two p plan).serial,(decide stamps.Nodup).toNat,run.journal.count 20,run.journal.count 30,
    tools.length,(run.offers.count 3),(goal.status == .complete).toNat,goal.used,graph.toNat,
    (current.state.goal.status == .complete).toNat,noChange.toNat,[7,9,10].length,
    GoalResume.calls after.disk,after.disk.state.goal.used,same.toNat]

end Coder.System.PairReplay

@[coder_level 4] def Coder.writerPair := [false,true].map System.PairReplay.row
