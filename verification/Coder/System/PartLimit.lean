import Coder.System.EstimateRestart

/-! A usable summary body with inconclusive token evidence is a reply,
not an interrupted intent. It stops pursuit in a budgeted goal. Only an
explicit restart may resume; the spending decision depends independently
on lifetime pricing, including any usable quote from that very reply. -/
namespace Coder.System.PartLimit
open SummaryIntent EstimateRestart
open Session (Receipt)

@[coder_level 1] def resume (cap : Option Nat) : AccountedGoal.Proposal :=
  ⟨cap,.command .resume {}⟩

@[coder_level 3] theorem priced (m : Lifetime.Meter) (cap : Nat) :
    AccountedGoal.allowed m (some cap) ↔
      m.bill.priced ∧ m.bill.cost + m.bill.extra < cap := by
  simp only [AccountedGoal.allowed,decide_eq_true_eq,Spending.allowed_iff]
  cases h : m.bill.priced <;> simp [Accounting.publish,Option.mem_def]

variable {i : Nat} {s : State} {p : Intent} {g : Goal.State} {limit : Nat}

@[coder_level 3] theorem usage_stop (ok : Valid i s) (held : s.pending = some p)
    (goal : s.joint.localState.goal = some g) (budget : g.budget = some limit)
    {r : Receipt} (bad : r.amount = none) (prior : Bool) (model : Basis.Tariff)
    (q : Intent) (cap : Nat) :
    let d := save s prior [.callback p.stamp.id (.response r true)]
    let t := (restore d model).image
    Valid i t.read ∧ t = d ∧ t.debt = none ∧ t.seen ∧
    t.owner.goal = some {g with status := .usageLimited} ∧
    charges t.closed = charges s.closed ++ [(p.stamp.id,r)] ∧
    unresolved t.closed = unresolved s.closed ∧
    t.meter.bill = Accounting.record s.joint.meter.bill r.call ∧
    select t.read (.submit q) = .refuse q.request ∧
    step t.read (.submit q) = t.read ∧
    (∀ j, MultiWindow.admit t.read.joint j = none) ∧
    (AccountedGoal.result t.read.joint (resume (some cap)) = .started ↔
      s.joint.meter.bill.priced ∧ r.charge.isSome ∧ t.meter.bill.cost + t.meter.bill.extra < cap) ∧
    AccountedGoal.result t.read.joint (resume none) = .started := by
  intro d t
  have live := (authorized ok held).2.2.1
  have on : g.status = .active := by simpa [Lifecycle.active,goal] using live
  have room := (ok.1.1.1.2.2 g goal).2 on |>.2.2
  have lt : g.used < limit := room limit budget
  have choice : select s (.callback p.stamp.id (.response r true)) =
      .finish ⟨p,.response r true⟩ false := by simp [select,held]
  have eq : d.read = ⟨SummaryCut.post s.joint r,s.closed ++ [⟨p,.response r true⟩],none⟩ := by
    change step s (.callback p.stamp.id (.response r true)) = _
    rw [step,choice]; rfl
  have valid : Valid i d.read := (SummaryIntent.one ok (.callback p.stamp.id (.response r true)) trivial).2.1
  have free : d.debt = none := congrArg State.pending eq
  have bit : d.seen = true := by
    change EstimatedTrail.scan s.joint prior (EstimatedTrail.trail s [.callback p.stamp.id (.response r true)]) = _
    unfold EstimatedTrail.trail; rw [SummaryIntent.trace,choice]
    change SummaryCut.estimated prior s.joint r = true
    simp [SummaryCut.estimated,live,bad]
  have stop : d.owner.goal = some {g with status := .usageLimited} := by
    change d.read.joint.localState.goal = _
    rw [eq]; dsimp only; rw [(SummaryCut.live_goal goal on r).1]
    simp [Goal.settle,bad,on,budget,Nat.not_le.mpr lt]
  obtain ⟨_,rows,empty,meter,seen,owner⟩ := clean valid free model
  have same : t = d := by
    change Disk.mk t.owner t.meter t.closed t.debt t.seen = d
    unfold t; rw [owner,rows,empty,meter,seen,← free]
    have fixed : d.owner.goal.map Goal.reopen = d.owner.goal := by rw [stop]; rfl
    rw [fixed]
  have bill : d.meter.bill = Accounting.record s.joint.meter.bill r.call := by
    change d.read.joint.meter.bill = _; rw [eq]; exact (SummaryCut.ledger ..).1
  have old : d.closed = _ := congrArg State.closed eq
  have off : Lifecycle.active d.read.joint.localState = false := by simp [Lifecycle.active,Disk.read,stop]
  have deny : select d.read (.submit q) = .refuse q.request := by
    simp [select,SummarySequence.accepts,off,show d.read.pending = none from free]
  have start (c : Option Nat) : AccountedGoal.result d.read.joint (resume c) = .started ↔
      AccountedGoal.allowed d.meter c := by
    let x : Lifecycle.Checks := {admission := AccountedGoal.allowed d.meter c}
    change (Lifecycle.command d.owner .resume x).1 = .started ↔ _
    rw [(Lifecycle.restart (s := d.owner) valid.1.2 stop x).1]
    have rest : Lifecycle.room {g with status := .usageLimited} := room
    simp [x,Lifecycle.Checks.pass,rest]
  rw [same]
  refine ⟨valid,rfl,free,bit,stop,?_,?_,bill,deny,?_,fun j => (MultiWindow.stopped off j).2,?_,
    (start none).mpr rfl⟩
  · rw [old,charges,List.filterMap_append]; rfl
  · rw [old,unresolved,List.filterMap_append]; simp [unresolved]
  · rw [step,deny]; simp [applyDecision,Decision.slot,Decision.rows,Decision.blocks,SummarySequence.next]
  · rw [start,priced]
    have price : d.meter.bill.priced = (s.joint.meter.bill.priced && r.charge.isSome) := by rw [bill]; rfl
    simp [price,and_assoc]

end Coder.System.PartLimit
