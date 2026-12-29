import Coder.System.ActiveReplay
import Coder.System.EstimatedTrail

/-! A quoted automatic summary at configured (nonfallback) rates. Unlike
ordinary calls, the quote wins over an estimate based on absent reads.
Rates and quotes are supplied in microdollars, including the selected tier.
A zero-length input determines its own read count. -/
namespace Coder.System.QuotedPart
open ProviderCache (Request)
open Session (Receipt)

@[coder_level 1] def raw (q : Request) : Receipt :=
  ⟨some ⟨q.input,q.reads.getD 0,q.writes,q.extended⟩,some q.output,
    none,.progress,none,q.reads.isSome⟩

@[coder_level 1] def receipt (q : Request) (quote : Nat) : Receipt :=
  let r := raw q
  let price := if r.cacheMeasured then ProviderCache.meter q else none
  {r with charge := some (price.getD quote * 1000), quote := some (quote * 1000)}

@[coder_level 2] theorem measured {q : Request} (quote : Nat) (reads : q.reads.isSome = true)
    (ok : (raw q).sample.isSome = true) :
    let r := receipt q quote
    r.cacheMeasured = true ∧ r.amount = (raw q).amount ∧
    r.charge = some ((ProviderCache.charge q).getD quote * 1000) := by
  have measured : (raw q).cacheMeasured = true := by
    unfold Receipt.cacheMeasured
    simp [show (raw q).readsMeasured = true from reads,ok]
  exact ⟨measured,rfl,by simp [receipt,measured,ProviderCache.measured_meter q reads]⟩

@[coder_level 2] theorem missing {q : Request} (quote : Nat) (reads : q.reads = none)
    (positive : q.input ≠ 0) :
    let r := receipt q quote
    r.cacheMeasured = false ∧ r.charge = some (quote * 1000) ∧
    r.amount = (raw {q with reads := some 0}).amount ∧ EstimatedTrail.gap r = true := by
  have measured : (raw q).cacheMeasured = false := by
    simp [raw,reads,Receipt.cacheMeasured,Receipt.sample,Option.bind_eq_bind]
    cases Pricing.split ⟨q.input,0,q.writes,q.extended⟩ <;> simp [positive]
  have same : (raw q).amount = (raw {q with reads := some 0}).amount := by
    simp [raw,reads,Receipt.amount,Receipt.sample]
  exact ⟨measured,by simp [receipt,measured],same,by
    simp [EstimatedTrail.gap,Physical.estimate,show (receipt q quote).cacheMeasured = false from measured]⟩

@[coder_level 3] theorem invalid {q : Request} (quote : Nat) (bad : (raw q).sample = none)
    {s : AccountedGoal.Joint} {g : Goal.State} (goal : s.localState.goal = some g)
    (on : g.status = .active) {cap : Nat} (limit : g.budget = some cap) (room : g.used < cap)
    (j : MultiWindow.Job) :
    let r := receipt q quote
    let t := SummaryCut.post s r
    r.charge = some (quote * 1000) ∧ r.amount = none ∧ r.call.counted = false ∧
    t.localState.goal = some {g with status := .usageLimited} ∧
    t.meter.bill = Accounting.record s.meter.bill r.call ∧
    SummaryGuard.check false s t j = ⟨false,false,false⟩ ∧
    SummaryGuard.check true s t j = ⟨true,true,false⟩ ∧
    MultiWindow.step t (.turn j) = t ∧ MultiWindow.receipts t (.turn j) = [] ∧
    MultiWindow.keys t (.turn j) = [] := by
  intro r t
  have measured : (raw q).cacheMeasured = false := by simp [Receipt.cacheMeasured,bad]
  have amount : r.amount = none := by
    change (raw q).amount = none
    simp [Receipt.amount,bad]
  have stopped : t.localState.goal = some {g with status := .usageLimited} := by
    rw [(SummaryCut.live_goal goal on r).1]
    simp [Goal.settle,on,amount,limit,Nat.not_le.mpr room]
  have held : Lifecycle.active s.localState = true := by simp [Lifecycle.active,goal,on]
  have off : Lifecycle.active t.localState = false := by simp [Lifecycle.active,stopped]
  exact ⟨by simp [r,receipt,measured],amount,by simp [Receipt.call,amount],stopped,
    (SummaryCut.ledger s r).1,SummaryGuard.revoked held off j⟩

end Coder.System.QuotedPart
