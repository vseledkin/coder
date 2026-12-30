import Coder.System.RouteDebt
import Coder.System.ParkReplay

/-! Direct Responses on an unpriced route. Change only the saved base,
not the connection ID. Check the failed Perform *before* budget gating,
including complete all-zero usage. No tool authority from session.json. -/
namespace Coder.System.Authority.RefusalReplay
open BoundRequest
open PrefixReplay (rank)
open RouteDebt (changed)

@[coder_level 0] inductive Case | below | equal | over | zero
  deriving DecidableEq

@[coder_level 1] def counts : Case → Pricing.Counts
  | .below => ⟨40,8,0,0⟩
  | .equal => ⟨40,7,0,0⟩
  | .over => ⟨40,0,0,0⟩
  | .zero => ⟨0,0,0,0⟩

variable (c : Case)
@[coder_level 2] def answer : Session.Receipt :=
  let out := if c == .zero then 0 else 2
  let price := Pricing.call (some (counts c)) out [] none
  ⟨some (counts c),some out,price.charge,.progress,none,true⟩

@[coder_level 2] def job : Job := {PrefixReplay.job with receipt := answer c,single := rfl}
@[coder_level 2] def task := recovery (job c) ParkReplay.record.base

@[coder_level 3] def disk (i : Nat) : Recovery.Disk :=
  let d := Recovery.interrupt (task c) .reserved
  if i = 0 then {d with pending := false}
  else if i < 3 then d
  else (List.replicate (i - 4) (task c)).foldl (fun d t => Recovery.reopen t d)
    (RefusedPost.image (task c) .parked)

@[coder_level 3] theorem refused :
    observe (job c) changed = .response .performRejected ∧
    cleanup (job c) changed = some (atRefusal (job c) changed) ∧
    (answer c).amount.isSome ∧ (answer c).cacheMeasured ∧ (answer c).charge = none := by
  cases c <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem stable (i : Nat) (done : 3 ≤ i) :
    let t := disk c i
    t.session.bill = (closed (job c)).writer.goal.meter.bill ∧
    t.session.goal.used = Lifecycle.used (closed (job c)).writer.goal.localState ∧
    t.session.goal.used = (answer c).amount.getD 0 ∧ t.billing.entries = 1 ∧
    t.session.bill.calls = 1 ∧ t.session.estimated = false ∧ t.repairs = 0 ∧
    t.session.goal.status = (if c = .equal ∨ c = .over then .budgetLimited else .paused) := by
  have eq : disk c i = RefusedPost.image (task c) .parked := by
    simp [disk,show i ≠ 0 by omega,show ¬ i < 3 by omega,RefusedPost.repeated]
  rw [eq]
  cases c <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

@[coder_level 4] theorem priority :
    let p := PrefixReplay.reads false
    observe (job .below) p = .response .spawnGate ∧
    observe (job .zero) p = .response .spawnGate ∧
    observe (job .equal) p = .response .goalStopped ∧
    observe (job .over) p = .response .goalStopped ∧
    observe (job .equal) changed = .response .performRejected ∧
    observe (job .over) changed = .response .performRejected := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] def row (i : Nat) : List Nat :=
  let j := job c
  let a := answer c
  let s := disk c i
  let prev := disk c (i-1)
  let g := s.session.goal
  let l := s.session.bill
  let b := s.billing
  let t := s.transcript
  let done := decide (i ≥ 3)
  let fresh := decide (i > 0)
  let opens := i - 4
  let pending := cleanup j changed
  let log := if done then (pending.map (·.audit)).getD [] else []
  let last := (b.last == some (paid j).stamp).toNat
  let lost := t.replies
  let tools := ToolOrigin.tools (TerminalRecheck.initial (BoundRequest.origin j)) (turn j).state
  let uses := b.entries
  let failed := (done && pending.isSome).toNat
  let locks := samples j
  let base := if i < 2 then 1 else 2
  let cap := g.budget.getD 0
  let code := match c with | .below => 0 | .equal => 1 | .over => 2 | .zero => 3
  let seen := fun n => if fresh then n else 0
  let frame := if i = 0 then 1 else if i ≠ 3 then 0 else if g.status == .paused then 2 else 3
  [i,locks[0]?.getD 0,locks[if done then 4 else i+1]?.getD 0,base,
    if done then 2 else 1,(turn j).state.tickets.used.length,tools.length,rank tools .shell,
    rank tools .read,rank tools .update,s.pending.toNat,s.pending.toNat,t.generation,
    ParkReplay.status g.status,cap,g.used,s.session.estimated.toNat,
    if done then 2 else 1,1+opens,opens,1,1,0,0,failed,failed,
    uses,uses-prev.billing.entries,s.repairs,s.repairs-prev.repairs,last,b.receipt.toNat,
    l.calls,l.calls,t.totals.tools,t.totals.bash,l.input,l.cached,0,l.output,l.complete.toNat,
    l.priced.toNat,1+2*lost,lost,lost,log.count .turn,log.count (.effect (turn j).id),0,1,
    (fresh && g == prev.session.goal).toNat,(fresh && l.calls == prev.session.bill.calls).toNat,1,
    code,base,1,1,1,1,(opens > 0 : Bool).toNat,cap-g.used,if g.used < cap then 1 else if g.used = cap then 2 else 3,
    seen a.cacheMeasured.toNat,seen (counts c).input,seen (counts c).cached,seen (counts c).written,
    seen (a.output.getD 0),seen (a.amount.getD 0),(done && a.cacheMeasured).toNat,
    g.used-prev.session.goal.used,(fresh && t.generation == prev.transcript.generation).toNat,1,frame]

end Coder.System.Authority.RefusalReplay
namespace Coder
open System.Authority.RefusalReplay in
@[coder_level 3] def ttyRefusal := ([.below,.equal,.over,.zero] : List Case).flatMap fun c =>
  (List.range 7).map (row c)
end Coder
