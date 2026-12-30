import Coder.System.ReportPath
import Coder.Pricing

/-! Two logical visits with a synthetic unpriced provider. A bare 503
has retry room, but a disclosed usage report ends the second request.
Both schedules have identical lifetime spending and goal accounting. -/
namespace Coder.System.FailureReport.Replay
open ResponsesPort

@[coder_level 0] def reading (input reads writes out quote : Nat) : Session.Receipt :=
  let counts := some (Pricing.Counts.mk input reads writes 0)
  let price := Pricing.call counts out [] (some quote)
  ⟨counts,some out,price.charge,.progress,some price.quote,true⟩

@[coder_level 0] def opening := reading 100 80 5 7 10000
@[coder_level 0] def ending := reading 10 8 2 7 20000
@[coder_level 0] def cfg : Session.Config := ⟨17,42,8,some 36,4,some 20000000⟩

@[coder_level 2] def request (graph : Bool) : Request :=
  let s := (Session.advance cfg graph ⟨Session.initial cfg,[],[10]⟩ opening).state
  let id := Session.fresh cfg s
  let l := (if graph then Session.ticket cfg s else Session.nativeTicket cfg s).getD ⟨0,[]⟩
  ⟨cfg,s,id,Session.dispatched s l,1,some 0⟩

@[coder_level 3] theorem opened (graph : Bool) : Opened (request graph) := by
  have h : Reachable (Session.machine cfg) (Session.initial cfg) :=
    .start ⟨rfl,by simp [Session.Admissible,cfg]⟩
  refine ⟨Session.advance_reachable cfg graph ⟨Session.initial cfg,[],[10]⟩ opening h,?_⟩
  cases graph <;> rfl

@[coder_level 0] def script (disclosed : Bool) : List Envelope :=
  [.busy 0 (if disclosed then some ending else none),.answer ending]

@[coder_level 4] theorem contrast (graph : Bool) :
    let q := request graph
    let b := done q [0] ending
    let f := done q [] (report ending).receipt
    Opened q ∧ select q [] (script false) = some ([0],⟨false,ending⟩) ∧
    select q [] (script true) = some ([],report ending) ∧ Fits (.ok ending) ∧
    q.before.goal.used = 27 ∧ q.before.bill.calls = 1 ∧
    b.live.bill = f.live.bill ∧ b.live.goal = f.live.goal ∧
    b.io.issued = 2 ∧ f.io.issued = 1 ∧ f.live.goal.status = .budgetLimited ∧
    f.live.goal.used = 36 ∧ f.live.bill.calls = 2 ∧ f.live.bill.cost = 30000000 ∧
    Spending.policy cfg.cap (Session.spent f.live) = .reached := by
  intro q b f
  refine ⟨opened graph,?_⟩
  refine ⟨?_,?_,⟨rfl,rfl⟩,?_,?_,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · cases graph <;> rfl
  · cases graph <;> rfl
  all_goals dsimp only [f,q]; cases graph <;> decide +kernel

@[coder_level 1] def event (post turn stamp : Nat) (r : Session.Receipt) : List Nat :=
  let c := r.call
  [post,turn,stamp,c.input,c.cached,(r.sample.map (·.written)).getD 0,c.output,
   r.cacheMeasured.toNat,c.counted.toNat,c.charge.isSome.toNat,
   c.charge.getD 0 / 1000,c.quote / 1000]

@[coder_level 4] def row (graph disclosed : Bool) : List Nat := Id.run do
  let q := request graph
  let some (ds,t) := select q [] (script disclosed) | return []
  let terminal := done q ds t.receipt
  let s := if t.failed then exit terminal.live else terminal.live
  let g := s.goal
  let b := s.bill
  let posts := 1 + terminal.io.issued
  let status := match g.status with
    | .paused => 1 | .usageLimited => 2 | .budgetLimited => 3 | _ => 0
  let cap := Spending.policy cfg.cap (Session.spent s) == .reached
  let budget := g.budget.any (· ≤ g.used)
  return [graph.toNat,disclosed.toNat,posts,ds.length,b.calls] ++
    event 1 q.before.goal.turn q.before.bill.calls opening ++
    event posts g.turn b.calls t.receipt ++
    [b.cost / 1000,g.used,b.calls,s.estimated.toNat,status,(!b.priced).toNat,(!b.complete).toNat,
     if t.failed then 3 else 1,if t.failed then 3 else 2,t.failed.toNat,t.failed.toNat,
     budget.toNat,cap.toNat,b.extra / 1000,g.budget.getD 0,cfg.cap.getD 0 / 1000]

end Coder.System.FailureReport.Replay

namespace Coder
open System.FailureReport.Replay

@[coder_level 4] def goalRetryUsage := [false,true].flatMap fun g => [false,true].map (row g)

end Coder
