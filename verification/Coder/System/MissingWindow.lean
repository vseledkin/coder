import Coder.System.RouteCases
import Coder.System.RouteClaim
import Coder.System.Decision

/-! One normalized text reply per logical turn. The peer returned a reply,
not necessarily token counts or a price. Admission counts rejected attempts
without receipts; the private path sees one logical call, not those attempts. -/
namespace Coder.System.MissingWindow
open Session Route RouteCases Handles

variable {c : Config} {i : Nat} {s p : State} {r : Reply} {f : Frame}

-- Link the admission sampler to the actual pre-send session and to the
-- posted private window. Input latches and the inbox sample remain visible.
@[coder_level 3] theorem admitted {a : VisitReplay.Sample} (sync : Admission.Synced c a)
    (w : Window c i a.state p r f) (graph : Bool) (misses : Nat) :
    let t := Admission.settle c graph a misses false r.receipt
    let u := observe c p r
    Admission.grant c graph a.state = some p.tickets ∧
    Permit c a.state (.send (fresh c a.state)) ∧ Admission.Synced c t ∧
    t.billed = a.attempts + misses + 1 ∧
    u = Sample.sampled (r.changes.foldl Sample.apply r.inbox) (PendingInputs.latched t.state r.signals) ∧
    u.bill = Accounting.record a.state.bill r.receipt.call ∧
    u.tickets.left + 1 = a.state.tickets.left := by
  intro t u
  obtain ⟨live,hit,_⟩ := align w
  obtain ⟨_,l,grant,rfl⟩ := sent c hit
  have ok : Admission.grant c graph a.state = some l := (Admission.common_grant graph live).trans grant
  obtain ⟨next,permit,_,fuel,bill,position,_⟩ := Admission.preserve sync ok misses false r.receipt
  have eq : t.state = posted c (dispatched a.state l) r.receipt := by
    simp [t,Admission.settle,advance,← native_agrees c live,grant,step,dispatched,fresh]
  have same : u = Sample.sampled (r.changes.foldl Sample.apply r.inbox)
      (PendingInputs.latched t.state r.signals) := by rw [eq]; rfl
  refine ⟨ok,permit,next,position,same,?_,?_⟩
  · rw [same]; unfold Sample.sampled; split <;> exact bill
  · rw [same]; unfold Sample.sampled; split <;> exact fuel

-- Reachability gives *strict* room before settlement. This matters because
-- Goal.settle gives exhaustion priority even when the new amount is absent.
@[coder_level 3] theorem absent (w : Window c i s p r f) (missing : r.receipt.amount = none) :
    let u := observe c p r
    u.goal = (if c.budget.isSome then {p.goal with status := .usageLimited}
      else Goal.settle p.goal none r.receipt.update) ∧
    u.goal.used = s.goal.used ∧ u.estimated = true ∧ u.bill.calls = s.bill.calls + 1 ∧
    u.bill.complete = false ∧ u.bill.priced = (s.bill.priced && r.receipt.charge.isSome) ∧
    spent u = Accounting.publish (s.bill.priced && r.receipt.charge.isSome) (u.bill.cost + u.bill.extra) := by
  intro u
  obtain ⟨live,hit,_⟩ := align w
  have out := (PendingInputs.settlement c live hit r.signals r.receipt).2
  obtain ⟨_,_,bill,goal,_⟩ := Sample.settled c (out.settled i) (r.changes.foldl Sample.apply r.inbox)
  have paid : u.bill = Accounting.record s.bill r.receipt.call := bill.trans out.ledger
  have metered : u.goal = Goal.settle p.goal r.receipt.amount r.receipt.update := (source w).2.2.2.1
  have reach : Reachable (machine c) p := .next live (show (machine c).step s (.send (fresh c s)) p from hit)
  obtain ⟨_,budget,space⟩ := ((safe c).reachable reach).1
  have active : p.goal.status = .active := (balanced c reach).1 (by
    obtain ⟨_,_,_,rfl⟩ := sent c hit; rfl)
  have priced : u.bill.priced = (s.bill.priced && r.receipt.charge.isSome) := by rw [paid]; rfl
  refine ⟨?_,?_,?_,by rw [paid]; rfl,?_,priced,by rw [spent,priced]⟩
  · rw [metered,missing]
    cases e : c.budget with
    | none => rfl
    | some n =>
      have mem := budget.trans e
      have room := space active n mem
      simp [Goal.settle,active,mem,Nat.not_le_of_gt room]
  · exact (congrArg Goal.State.used goal).trans (out.units.trans (by simp [missing]))
  · simp only [u,observe,Sample.sampled]; split <;>
      simp [posted,PendingInputs.latched,missing,active]
  · rw [paid]; simp [Accounting.record,Receipt.call,missing]

-- No spending hypothesis. A usage stop is a skip (or the earlier visit
-- limit), never the unknown-price fault. Both controllers deny admission.
@[coder_level 3] theorem stopped (w : Window c i s p r f) (missing : r.receipt.amount = none)
    {n : Nat} (budget : c.budget = some n) :
    let u := observe c p r
    u.goal.status = .usageLimited ∧
    Refused c i s p r f (if c.limit ≤ i+1 then .limit else .skip) ∧
    (∀ graph, Admission.grant c graph u = none) ∧
    (∀ graph inbox, Decision.checked (Decision.choose c graph u inbox) = false) ∧
    (∀ ms x, HandlePath.Run c u (.final f.host) ms x →
      (.ask,.sent) ∉ ms.filterMap (HandlePath.emit c i)) ∧
    ∀ es, Continuation.Frozen c u (List.foldl (Progress.attempt c) u es) := by
  intro u
  have status : u.goal.status = .usageLimited := by rw [(absent w missing).1,budget]; rfl
  have eq : (outcome c p r f).2 = (if c.limit ≤ i+1 then .limit else .skip) := by
    rw [classify w]; simp [callback,show (observe c p r).goal.status = _ from status]
  have no : (outcome c p r f).2 ≠ .delivered := by rw [eq]; split <;> decide
  have denial := RouteClaim.denied w no []
  have ready := (align w).2.2.2.settled
  refine ⟨status,refuse w eq (by split <;> decide),fun g => ?_,?_,denial.2.2.2.2.2,fun es => ?_⟩
  · exact (Admission.common_grant g ready.1).trans denial.1
  · intro graph inbox
    apply Bool.eq_false_iff.mpr
    intro checked
    have active := ((Decision.sampled_cost c graph u inbox).1.mp checked).2.2.1
    rw [status] at active; contradiction
  · exact (Continuation.freeze c ready (.goal (by rw [status]; decide)) es).1

-- An accepted progress reply need not have usage. Without a token budget
-- the ordinary post-charge policy, turn allowance and inhibitors decide.
@[coder_level 3] theorem permitted (w : Window c i s p r f) (missing : r.receipt.amount = none)
    (text : r.receipt.update = .progress) (graph : Bool) (q : Reply) :
    let u := observe c p r
    (Continue c i s p r f q ↔ (Admission.grant c graph u).isSome = true) ∧
    (Continue c i s p r f q ↔ c.budget = none ∧ 0 < p.tickets.left ∧
      r.signals = [] ∧ inboxLines r = [] ∧ Spending.policy c.cap (spent u) = .allow) := by
  intro u
  have al := (align w).2.2.2
  have yes : Continue c i s p r f q ↔ (outcome c p r f).2 = .delivered :=
    ⟨fun go => go.delivered,fun h => advanceWindow w h q⟩
  obtain ⟨_,_,_,_,ticketed,_,_,sent,_⟩ := decision al
  have active : p.goal.status = .active := by
    obtain ⟨_,send,_⟩ := align w
    obtain ⟨_,l,ok,rfl⟩ := Session.sent c send
    exact (ticket_spec c _ l ok).1.2.2.2.2.1
  have status : u.goal.status = .active ↔ c.budget = none := by
    rw [(absent w missing).1]
    cases e : c.budget with
    | some => simp
    | none =>
      have live := (align w).1
      have send := (align w).2.1
      have reach : Reachable (machine c) p := .next live (show (machine c).step s (.send (fresh c s)) p from send)
      have budget := ((safe c).reachable reach).1.2.1
      simp [Goal.settle,active,budget,e,text]
  obtain ⟨_,_,eq,_,_,_,_,test⟩ := source w
  rw [eq] at test
  rw [Admission.common_grant graph al.settled.1,yes,← status]
  exact ⟨sent.trans ticketed,test⟩

namespace Controls
open RouteCases.Controls (regular text middle handoff unpriced)

-- Change the token evidence alone. Preserve the normalized one-cent
-- charge/quote and all existing paid-prefix fields.
@[coder_level 1] def omitted : Reply :=
  {text with receipt := {text.receipt with counts := none, output := none}}

@[coder_level 1] def zero : Reply :=
  {text with receipt := {text.receipt with counts := some ⟨0,0,0,0⟩, output := some 0}}

@[coder_level 3] def firstPaid (g : Bool) := Admission.reminder
    (Admission.settle regular g {state := initial regular} 0 false text.receipt)

-- First logical charge and saved reminder; build the actual sample, not
-- just a freely chosen Synced structure with the same aggregate totals.
@[coder_level 4] theorem secondWindow (g : Bool) (x : Reply) :
    let a := firstPaid g
    Admission.Synced regular a ∧ a.reminders = 1 ∧ a.state.goal.used = 27 ∧
    Continue regular 0 (initial regular) (sentState regular (initial regular))
      RouteCases.Controls.withdrawn (expected 3 0) x ∧
    Window regular 1 a.state (sentState regular a.state) x (expected 3 1) := by
  have init := Admission.start regular (by simp [Admissible,regular,RouteCases.Controls.cfg,fixture,Option.mem_def])
  have grant : Admission.grant regular g (initial regular) = some (RouteCases.debit regular (initial regular)) := by
    cases g <;> rfl
  have one := (Admission.preserve init grant 0 false text.receipt).1
  refine ⟨(Admission.saved one).1,rfl,?_,(handoff x).2.1,?_⟩
  · cases g <;> rfl
  · cases g <;> exact (handoff x).2.2.1

-- Same first reply, same second attempt, same goal units, and even the
-- same protected spending: only the zero sample authorizes another ask.
@[coder_level 4] theorem contrast (g : Bool) (misses : Nat) :
    let a := firstPaid g
    let s := a.state
    let p := sentState regular s
    let x := observe regular p omitted
    let y := observe regular p zero
    let z := observe regular p unpriced
    let b := Admission.settle regular g a misses false omitted.receipt
    omitted.receipt.amount = none ∧ zero.receipt.amount = some 0 ∧
    Admission.Synced regular b ∧ b.billed = 1 + misses + 1 ∧ b.state = x ∧
    x.bill.calls = 2 ∧ x.bill.complete = false ∧ x.estimated = true ∧ x.goal.used = 27 ∧
    x.goal.status = .usageLimited ∧ spent x = some 20000000 ∧
    Spending.policy regular.cap (spent x) = .allow ∧
    Decision.choose regular g x omitted.inbox = (if g then .inactive else .bypass) ∧
    Refused regular 1 s p omitted (expected 3 1) .skip ∧
    y.bill.complete = true ∧ y.estimated = false ∧ y.goal.used = x.goal.used ∧ spent y = spent x ∧
    Decision.choose regular g y zero.inbox = .saved ∧ Continue regular 1 s p zero (expected 3 1) text ∧
    z.bill.complete = true ∧ z.goal.status = .active ∧ spent z = none ∧
    Decision.choose regular g z unpriced.inbox = .denied .unknown ∧
    Refused regular 1 s p unpriced (expected 3 1) .fault := by
  intro a s p x y z b
  obtain ⟨sync,_,_,_,w⟩ := secondWindow g omitted
  obtain ⟨_,_,posted,billed,matchState,_⟩ := admitted sync w g misses
  obtain ⟨status,off,_⟩ := stopped w rfl (n := 81) rfl
  have next := advanceWindow (secondWindow g zero).2.2.2.2 (by cases g <;> rfl) text
  have fault := RouteCases.Controls.unknown.2.2.2.2.2
  refine ⟨rfl,rfl,posted,billed,?_,?_,?_,?_,?_,status,?_,?_,?_,off,?_,?_,?_,?_,?_,next,?_,?_,?_,?_,?_⟩
  · unfold x p s a; rw [matchState]
    change b.state = PendingInputs.latched b.state []
    simp [PendingInputs.latched]
  all_goals cases g <;> first | exact fault | decide +kernel

-- With no token budget, even a real approved next send plus both existing
-- posting projections cannot certify usage completeness. Do not infer it
-- from starts, cumulative units, status, or the accepted attempt number.
@[coder_level 4] theorem blind (g : Bool) :
    let c := {regular with budget := none}
    let a : VisitReplay.Sample := {state := initial c}
    let p := sentState c a.state
    let x := Admission.settle c g a 0 false omitted.receipt
    let y := Admission.settle c g a 0 false zero.receipt
    Admission.Synced c x ∧ Admission.Synced c y ∧
    x.state = observe c p omitted ∧ y.state = observe c p zero ∧
    Admission.event c x 5 1 = Admission.event c y 5 1 ∧
    VisitReplay.fields 9 x = VisitReplay.fields 9 y ∧
    x.state.goal = y.state.goal ∧ x.state.bill.complete = false ∧ y.state.bill.complete = true ∧
    x.state.estimated = true ∧ y.state.estimated = false ∧
    Continue c 0 a.state p omitted (expected 3 0) text ∧
    Continue c 0 a.state p zero (expected 3 0) text := by
  intro c a p x y
  have ok : Admissible c := by simp [Admissible,c,Option.mem_def]
  have w (r : Reply) : Window c 0 a.state p r (expected 3 0) :=
    first ok ⟨by decide,by decide⟩ (by decide) r
  have sync := Admission.start c ok
  have more := (permitted (w omitted) rfl rfl g text).2.mpr
    ⟨rfl,by decide,rfl,rfl,by decide +kernel⟩
  refine ⟨(admitted sync (w omitted) g 0).2.2.1,(admitted sync (w zero) g 0).2.2.1,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,more,advanceWindow (w zero) (by decide +kernel) text⟩
  all_goals cases g <;> first | rfl | decide +kernel

end Controls
end Coder.System.MissingWindow
