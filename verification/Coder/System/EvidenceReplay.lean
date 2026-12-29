import Coder.System.PriceWindow

/-! Same 100-unit goal and cap. No retries, provider quote, tools executed,
inputs in the queue or cancellations. A missing tariff is not zero spend. -/
namespace Coder.System.EvidenceReplay
open Session Route RouteCases Handles

-- No complete rate vector for these 80 reads: the configured input
-- and output rates cannot price the request on their own.
@[coder_level 0] def tariff : Basis.Tariff := ⟨"local","responses",[],false,none,none,none⟩
@[coder_level 0] def usage : Basis.Usage := ⟨100,some 80,5,0,7,none⟩

@[coder_level 1] def answer (counts : Bool) : Reply :=
  let receipt := if counts then Basis.receipt tariff usage
    else Receipt.mk none none none .progress none false
  {receipt,inbox := .plain [] []}

@[coder_level 3] def pay (g counts : Bool) :=
  Admission.settle Veto.cfg g {state := initial Veto.cfg} 0 false (answer counts).receipt

@[coder_level 4] theorem witness (g counts : Bool) :
    let c := Veto.cfg
    let s := initial c
    let p := sentState c s
    let r := answer counts
    let a := pay g counts
    let t := a.state
    let d := Decision.choose c g t r.inbox
    ProviderCache.charge (Basis.request tariff usage) = none ∧
    r.receipt.amount = (if counts then some 27 else none) ∧
    Admission.Synced c a ∧ t = observe c p r ∧ t.bill.calls = 1 ∧
    spent t = none ∧ t.bill.complete = counts ∧ t.estimated = !counts ∧
    d = (if counts then .denied .unknown else if g then .inactive else .bypass) ∧
    Refused c 0 s p r (expected c.limit 0) (if counts then .fault else .skip) ∧
    (∀ g', Admission.grant c g' t = none) ∧
    (∀ es, Continuation.Frozen c t (List.foldl (Progress.attempt c) t es)) := by
  intro c s p r a t d
  have ok : Admissible c := by simp [Admissible,c,Veto.cfg,fixture,Option.mem_def]
  have w : Window c 0 s p r (expected c.limit 0) := first ok ⟨by decide,by decide⟩
    (by simp [c,Veto.cfg,Option.mem_def]) r
  have sync : Admission.Synced c a := (MissingWindow.admitted (Admission.start c ok) w g 0).2.2.1
  have eq : t = observe c p r := by cases g <;> cases counts <;> rfl
  have unknown : r.receipt.charge = none := by
    cases counts
    · rfl
    · exact Basis.unavailable tariff usage (by decide) rfl
  obtain ⟨price,_,calls,off,frozen,why⟩ := PriceWindow.capped w (n := 40000000) rfl unknown
  refine ⟨by decide,?_,sync,eq,eq ▸ ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases counts <;> decide +kernel
  · exact calls
  · rw [eq]; exact price
  · cases g <;> cases counts <;> rfl
  · cases g <;> cases counts <;> rfl
  · cases g <;> cases counts <;> decide +kernel
  · have why' := why (by decide) (by cases counts <;> rfl)
    cases counts <;> exact why'
  · rw [eq]; exact off
  · rw [eq]; exact frozen

-- Capture actual distinctions between skipped, sampled and failed delivery.
-- Owner and stamp are relations: no public UUIDs or timestamps.
@[coder_level 4] def row (g counts : Bool) : List Nat :=
  let c := Veto.cfg
  let r := (answer counts).receipt
  let a := pay g counts
  let t := a.state
  let d := Decision.choose c g t (.plain [] [])
  let seen := d != .bypass
  let checked := Decision.checked d
  let cost := if checked then Admission.decision (Spending.policy c.cap (spent t)) else 0
  let saved := (d == .saved).toNat
  let fault := callback c t == .fault
  let visit := (expected c.limit 0).answer.visit
  [g.toNat,counts.toNat,2 * r.counts.isSome.toNat,r.quote.isSome.toNat,r.cacheMeasured.toNat,
   t.bill.complete.toNat,r.charge.isSome.toNat,t.bill.priced.toNat,t.bill.cost / 1000,
   t.bill.input,t.bill.cached,(r.sample.map (·.written)).getD 0,t.bill.output,t.estimated.toNat,
   t.goal.used,Decision.status t.goal.status,seen.toNat,2 * seen.toNat,seen.toNat,
   if seen then 1 + (t.goal.status == .active).toNat else 0,checked.toNat,cost,
   (checked && c.cap.isSome).toNat,(checked && (spent t).isSome).toNat,saved,
   if g then visit + 1 else 0,if g then visit + 2 else 0,if g then 1 + fault.toNat else 0,
   t.goal.turn,if g then a.starts else 0,t.tickets.used.length,a.attempts,a.starts,t.bill.calls,
   a.reminders + saved,if fault then 3 else 1,Decision.status (Goal.reopen t.goal).status,
   (t.view == some c.owner).toNat,(a.accepted == a.billed && a.billed == t.bill.calls).toNat]

end Coder.System.EvidenceReplay

@[coder_level 4] def Coder.foregroundEvidence := [false,true].flatMap fun g =>
  [false,true].map (System.EvidenceReplay.row g)
