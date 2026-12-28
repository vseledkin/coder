import Coder.System.Replay

/-! Token conservation across all prefixes of a fresh foreground goal.
The goal and session start at zero. Natural counters model non-saturating
runs. Amounts are independent of money, retries and wire parsing. -/
namespace Coder.System.Session

@[coder_level 1] theorem Receipt.sample_valid (r : Receipt) (x : Pricing.Counts)
    (h : r.sample = some x) : Pricing.Valid x ∧ r.call.input = x.input := by
  cases hc : r.counts with
  | none => simp [sample,hc] at h
  | some c =>
    cases hr : r.readsMeasured <;> simp [sample,hc,hr,Option.bind_eq_some_iff] at h
    all_goals
      obtain ⟨⟨_,split⟩,rfl⟩ := h
      refine ⟨?_, by simp [call,hc]⟩
      apply Classical.byContradiction
      intro bad
      simp [Pricing.invalid _ bad] at split

@[coder_level 1] theorem Receipt.balance (r : Receipt) :
    r.call.cached ≤ r.call.input ∧
    (r.call.counted = true → r.amount.getD 0 + r.call.cached = r.call.input + r.call.output) := by
  cases hs : r.sample with
  | none => simp [call,amount,hs]
  | some c =>
    obtain ⟨valid,input⟩ := r.sample_valid c hs
    have bound := valid.1
    rw [input]
    cases ho : r.output with
    | none => simp [call,amount,hs,ho]; omega
    | some n => simp [call,amount,hs,ho,Goal.cache_partition c n valid]; omega

-- A pending call was admitted while active. Without this producer guarantee
-- the ledger could advance while Goal.settle ignores an inactive goal.
@[coder_invariant] def Balanced (s : State) : Prop :=
  (s.pending = true → s.goal.status = .active) ∧ s.bill.cached ≤ s.bill.input ∧
  (s.bill.complete = true → s.goal.used + s.bill.cached = s.bill.input + s.bill.output) ∧
  (s.bill.complete = false → s.estimated = true)

theorem balanced_post (c : Config) (s : State) (r : Receipt) (ok : Balanced s)
    (owed : s.pending = true) : Balanced (posted c s r) := by
  obtain ⟨active,bound,total,incomplete⟩ := ok
  obtain ⟨reads,units⟩ := r.balance
  have live := active owed
  refine ⟨by simp [posted],Nat.add_le_add bound reads,?_,?_⟩
  · simp only [posted,Accounting.record,Bool.and_eq_true,Goal.settle,live,ne_eq,not_true_eq_false,
      ↓reduceIte]
    rintro ⟨before,now⟩
    have := total before
    have := units now
    omega
  · cases old : s.bill.complete with
    | false => simp [posted,incomplete old]
    | true => cases h : r.amount <;> simp [posted,Accounting.record,Receipt.call,h,live,old]

theorem balanced (c : Config) {s : State} (h : Reachable (machine c) s) : Balanced s := by
  induction h with
  | start init => obtain ⟨rfl,_⟩ := init; simp [Balanced,initial]
  | @next s e t _ hit ih =>
    change step c s e = some t at hit
    cases e with
    | send id =>
      obtain ⟨_,l,grant,rfl⟩ := sent c hit
      have active := (ticket_spec c s l grant).1.2.2.2.2.1
      exact ⟨fun _ => active,ih.2⟩
    | post id r =>
      simp [step] at hit
      rw [← hit.2]
      exact balanced_post c s r ih hit.1.1
    | _ => simp [step] at hit; subst t; exact ih

-- No read count: use all input as the upper bound. Missing output is
-- different: retain a good cache sample but don't settle a partial total.
@[coder_level 1] theorem Receipt.unknown_reads (x : Pricing.Counts) (out : Nat)
    (ok : Pricing.Valid {x with cached := 0}) (r : Receipt)
    (counts : r.counts = some x) (missing : r.readsMeasured = false) (output : r.output = some out) :
    r.amount = some (x.input + out) ∧ (r.cacheMeasured = true ↔ x.input = 0) := by
  have hs : r.sample = some {x with cached := 0} := by
    simp [sample,counts,missing,Pricing.valid_split _ ok]
  simp [amount,cacheMeasured,hs,missing,output,Goal.cache_partition _ _ ok]

@[coder_level 1] theorem Receipt.rejected (x : Pricing.Counts) (bad : ¬ Pricing.Valid x) (r : Receipt)
    (counts : r.counts = some x) (measured : r.readsMeasured = true) :
    r.call.input = x.input ∧ r.call.cached = 0 ∧ r.amount = none ∧ r.cacheMeasured = false := by
  have hs : r.sample = none := by simp [sample,counts,measured,Pricing.invalid _ bad]
  simp [call,counts,hs,amount,cacheMeasured]

@[coder_level 1] theorem Receipt.missing_output (r : Receipt) (x : Pricing.Counts) (good : r.sample = some x)
    (missing : r.output = none) : r.amount = none ∧ r.call.cached = x.cached := by
  simp [amount,call,good,missing]

@[coder_level 2] theorem estimate_sticky (c : Config) {s t : State} {e : Event}
    (hit : step c s e = some t) (prior : s.estimated = true) : t.estimated = true := by
  cases e with
  | send id => obtain ⟨_,_,_,rfl⟩ := sent c hit; exact prior
  | post id r => simp [step] at hit; simp [← hit.2,posted,prior]
  | _ => simp [step] at hit; subst t; exact prior

end Coder.System.Session

namespace Coder.System.GoalMeter
open Session

@[coder_level 0] def samples : List Receipt :=
  let finish := fun (x : Option Pricing.Counts) (out : Option Nat) (reads : Bool) =>
    {counts := x, output := out, charge := none, update := .complete, readsMeasured := reads : Receipt}
  [finish (some ⟨10,0,0,0⟩) (some 7) true,
   finish (some ⟨10,0,0,0⟩) (some 7) false,
   finish (some ⟨10,11,0,0⟩) (some 7) true,
   finish (some ⟨10,8,3,0⟩) (some 7) true,
   finish (some ⟨10,8,0,0⟩) none true,
   finish (some ⟨0,0,0,0⟩) (some 7) false,
   finish none (some 7) false,
   finish none none false,
   finish (some ⟨10,8,2,0⟩) (some 7) true]

@[coder_level 4] def finish (graph : Bool) (r : Receipt) :=
  let c := fixture 44
  let start := advance c graph {state := initial c} (measured .progress)
  (advance c graph start r).state

@[coder_level 2] theorem reachable (graph : Bool) (r : Receipt) :
    Reachable (machine (fixture 44)) (finish graph r) := by
  apply advance_reachable
  apply advance_reachable
  exact .start ⟨rfl,by simp [fixture,Admissible,Option.mem_def]⟩

@[coder_level 4] theorem witnesses :
    let zero := finish false (samples[0]'(by decide))
    let absent := finish true (samples[1]'(by decide))
    let invalid := finish true (samples[3]'(by decide))
    let valid := finish false (samples[8]'(by decide))
    zero.goal = absent.goal ∧ zero.estimated = false ∧ absent.estimated = true ∧
    zero.goal.status = .budgetLimited ∧ invalid.goal.status = .usageLimited ∧
    invalid.bill.cached = 80 ∧ invalid.goal.used = 27 ∧ valid.goal.status = .complete ∧
    valid.goal.used = 36 := by decide

@[coder_level 4] def row (graph : Bool) (r : Receipt) (i : Nat) : List Nat :=
  let s := finish graph r
  let b := s.bill
  let status := match s.goal.status with
    | .complete => 0 | .budgetLimited => 1 | .usageLimited => 2 | _ => 3
  [graph.toNat,i,b.calls,s.goal.used,s.estimated.toNat,status,b.input,b.cached,b.output,
    b.complete.toNat,r.cacheMeasured.toNat,r.call.counted.toNat,(r.sample.map (·.written)).getD 0]

end Coder.System.GoalMeter

open Coder.System.GoalMeter in
@[coder_level 4] def Coder.goalCacheEvidence := [false,true].flatMap fun graph =>
  samples.zipIdx.map fun (r,i) => row graph r i
