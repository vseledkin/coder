import Coder.System.SummaryCut
import Coder.System.SettledTurns

/-! Automatic summary parts during pursuit, at quiescent owner boundaries.
Each result is the one terminal outcome of a fresh intent, never permission
for a retry. `checks` abstracts the control, planning and space checks. The
inactive manual-compaction path is intentionally not a pursuit part. -/
namespace Coder.System.SummarySequence
open MultiWindow
open AccountedGoal (Joint)
open SummaryCut (Result settle debit)
open SettledTurns (Cut Schedule)

@[coder_level 1] structure Request where
  cap : Option Nat
  checks : Bool

@[coder_level 3] def accepts (s : Joint) (q : Request) : Bool :=
  q.checks && Lifecycle.active s.localState && AccountedGoal.allowed s.meter q.cap

@[coder_level 1] inductive Block where
  | span (xs : List Cut)
  | part (q : Request) (answer : Result)
  | refused (q : Request)

-- Distinct constructors for a refusal before reservation and a terminal
-- .unsent or .rejected outcome after admission. All remain in the trace.
@[coder_level 3] def Block.allowed (s : Joint) : Block → Prop
  | .span xs => Schedule s xs
  | .part q _ => accepts s q = true
  | .refused q => accepts s q = false

@[coder_level 3] def next (s : Joint) : Block → Joint
  | .span xs => execute s (xs.flatMap Cut.actions)
  | .part _ a => settle s a
  | .refused _ => s

@[coder_level 1] def Block.billed : Block → List Session.Receipt
  | .span xs => xs.flatMap Cut.billed
  | .part _ a => (debit a).toList
  | .refused _ => []

@[coder_level 0] def Block.turns : Block → List Lifecycle.Key
  | .span xs => xs.flatMap Cut.turns
  | _ => []

@[coder_level 3] def outsideUnits (s : Joint) : List Block → Nat
  | [] => 0
  | .span xs :: bs => ordinary s (xs.flatMap Cut.actions) +
      outsideUnits (next s (.span xs)) bs
  | b :: bs => outsideUnits (next s b) bs

@[coder_invariant, coder_level 3] def Run (s : Joint) : List Block → Prop
  | [] => True
  | b :: bs => b.allowed s ∧ Run (next s b) bs

variable {s : Joint} {i : Nat} {xs ys : List Block} {q : Request} {a : Result}

@[coder_level 3] theorem authorized (h : Block.allowed s (.part q a)) :
    q.checks ∧ Lifecycle.active s.localState ∧ AccountedGoal.allowed s.meter q.cap := by
  simpa [Block.allowed,accepts,and_assoc] using h

@[coder_level 3] theorem posted (ok : Ready i s) (h : Block.allowed s (.part q a)) :
    Effect i s (settle s a) (debit a).toList [] 0 := by
  have live := (authorized h).2.1
  have e := (SummaryCut.bridge ok a).1
  cases eq : debit a <;> simp [eq,SummaryCut.other,live] at e ⊢ <;> exact e

@[coder_level 3] theorem history (ok : Ready i s) (run : Run s xs) :
    Effect i s (xs.foldl next s) (xs.flatMap Block.billed) (xs.flatMap Block.turns)
      (outsideUnits s xs) := by
  induction xs generalizing s with
  | nil => exact idle_effect ok
  | cons b bs ih =>
    obtain ⟨here,later⟩ := run
    cases b with
    | span as =>
      have e := MultiWindow.history ok (as.flatMap Cut.actions)
      obtain ⟨paid,tags⟩ := SettledTurns.project_all ok (xs := as) here
      rw [paid,tags] at e
      exact join e (ih e.1 later)
    | part q a =>
      have e := posted ok here
      simpa only [List.foldl_cons,List.flatMap_cons,Block.billed,Block.turns,next,outsideUnits,
        Nat.zero_add] using join e (ih e.1 later)
    | refused q => exact ih ok later

@[coder_level 3] theorem ledger (ok : Ready i s) (run : Run s xs) :
    let t := xs.foldl next s
    let rs := xs.flatMap Block.billed
    Ready i t ∧ (xs.flatMap Block.turns).Nodup ∧
    t.meter.bill.calls = s.meter.bill.calls + rs.length ∧
    (t.meter.bill.complete = true ↔ s.meter.bill.complete = true ∧
      ∀ r ∈ rs, r.amount.isSome = true) ∧
    (t.meter.bill.priced = true ↔ s.meter.bill.priced = true ∧
      ∀ r ∈ rs, r.charge.isSome = true) := by
  intro t rs
  obtain ⟨ready,_,book,_,_,nd,_⟩ := history ok run
  have eq : t.meter.bill = (rs.map Session.Receipt.call).foldl Accounting.record s.meter.bill := book
  rw [eq,count_calls,Accounting.complete_iff,Accounting.priced_iff]
  refine ⟨ready,nd,rfl,?_,?_⟩
  · refine and_congr_right fun _ => ⟨fun h r mem => h r.call (List.mem_map_of_mem mem),?_⟩
    intro h c mem; obtain ⟨r,member,rfl⟩ := List.mem_map.mp mem; exact h r member
  · refine and_congr_right fun _ => ⟨fun h r mem => h r.call (List.mem_map_of_mem mem),?_⟩
    intro h c mem; obtain ⟨r,member,rfl⟩ := List.mem_map.mp mem; exact h r member

@[coder_level 2] theorem split (s : Joint) (xs ys : List Block) :
    Run s (xs ++ ys) ↔ Run s xs ∧ Run (xs.foldl next s) ys := by
  induction xs generalizing s with
  | nil => simp [Run]
  | cons b bs ih => simp only [List.cons_append,Run,List.foldl_cons,ih,and_assoc]

@[coder_level 3] theorem replay (ok : Ready i s) (run : Run s (xs ++ ys))
    (j : Job) (old : j.token ∈ xs.flatMap Block.turns) :
    let t := (xs ++ ys).foldl next s
    admit t j = none ∧ step t (.turn j) = t ∧ receipts t (.turn j) = [] ∧ keys t (.turn j) = [] := by
  intro t
  have mem : j.token ∈ (xs ++ ys).flatMap Block.turns := by
    rw [List.flatMap_append]; exact List.mem_append_left _ old
  have deny := stale (j := j) (((history ok run).2.2.2.2.2.2 j.token mem).2.2)
  exact ⟨deny,ignored deny⟩

@[coder_level 3] theorem unknown (ok : Ready i s) (run : Run s xs)
    (mem : Block.part q .uncertain ∈ xs) :
    let t := xs.foldl next s
    t.meter.bill.complete = false ∧ t.meter.bill.priced = false ∧
    ∀ cap checks, accepts t ⟨some cap,checks⟩ = false ∧
      AccountedGoal.allowed t.meter (some cap) = false := by
  intro t
  obtain ⟨_,_,_,units,cost⟩ := ledger ok run
  have gap : SummaryCut.absent ∈ xs.flatMap Block.billed :=
    List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton_self _⟩
  have missing : t.meter.bill.complete = false := Bool.eq_false_iff.mpr fun yes =>
    Bool.false_ne_true ((units.mp yes).2 _ gap)
  have unpriced : t.meter.bill.priced = false := Bool.eq_false_iff.mpr fun yes =>
    Bool.false_ne_true ((cost.mp yes).2 _ gap)
  refine ⟨missing,unpriced,?_⟩
  simp [accepts,AccountedGoal.allowed,Accounting.publish,unpriced,Spending.policy,
    Spending.rules,Spending.Pattern.test]

end Coder.System.SummarySequence
