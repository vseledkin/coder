import Coder.System.GoalMeter

/-! A replacement starts a fresh goal counter, never a fresh spending ledger.
`retired` accounts for previous objectives; `ordinary` for calls outside a
pursued goal. Both are ghost partitions of the same session receipt sequence.
Integer arithmetic assumes no saturation. A missing amount is not a measured zero. -/
namespace Coder.System.Lifetime
open Session

@[coder_level 1] structure Meter where
  retired : Nat := 0
  ordinary : Nat := 0
  bill : Accounting.Ledger := {}

@[coder_level 1] inductive Change where
  | keep
  | retire
  | goal (r : Receipt)
  | other (r : Receipt)

@[coder_level 1] def observation : Change → Option Accounting.Call
  | .keep | .retire => none
  | .goal r | .other r => some r.call

@[coder_level 2] def step (m : Meter) (used : Nat) : Change → Meter
  | .keep => m
  | .retire => {m with retired := m.retired + used}
  | .goal r => {m with bill := Accounting.record m.bill r.call}
  | .other r => {m with ordinary := m.ordinary + r.amount.getD 0, bill := Accounting.record m.bill r.call}

@[coder_level 1] def current (used : Nat) : Change → Nat
  | .keep | .other _ => used
  | .retire => 0
  | .goal r => used + r.amount.getD 0

@[coder_invariant, coder_level 3] def Balanced (m : Meter) (used : Nat) : Prop :=
  m.bill.cached ≤ m.bill.input ∧
  (m.bill.complete = true →
   m.retired + m.ordinary + used + m.bill.cached = m.bill.input + m.bill.output)

@[coder_level 3] theorem initial : Balanced {} 0 := by simp [Balanced]

@[coder_level 3] theorem preserve (m : Meter) (n : Nat) (a : Change) (ok : Balanced m n) :
    Balanced (step m n a) (current n a) := by
  obtain ⟨bound,total⟩ := ok
  cases a with
  | keep => exact ⟨bound,total⟩
  | retire => exact ⟨bound,fun h => by have := total h; simp only [step,current]; omega⟩
  | goal r | other r =>
    obtain ⟨reads,amount⟩ := r.balance
    refine ⟨Nat.add_le_add bound reads,?_⟩
    simp only [step,current,Accounting.record,Bool.and_eq_true]
    rintro ⟨old,new⟩
    have := total old
    have := amount new
    omega

@[coder_level 2] theorem active (g : Goal.State) (r : Receipt) (live : g.status = .active) :
    (Goal.settle g r.amount r.update).used = current g.used (.goal r) := by
  simp [Goal.settle,live,current]

@[coder_level 3] theorem posted (c : Config) (s : Session.State) (r : Receipt)
    (ok : Session.Balanced s) (owed : s.pending = true) :
    let m : Meter := {bill := s.bill}
    let t := Session.posted c s r
    t.bill = (step m s.goal.used (.goal r)).bill ∧
    t.goal.used = current s.goal.used (.goal r) ∧ Balanced {bill := t.bill} t.goal.used := by
  have h := Session.balanced_post c s r ok owed
  exact ⟨rfl,active _ _ (ok.1 owed),h.2.1,fun k => by simpa using h.2.2.1 k⟩

@[coder_level 2] def advance (s : Meter × Nat) (a : Change) := (step s.1 s.2 a,current s.2 a)

@[coder_level 3] theorem history (s : Meter × Nat) (xs : List Change) (ok : Balanced s.1 s.2) :
    let t := xs.foldl advance s
    Balanced t.1 t.2 ∧ t.1.bill = (xs.filterMap observation).foldl Accounting.record s.1.bill ∧
    s.1.retired ≤ t.1.retired ∧ s.1.ordinary ≤ t.1.ordinary ∧
    s.1.bill.cost + s.1.bill.extra ≤ t.1.bill.cost + t.1.bill.extra := by
  induction xs generalizing s with
  | nil => exact ⟨ok,rfl,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons a xs ih =>
    let u := advance s a
    obtain ⟨bal,ledger,ret,other,floor⟩ := ih u (preserve _ _ _ ok)
    refine ⟨bal,?_,Nat.le_trans ?_ ret,Nat.le_trans ?_ other,Nat.le_trans ?_ floor⟩
    · exact ledger.trans (by cases a <;> rfl)
    · cases a <;> simp [u,advance,step]
    · cases a <;> simp [u,advance,step]
    · cases a with
      | keep | retire => exact Nat.le_refl _
      | goal r | other r => exact Nat.le_trans (Nat.le_add_right _ _) (Accounting.quote_floor _ r.call)

@[coder_level 3] theorem unknown (s : Meter × Nat) (xs : List Change) (ok : Balanced s.1 s.2)
    (lost : s.1.bill.priced = false) :
    let t := (xs.foldl advance s).1.bill
    Accounting.publish t.priced t.cost = none := by
  dsimp only
  rw [(history s xs ok).2.1]
  exact Accounting.unknown_persists _ _ lost

end Coder.System.Lifetime
