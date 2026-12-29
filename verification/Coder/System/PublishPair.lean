import Coder.System.SecondWriter
import Coder.System.WriterStop

/-! Publish the result of one two-reply segment. The event represents a
confirmed logical save under exclusive custody, not an atomic filesystem
operation. A refusal is distinct from an uncertain persistence outcome. -/
namespace Coder.System.PublishPair
open SecondWriter
variable (p : Bridge.Profile) (q : Plan)

@[coder_level 1] structure Image where
  saved : GoalResume.Saved
  journal : Lineage.Book

@[coder_level 1] def image (l : Sigil.Ledger) : Image :=
  ⟨snapshot p q l,(front p q (.done l)).2⟩

@[coder_level 1] def close (d : Refresh.State) (k : Lease.Key) (i : Image) :=
  (Refresh.close d i.saved).put k ⟨i.saved,false⟩ .free

@[coder_level 3] def Allowed (s : Node) (k : Lease.Key) (i : Image) : Prop :=
  k = q.key ∧ Bridge.Owns p s.1 k ∧ ∃ l, s.2 = .done l ∧ i = image p q l

@[coder_level 3] inductive Submit (s : Node) (k : Lease.Key) (i : Image) : Bool → Refresh.State → Prop where
  | reject : ¬Allowed p q s k i → Submit s k i false s.1
  | saved : Allowed p q s k i → Submit s k i true (close s.1 k i)

@[coder_level 3] theorem decide_save {s : Node} (reach : Reachable (system p q) s)
    (k : Lease.Key) (i : Image) :
    (∃ b u, Submit p q s k i b u) ∧
    (Submit p q s k i true (close s.1 k i) ↔
      k = q.key ∧ ∃ l, s.2 = .done l ∧ i = image p q l) ∧
    (∀ b u, Submit p q s k i b u → b = false → u = s.1) := by
  have own := (enter p q ((safe p q).reachable reach).1).2.2.1
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · by_cases ok : Allowed p q s k i
    · exact ⟨_,_,.saved ok⟩
    · exact ⟨_,_,.reject ok⟩
  · intro h; cases h with | saved ok => exact ⟨ok.1,ok.2.2⟩
  · rintro ⟨rfl,stage⟩; exact .saved ⟨rfl,own,stage⟩
  · intro b u hit no; cases hit <;> simp_all

@[coder_level 3] theorem published {s : Node} (reach : Reachable (system p q) s)
    {k i t} (hit : Submit p q s k i true t) :
    Refresh.Valid p.fd p.cfg t ∧ WriterStop.Retired p t k ∧
    t.lock.core.disk = i.saved ∧ t.localView k.process = ⟨i.saved,false⟩ ∧
    (∀ j, j ≠ k.process → t.localView j = s.1.localView j) ∧
    Lineage.Linked p.origin i.journal i.saved.state ∧ (i.journal.map Lineage.Entry.stamp).Nodup ∧
    i.saved.state.bill = Accounting.record (Accounting.record {} q.text.call) q.turn.receipt.call ∧
    i.saved.state.goal.used = q.text.amount.getD 0 + q.turn.receipt.amount.getD 0 ∧
    i.saved.state.goal.status ≠ .active := by
  obtain ⟨d,point⟩ := s
  cases hit with
  | saved ok =>
    obtain ⟨rfl,owns,l,eq,rfl⟩ := ok
    change point = .done l at eq
    subst point
    have done := posted_once p q reach
    have line := (Lineage.safe p.cfg p.origin).reachable ((safe p q).reachable reach).2.1
    let t := close d q.key (image p q l)
    have valid : Refresh.Valid p.fd p.cfg t := by
      refine ⟨⟨⟨done.consistent,?_⟩,rfl⟩,rfl,?_⟩
      · intro w held; cases held
      · intro k ready; cases ready
    have past : q.key.epoch ≤ t.lock.core.epoch := Nat.le_of_eq owns.2.2.2.1
    refine ⟨valid,⟨rfl,rfl,Lease.no_late p.cfg valid.1.1 rfl q.key past⟩,rfl,?_,?_,
      line.2,done.stamps,done.bill,done.units,done.stopped⟩
    · simp [close,Refresh.State.put]
    · intro j ne; simp [close,Refresh.State.put,Refresh.close,ne]

-- Later admissions must start from the published two-call snapshot, not
-- from the pre-dispatch cache. The old writer cannot be reused.
@[coder_level 3] theorem suffix {s : Node} (reach : Reachable (system p q) s)
    {k i t} (hit : Submit p q s k i true t) (xs : List Lease.Action) :
    let u := xs.foldl (Lease.next p.cfg) t.lock.core
    Lease.Valid p.cfg u ∧ i.saved.models <+: u.disk.models ∧
    i.saved.state.goal.used ≤ u.disk.state.goal.used ∧
    i.saved.state.bill.cost + i.saved.state.bill.extra ≤ u.disk.state.bill.cost + u.disk.state.bill.extra ∧
    (∀ e, Lease.apply p.cfg u (.commit k e) = (.stale,u)) := by
  intro u
  obtain ⟨valid,retired,disk,_⟩ := published p q reach hit
  obtain ⟨serial,_,later⟩ := Lease.serial p.cfg valid.1.1 xs
  obtain ⟨_,models,units,price⟩ := GoalResume.history p.cfg t.lock.core.disk
    (Lease.commits p.cfg t.lock.core xs) valid.1.1.1
  rw [← serial,disk] at models units price
  exact ⟨later,models,units,price,retired.2.2 xs⟩

@[coder_level 3] theorem refused {d l} {k : Lease.Key} {i : Image}
    (bad : k ≠ q.key ∨ i.journal ≠ (image p q l).journal) :
    Submit p q (d,.done l) k i false d ∧ ∀ u, ¬Submit p q (d,.done l) k i true u := by
  have deny : ¬ Allowed p q (d,.done l) k i := by
    rintro ⟨rfl,_,j,h,rfl⟩
    change Point.done l = Point.done j at h
    cases h; exact bad.elim (· rfl) (· rfl)
  refine ⟨.reject deny,?_⟩
  intro u h; cases h with | saved ok => exact deny ok

@[coder_level 4] theorem witness (graph : Bool) :
    let a := Example.profile graph
    let plan := Example.plan
    let l : Sigil.Ledger := ⟨1,[Mixed.second,Mixed.first]⟩
    let i := image a plan l
    ∃ d t, Reachable (system a plan) (d,.done l) ∧
      Submit a plan (d,.done l) plan.key i true t ∧ t.lock.core.disk.state.goal.used = 55 ∧
      t.lock.core.disk.state.bill.calls = 2 ∧ WriterStop.Retired a t plan.key ∧
      Submit a plan (d,.done l) plan.key {i with journal := []} false d ∧
      Submit a plan (d,.done l) ⟨plan.key.process,0⟩ i false d := by
  intro a plan l i
  obtain ⟨d,_,_,held,_⟩ := Example.witness graph
  have done := Reachable.next held (finish a plan held).1
  have hit := (decide_save a plan done plan.key i).2.1.mpr ⟨rfl,l,rfl,rfl⟩
  refine ⟨d,_,done,hit,rfl,rfl,(published a plan done hit).2.1,?_,?_⟩
  · exact (refused a plan (l := l) (i := {i with journal := []}) (.inr (by intro h; cases h))).1
  · exact (refused a plan (l := l) (k := ⟨plan.key.process,0⟩) (.inl (by intro h; cases h))).1

end Coder.System.PublishPair
