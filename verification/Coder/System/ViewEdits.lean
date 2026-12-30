import Coder.System.ViewReserve

/-! The checkpoint here is a logical, non-wrapping source revision, not
an assumption about OS notifications or equality of bytes. Admitted edits
advance it even when a later edit restores the old bytes. Rejected proposals
leave it untouched. No editor supplies a new ticket or settles the debt. -/
namespace Coder.System.ViewSettlement
open ViewPairs (Catalog)
open SummaryIntent (charges)

@[coder_level 1] structure Edit where
  expected : List Nat
  proposed : List Nat
  limit : Nat

@[coder_level 3] def revise (c : Catalog) (s : Writer) (e : Edit) : Writer :=
  let (v,image) := ViewPairs.attempt c s.view e.limit (.edit e.expected e.proposed)
  if image.isSome then
    {s with view := v, owner := {s.owner with checkpoint := s.owner.checkpoint + 1}}
  else s

variable {c : Catalog} {s : Writer} {initial : List Nat}

@[coder_level 3] theorem progress (ok : Valid c initial s) (e : Edit) :
    let t := revise c s e
    Valid c initial t ∧ t.book = s.book ∧ Ownership.authority t.owner = Ownership.authority s.owner ∧
    (t = s ∨ s.owner.checkpoint < t.owner.checkpoint) := by
  intro t
  have good := ViewPairs.one c ok.2 e.limit (.edit e.expected e.proposed)
  unfold t revise
  unfold ViewPairs.Safe at good
  cases h : ViewPairs.attempt c s.view e.limit (.edit e.expected e.proposed) with
  | mk u out =>
    rw [h] at good
    cases out with
    | none => exact ⟨ok,rfl,rfl,.inl rfl⟩
    | some image => exact ⟨⟨ok.1,good.1⟩,rfl,rfl,.inr (Nat.lt_succ_self _)⟩

@[coder_level 3] theorem history (ok : Valid c initial s) (es : List Edit) :
    let t := es.foldl (revise c) s
    Valid c initial t ∧ t.book = s.book ∧ Ownership.authority t.owner = Ownership.authority s.owner ∧
    (t = s ∨ s.owner.checkpoint < t.owner.checkpoint) := by
  induction es generalizing s with
  | nil => exact ⟨ok,rfl,rfl,.inl rfl⟩
  | cons e es ih =>
    obtain ⟨valid,same,grant,first⟩ := progress ok e
    obtain ⟨last,book,auth,rest⟩ := ih valid
    refine ⟨last,book.trans same,auth.trans grant,?_⟩
    rw [List.foldl_cons]
    rcases rest with eq|lt
    · rw [eq]; exact first
    · right; rcases first with eq|h
      · rw [eq] at lt ⊢ <;> assumption
      · exact Nat.lt_trans h lt

-- If installation succeeded then *every* intermediate state was the
-- reserved state, not merely one with the same rendered prompt.
@[coder_level 3] theorem stable (ok : Valid c initial s) {es : List Edit}
    (eq : (es.foldl (revise c) s).owner.checkpoint = s.owner.checkpoint)
    (front rest : List Edit) (prefixEq : es = front ++ rest) :
    front.foldl (revise c) s = s := by
  rw [prefixEq,List.foldl_append] at eq
  obtain ⟨valid,_,_,h⟩ := history ok front
  rcases h with hit|h
  · exact hit
  · rcases (history valid rest).2.2.2 with h'|h'
    · rw [h'] at eq; exact (Nat.ne_of_lt h eq.symm).elim
    · exact (Nat.ne_of_lt (Nat.lt_trans h h') eq.symm).elim

@[coder_level 3] theorem edited (ok : Valid c initial s) {p : SummaryIntent.Intent}
    {why : SigilCompaction.Trigger} {n : Nat} {w : Pending} (hit : beginPart c s p why n = some w)
    (front rest : List Edit) (changed : front.foldl (revise c) w.writer ≠ w.writer)
    (r : Session.Receipt) (rows : List Nat) (m : Nat) :
    let u := (front ++ rest).foldl (revise c) w.writer
    let t := finish c u w.saved (.response r true) rows m
    t.2 = none ∧ t.1.view = u.view ∧ Valid c initial t.1 ∧
    t.1.book.joint = SummaryCut.post s.book.joint r ∧
    charges t.1.book.closed = charges w.writer.book.closed ++ [(p.stamp.id,r)] ∧
    ∀ a ys limit, finish c t.1 w.saved a ys limit = (t.1,none) := by
  intro u t
  obtain ⟨good,held,same,owner,_,intent,_,_,ck,_⟩ := reserved ok hit
  obtain ⟨valid,book,_,_⟩ := history good (front ++ rest)
  have neq : u.owner.checkpoint ≠ w.saved.checkpoint := by
    intro equal
    rw [ck,← owner] at equal
    exact changed (stable good equal front rest rfl)
  have slot : u.book.pending = some w.saved.intent := by rw [show u.book = _ from book,held]
  obtain ⟨no,keep,next,paid,log⟩ := retained valid slot r true rows m (.inr (.inr (.inr (.inr (.inr neq)))))
  refine ⟨no,keep,next,paid.trans ?_,log.trans ?_,fun a ys limit => duplicate slot c _ a rows ys m limit⟩
  · change SummaryCut.post u.book.joint r = _; rw [show u.book = _ from book,same]
  · rw [intent,show u.book = _ from book]

namespace Demo
-- Both edits fit. Full, active projection and authority all agree again.
@[coder_level 4] theorem undo :
    let es : List Edit := [⟨[0],[1],4⟩,⟨[1],[0],13⟩]
    let t := es.foldl (revise catalog) purchased.writer
    let r := SummaryCut.Demo.sample (some 2) (some 5)
    let after := finish catalog t purchased.saved (.response r true) [1] 4
    t.view = purchased.writer.view ∧ t.owner.checkpoint = purchased.writer.owner.checkpoint + 2 ∧
    Ownership.authority t.owner = some purchased.saved.grant ∧
    after.2 = none ∧ after.1.view.full = [0] ∧ after.1.book.joint.meter.bill.calls = 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end Demo
end Coder.System.ViewSettlement
