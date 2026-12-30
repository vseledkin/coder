import Coder.System.ViewSettlement
import Coder.System.SettlementChecks

/-! Capture the publication authority at the actual reservation. The
transport returns an ID, not a candidate grant or a replacement ticket.
This is the one-part automatic/overflow path, not manual compaction. -/
namespace Coder.System.ViewSettlement
open ViewPairs (Catalog render)
open SummaryIntent (Intent)
open Ownership (Grant authority)

@[coder_level 1] structure Pending where
  writer : Writer
  saved : Ticket

@[coder_level 3] def beginPart (c : Catalog) (s : Writer) (p : Intent)
    (why : SigilCompaction.Trigger) (n : Nat) : Option Pending := do
  let some grant := authority s.owner | none
  guard (why != .manual && SigilCompaction.eligible (ViewPairs.route c s.view n) why && Pairs.eligible c.cut)
  let .reserve _ := SummaryIntent.select s.book (.submit p) | none
  return ⟨{s with book := SummaryIntent.step s.book (.submit p)},
    ⟨p,grant,Lifecycle.key s.book.joint.localState,s.owner.checkpoint,s.view.full,render c s.view,why⟩⟩

variable {c : Catalog} {s : Writer} {p : Intent} {initial : List Nat} {why : SigilCompaction.Trigger}
  {n : Nat} {w : Pending}

@[coder_level 3] theorem reserved (ok : Valid c initial s) (hit : beginPart c s p why n = some w) :
    Valid c initial w.writer ∧ w.writer.book.pending = some w.saved.intent ∧
    w.writer.book.joint = s.book.joint ∧ w.writer.owner = s.owner ∧ w.writer.view = s.view ∧
    w.saved.intent = p ∧ authority s.owner = some w.saved.grant ∧
    w.saved.turn = Lifecycle.key s.book.joint.localState ∧ w.saved.checkpoint = s.owner.checkpoint ∧
    w.saved.original = s.view.full ∧
    w.saved.image = render c s.view ∧ w.saved.trigger = why ∧ why ≠ .manual ∧
    SigilCompaction.eligible (ViewPairs.route c s.view n) why ∧ Pairs.eligible c.cut ∧
    SummaryIntent.select s.book (.submit p) = .reserve p := by
  cases grant : authority s.owner with
  | none => simp [beginPart,grant] at hit
  | some g =>
    cases choose : SummaryIntent.select s.book (.submit p) <;>
      simp [beginPart,grant,choose,guard] at hit
    rename_i q
    have eq : q = p := by
      simp only [SummaryIntent.select] at choose
      split at choose <;> try contradiction
      split at choose <;> try contradiction
      split at choose <;> first | contradiction | exact (SummaryIntent.Decision.reserve.inj choose).symm
    subst q
    split at hit
    · rename_i checks
      cases hit
      have good := (SummaryIntent.one ok.1 (.submit p) trivial).2.1
      change SummaryIntent.Valid _ (SummaryIntent.step s.book (.submit p)) at good
      refine ⟨⟨good,ok.2⟩,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,checks.1.1,checks.1.2,checks.2,rfl⟩
      all_goals simp only [SummaryIntent.step,choose]; rfl
    · contradiction

-- A later edit and a grant rotation are independent actions on the same
-- pending callback. The latter can never refresh its publication grant.
@[coder_level 2] def revoke (w : Pending) (policy : Option (Nat × Bool)) : Pending :=
  {w with writer := {w.writer with owner := Ownership.rotate w.writer.owner policy}}

@[coder_level 3] theorem revoked (ok : Valid c initial s) (hit : beginPart c s p why n = some w)
    (policy : Option (Nat × Bool)) (r : Session.Receipt) (rows : List Nat) (m : Nat) :
    let u := revoke w policy
    let t := finish c u.writer u.saved (.response r true) rows m
    t.2 = none ∧ t.1.view = s.view ∧ t.1.book.joint = SummaryCut.post s.book.joint r ∧
    authority t.1.owner ≠ some w.saved.grant := by
  intro u t
  obtain ⟨valid,held,same,owner,view,_,grant,_⟩ := reserved ok hit
  have dead : authority u.writer.owner ≠ some w.saved.grant := by
    intro eq
    have old : s.owner.epoch = w.saved.grant.epoch := by
      unfold authority at grant; cases h : s.owner.policy <;> simp [h] at grant
      rw [← grant]
    have now : w.writer.owner.epoch + 1 = w.saved.grant.epoch := by
      unfold u revoke authority Ownership.rotate at eq; cases policy <;> simp at eq
      rw [← eq]
    rw [owner,old] at now; omega
  have h : u.writer.book.pending = some u.saved.intent := held
  have good : Valid c initial u.writer := valid
  obtain ⟨no,keep,_,paid,_⟩ := retained good h r true rows m (.inl dead)
  exact ⟨no,keep.trans view,paid.trans (congrArg (fun j => SummaryCut.post j r) same),
    by unfold t; rw [(joined h c _ _ _).2.1]; exact dead⟩

namespace Demo
@[coder_level 0] def catalog : Catalog :=
  ⟨(fun | 2 => .call 7 | 3 => .result 7 | 4 => .call 8 | k => .answer k),
    (fun k => if k == 0 then 10 else 1),fun _ => none,
    (fun k => if k == 3 then [84] else []),[2,3,4],fun f => match f with | .assistant => true | _ => false⟩

@[coder_level 2] def before : Writer :=
  ⟨{joint := SummaryCut.Demo.live},SettlementChecks.selection,{full := [0]}⟩

@[coder_level 1] def part := SummaryIntent.Demo.first
@[coder_level 2] def purchased : Pending :=
  ⟨{before with book := {before.book with pending := some part}},
    ⟨part,SettlementChecks.question.grant,Lifecycle.key before.book.joint.localState,before.owner.checkpoint,[0],
      render catalog before.view,.overflow⟩⟩

@[coder_level 3] theorem start : Valid catalog [0] before ∧ beginPart catalog before part .overflow 4 = some purchased :=
  ⟨⟨SummaryIntent.initial (SummaryCut.Demo.valid _) rfl rfl,rfl,rfl⟩,rfl⟩

@[coder_level 4] theorem accepted :
    let r := SummaryCut.Demo.sample (some 2) (some 5)
    let w := purchased
    let t := finish catalog w.writer w.saved (.response r true) [1] 4
    t.1.view.full = [1] ∧ t.1.view.forced ∧
    t.2 = some ([1,2,3,4].map (ViewPairs.load catalog)) ∧
    t.1.book.joint.localState.goal = some ⟨9,.active,some 10,9,1⟩ ∧
    t.1.book.joint.meter.bill.calls = 1 ∧
    (ViewPairs.attempt catalog t.1.view 4 (.recall true)).2 = t.2 ∧
    (finish catalog w.writer w.saved (.response r true) [1] 3).2 = none ∧
    (finish catalog w.writer w.saved (.response r true) [1] 3).1.book.joint = t.1.book.joint := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Demo
end Coder.System.ViewSettlement
