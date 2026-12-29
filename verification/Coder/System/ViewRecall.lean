import Coder.System.ViewEdits

/-! A marker belongs to a particular source. A successful recall is a
bounded local image, not permission to send past a cancellation or an
unpaid reservation. Strict shrinkage rules out disguising a subsequent
replacement as the source that was requested, even at equal checkpoint. -/
namespace Coder.System.ViewRecall
open ViewSettlement (Writer Ticket Valid finish)
open ViewPairs (Catalog load attempt render size)
open Ownership (Grant authority)

@[coder_level 1] structure Marker where
  source : List Nat
  checkpoint : Nat
  turn : Lifecycle.Key
  grant : Grant

@[coder_level 3] def ask (s : Writer) (marker : Bool) : Option Marker := do
  let some g := authority s.owner | none
  let .projected := s.view.view | none
  guard (SigilProjection.mayRecall s.view.recalled marker)
  return ⟨s.view.full,s.owner.checkpoint,Lifecycle.key s.book.joint.localState,g⟩

@[coder_level 3] def supply (c : Catalog) (s : Writer) (k : Marker) (limit : Nat) (cap : Option Nat) :=
  if s.view.full == k.source && s.owner.checkpoint == k.checkpoint &&
      Lifecycle.key s.book.joint.localState == k.turn && authority s.owner == some k.grant &&
      s.book.pending.isNone && AccountedGoal.allowed s.book.joint.meter cap then
    let (v,image) := attempt c s.view limit (.recall true)
    ({s with view := v},image)
  else (s,none)

variable {c : Catalog} {s : Writer} {k : Marker} {initial : List Nat} {n : Nat} {cap : Option Nat}

@[coder_level 3] theorem captured {flag : Bool} (hit : ask s flag = some k) :
    s.view.view = .projected ∧ flag ∧ s.view.recalled = false ∧ s.view.full = k.source ∧
    s.owner.checkpoint = k.checkpoint ∧ Lifecycle.key s.book.joint.localState = k.turn ∧
    authority s.owner = some k.grant := by
  cases g : authority s.owner <;> cases mode : s.view.view <;>
    simp [ask,g,mode,guard,SigilProjection.mayRecall] at hit
  split at hit
  · rename_i h; cases hit; exact ⟨rfl,h.1,h.2,rfl,rfl,rfl,rfl⟩
  · contradiction

@[coder_level 3] theorem delivered (ok : Valid c initial s) {out : List CoreContext.Item}
    (hit : (supply c s k n cap).2 = some out) :
    let t := (supply c s k n cap).1
    Valid c initial t ∧ t.book = s.book ∧ t.owner = s.owner ∧ t.view.recalled ∧
    out = (k.source ++ c.tail).map (load c) ∧ ViewPairs.Preserved c initial out ∧ size out ≤ n ∧
    s.owner.checkpoint = k.checkpoint ∧ Lifecycle.key s.book.joint.localState = k.turn ∧
    authority s.owner = some k.grant ∧ s.book.pending = none ∧ AccountedGoal.allowed s.book.joint.meter cap ∧
    ∀ xs limit marker, (attempt c (ViewPairs.run c t.view xs) limit (.recall marker)).2 = none := by
  unfold supply at hit ⊢
  split at hit
  · rename_i checks
    rw [ite_eq_left checks]
    simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at checks
    obtain ⟨⟨⟨⟨⟨source,ck⟩,turn⟩,grant⟩,idle⟩,pay⟩ := checks
    change (attempt c s.view n (.recall true)).2 = some out at hit
    obtain ⟨plan,image,fit⟩ := ViewPairs.issued c hit
    have valid := (ViewPairs.planned c ok.2 plan).1
    obtain ⟨_,_,used,word,_⟩ := ViewPairs.recalled c ok.2 hit [] 0 true
    rw [source] at word
    exact ⟨⟨ok.1,valid⟩,rfl,rfl,used,word,by rw [image]; exact ViewPairs.preserved c valid,
      fit,ck,turn,grant,idle,pay,fun xs limit marker => congrArg Prod.snd
        (ViewPairs.recalled c ok.2 hit xs limit marker).2.2.2.2⟩
  · contradiction

-- Strict compaction of the projection is also strict relative to Full.
-- The controller can refuse a stale marker even if no separate host
-- checkpoint is advanced at the abstract publication boundary.
@[coder_level 3] theorem superseded (ok : Valid c initial s) {ticket : Ticket}
    (held : s.book.pending = some ticket.intent) (asked : ask s true = some k)
    {a : SummaryCut.Result} {rows : List Nat} {image : List CoreContext.Item}
    (hit : (finish c s ticket a rows n).2 = some image) (later : Nat) (budget : Option Nat) :
    let t := (finish c s ticket a rows n).1
    t.view.full ≠ k.source ∧ supply c t k later budget = (t,none) := by
  intro t
  obtain ⟨mode,_,_,src,_⟩ := captured asked
  obtain ⟨_,_,_,_,_,snap,_,_,full,shown,_,_,_,lt⟩ := ViewSettlement.installed ok held hit
  have le : size (render c s.view) ≤ size (render c {full := s.view.full}) := by
    simp only [render,ViewPairs.front,mode]
    exact (ViewPairs.projection c s.view.full).1
  have diff : t.view.full ≠ k.source := by
    intro eq
    have same : render c t.view = render c {full := s.view.full} := by
      change t.view.view = .full at full
      simp [render,ViewPairs.front,ViewPairs.selected,full,eq,src]
    change image = render c t.view at shown
    rw [shown,same,snap] at lt
    exact Nat.not_le_of_lt lt le
  exact ⟨diff,by simp [supply,diff]⟩

-- A single reachable source witnesses the fit boundary and a competing
-- overflow replacement. Only the original source may satisfy this marker.
open ViewSettlement.Demo in
@[coder_level 4] theorem conflict :
    let u := {before with view := {before.view with view := .projected}}
    let mark : Marker := ⟨[0],u.owner.checkpoint,Lifecycle.key u.book.joint.localState,
      SettlementChecks.question.grant⟩
    let w := {purchased with writer := {purchased.writer with view := u.view}}
    let t := finish catalog w.writer w.saved (.response (SummaryCut.Demo.sample (some 2) (some 5)) true) [1] 4
    Valid catalog [0] u ∧ ask u true = some mark ∧
    (supply catalog u mark 13 none).2 = some ([0,2,3,4].map (load catalog)) ∧
    supply catalog u mark 12 none = (u,none) ∧
    ViewSettlement.beginPart catalog u part .overflow 4 = some w ∧
    ask w.writer true = some mark ∧ t.2 = some ([1,2,3,4].map (load catalog)) ∧
    t.1.book.joint.meter.bill.calls = 1 ∧ supply catalog t.1 mark 13 none = (t.1,none) :=
  ⟨⟨start.1.1,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Coder.System.ViewRecall
