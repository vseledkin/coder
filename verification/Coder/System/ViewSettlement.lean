import Coder.System.ViewPairs
import Coder.System.SummaryIntent
import Coder.System.Owners

/-! One paid pursuit part at a serialized writer boundary. Context installation
is separate from settling the reserved ID and from authorizing a later call.
On commit the *new* prefix is the source of Full, even after recall. The
catalog includes host-normalized candidates, not parsed summary claims. -/
namespace Coder.System.ViewSettlement
open ViewPairs (Catalog render selected pins)
open SummaryIntent (Intent charges)
open Ownership (Selection Grant authority)
open SummaryCut (Result)

@[coder_level 1] structure Ticket where
  intent : Intent
  grant : Grant
  turn : Lifecycle.Key
  checkpoint : Nat
  original : List Nat
  image : List CoreContext.Item
  trigger : SigilCompaction.Trigger

@[coder_level 1] structure Writer where
  book : SummaryIntent.State
  owner : Selection
  view : ViewPairs.State

@[coder_invariant, coder_level 3] def Valid (c : Catalog) (initial : List Nat) (s : Writer) :=
  SummaryIntent.Valid s.owner.binding.root.record s.book ∧ ViewPairs.Valid c initial s.view

-- The answer contains neither a batch usability certificate nor a new
-- authority. Recompute the economics from this writer and terminal result.
@[coder_level 2] def meter (s : Writer) : Compaction.Meter :=
  let b := s.book.joint.meter.bill
  ⟨b.calls,s.book.joint.localState.issued,none,b.cost,b.priced⟩

@[coder_level 3] def offer (s : Writer) (k : Ticket) (a : Result) (rows : List Nat) : ViewPairs.Offer :=
  ⟨k.trigger,Compaction.step k.intent.request.cap {meter := meter s} (SummaryCut.part a),k.image,rows⟩

@[coder_level 2] def current (s : Writer) (k : Ticket) :=
  authority s.owner == some k.grant && Lifecycle.key s.book.joint.localState == k.turn &&
    (s.view.full == k.original && s.owner.checkpoint == k.checkpoint)

-- Rebase only a replacement that passed the complete fit and pin check.
-- Do not reset either one-shot latch by installing a new Full source.
@[coder_level 2] def rebase (v : ViewPairs.State) :=
  {v with full := selected v,view := ViewPairs.View.full}

@[coder_level 3] def publish (c : Catalog) (s : Writer) (k : Ticket) (a : Result)
    (rows : List Nat) (limit : Nat) : ViewPairs.State × Option (List CoreContext.Item) :=
  if current s k then
    let (t,out) := ViewPairs.attempt c s.view limit (.compact (offer s k a rows))
    if out.isSome then (rebase t,out) else (s.view,none)
  else (s.view,none)

-- Only the owner of the matching live slot can publish. A late duplicate
-- must not install new text even if it would be structurally acceptable.
@[coder_level 3] def finish (c : Catalog) (s : Writer) (k : Ticket) (a : Result)
    (rows : List Nat) (limit : Nat) : Writer × Option (List CoreContext.Item) :=
  let id := k.intent.stamp.id
  match SummaryIntent.select s.book (.callback id a) with
  | .finish _ false =>
    let (v,out) := publish c s k a rows limit
    (⟨SummaryIntent.step s.book (.callback id a),s.owner,v⟩,out)
  | _ => (s,none)

variable {c : Catalog} {s : Writer} {k : Ticket} {initial : List Nat}

@[coder_level 3] theorem joined (held : s.book.pending = some k.intent)
    (c : Catalog) (a : Result) (rows : List Nat) (n : Nat) :
    let t := finish c s k a rows n
    t.1.book = ⟨SummaryCut.settle s.book.joint a,s.book.closed ++ [⟨k.intent,a⟩],none⟩ ∧
    t.1.owner = s.owner ∧ (t.1.view,t.2) = publish c s k a rows n := by
  have chosen : SummaryIntent.select s.book (.callback k.intent.stamp.id a) =
      .finish ⟨k.intent,a⟩ false := by simp [SummaryIntent.select,held]
  simp only [finish,chosen,SummaryIntent.matched held a]
  exact ⟨trivial,trivial,trivial⟩

@[coder_level 3] theorem payment (ok : Valid c initial s) (held : s.book.pending = some k.intent)
    (a : Result) (rows : List Nat) (n : Nat) :
    let t := (finish c s k a rows n).1
    let b := (offer s k a rows).batch
    SummaryIntent.Valid s.owner.binding.root.record t.book ∧
    authority t.owner = authority s.owner ∧ Lifecycle.key t.book.joint.localState = Lifecycle.key s.book.joint.localState ∧
    charges t.book.closed = charges s.book.closed ++ (SummaryCut.debit a).toList.map (k.intent.stamp.id,·) ∧
    SummaryCut.Linked b.meter t.book.joint ∧
    b.usable = (match a with | .response _ usable => usable | _ => false) := by
  intro t b
  obtain ⟨closed,owner,_⟩ := joined held c a rows n
  have link : SummaryCut.Linked (meter s) s.book.joint := ⟨rfl,rfl,Nat.le_add_right ..⟩
  have pass := (SummaryIntent.authorized ok.1 held).2.2.2
  obtain ⟨next,_,_,_,usable⟩ := SummaryCut.compaction link pass a
  have sound := (SummaryIntent.one ok.1 (.callback k.intent.stamp.id a) trivial).2.1
  change SummaryIntent.Valid _ (SummaryIntent.step s.book (.callback k.intent.stamp.id a)) at sound
  rw [SummaryIntent.matched held] at sound
  unfold t; rw [closed,owner]
  refine ⟨sound,rfl,(SummaryCut.bridge ok.1.1 a).2.1,?_,next,usable⟩
  simp only [charges,List.filterMap_append]; cases a <;> rfl

@[coder_level 3] theorem late (wrong : ∀ p, s.book.pending = some p → k.intent.stamp.id ≠ p.stamp.id)
    (c : Catalog) (a : Result) (rows : List Nat) (n : Nat) :
    finish c s k a rows n = (s,none) := by
  simp only [finish,(SummaryIntent.mismatch s.book _ a wrong).1]

@[coder_level 3] theorem duplicate (held : s.book.pending = some k.intent)
    (c : Catalog) (a b : Result) (xs ys : List Nat) (n m : Nat) :
    let t := (finish c s k a xs n).1
    finish c t k b ys m = (t,none) := by
  intro t; apply late
  simp [t,(joined held c a xs n).1]

@[coder_level 3] theorem installed (ok : Valid c initial s) (held : s.book.pending = some k.intent)
    {a : Result} {rows : List Nat} {n : Nat} {image : List CoreContext.Item}
    (hit : (finish c s k a rows n).2 = some image) :
    let t := (finish c s k a rows n).1
    Valid c initial t ∧ authority t.owner = some k.grant ∧
    Lifecycle.key t.book.joint.localState = k.turn ∧ s.view.full = k.original ∧ s.owner.checkpoint = k.checkpoint ∧
    k.image = render c s.view ∧ (∃ r, a = .response r true) ∧
    t.view.full = rows ∧ t.view.view = .full ∧ image = render c t.view ∧
    ViewPairs.Preserved c initial image ∧ ViewPairs.minimum c initial ≤ ViewPairs.size image ∧
    ViewPairs.size image ≤ n ∧ ViewPairs.size image < ViewPairs.size k.image := by
  intro t
  obtain ⟨valid,grant,turn,_,_,usable⟩ := payment ok held a rows n
  obtain ⟨_,owner,pub⟩ := joined held c a rows n
  rw [hit] at pub
  change (t.view,some image) = publish c s k a rows n at pub
  unfold publish at pub
  split at pub
  · rename_i active
    simp only [current,Bool.and_eq_true,beq_iff_eq] at active
    let o := offer s k a rows
    cases e : ViewPairs.attempt c s.view n (.compact o) with
    | mk u out =>
      unfold o at e
      rw [e] at pub
      cases out with
      | none => simp at pub
      | some result =>
        have send : (ViewPairs.attempt c s.view n (.compact o)).2 = some result := by unfold o; rw [e]
        obtain ⟨plan,imageOut,fits⟩ := ViewPairs.issued c send
        have v := (ViewPairs.planned c ok.2 plan).1
        unfold o at plan imageOut v; rw [e] at plan imageOut v
        change ViewPairs.compact c s.view n o = some u at plan
        obtain ⟨paid,snapshot,smaller,_,_,_,_,_,kind,_,_⟩ := ViewPairs.replaced c plan
        have returned : ∃ r, a = .response r true := by
          change (offer s k a rows).batch.usable = true at paid
          rw [usable] at paid
          cases a with
          | response r u => exact ⟨r,congrArg (Result.response r) paid⟩
          | _ => contradiction
        change (t.view,some image) = (rebase u,some result) at pub
        have left := (Prod.mk.inj pub).1
        have right := Option.some.inj (Prod.mk.inj pub).2
        have same : render c (rebase u) = render c u := by simp [render,rebase,ViewPairs.front,ViewPairs.selected,kind]
        have rendered : image = render c (rebase u) := right.trans (imageOut.trans same.symm)
        have rebased : ViewPairs.Valid c initial (rebase u) := ⟨v.2,v.2⟩
        have bound := ViewPairs.bound c rebased
        change Valid c initial t ∧ _
        refine ⟨⟨?_,by rw [left]; exact rebased⟩,grant.trans active.1.1,turn.trans active.1.2,active.2.1,active.2.2,
          snapshot,returned,?_,?_,?_,?_,?_,right ▸ fits,?_⟩
        · unfold t; rw [owner]; exact valid
        · rw [left]; simp [rebase,selected,kind,o,offer]
        · rw [left]; rfl
        · rw [left]; exact rendered
        · rw [rendered]; exact ViewPairs.preserved c rebased
        · rw [rendered]; exact bound
        · change o.snapshot = render c s.view at snapshot
          change ViewPairs.size image < ViewPairs.size o.snapshot
          rw [snapshot,rendered,same]; simpa only [render,ViewPairs.front,kind,selected] using smaller
  · simp at pub

@[coder_level 3] theorem refused (held : s.book.pending = some k.intent)
    {a : Result} {rows : List Nat} {n : Nat} (no : (finish c s k a rows n).2 = none) :
    (finish c s k a rows n).1.view = s.view := by
  have pub := (joined held c a rows n).2.2
  rw [no] at pub
  unfold publish at pub
  split at pub
  · cases e : ViewPairs.attempt c s.view n (.compact (offer s k a rows)) with
    | mk u out => rw [e] at pub; cases out <;> simp at pub; exact pub
  · exact (Prod.mk.inj pub).1

-- Failure to install does not roll back a paid result, even when the
-- failure is a concurrent edit, revocation or an impossible pin budget.
@[coder_level 3] theorem retained (ok : Valid c initial s) (held : s.book.pending = some k.intent)
    (r : Session.Receipt) (usable : Bool) (rows : List Nat) (n : Nat)
    (bad : authority s.owner ≠ some k.grant ∨ s.view.full ≠ k.original ∨ k.image ≠ render c s.view ∨
      n < ViewPairs.minimum c initial ∨ usable = false ∨ s.owner.checkpoint ≠ k.checkpoint) :
    let t := finish c s k (.response r usable) rows n
    t.2 = none ∧ t.1.view = s.view ∧ Valid c initial t.1 ∧
    t.1.book.joint = SummaryCut.post s.book.joint r ∧
    charges t.1.book.closed = charges s.book.closed ++ [(k.intent.stamp.id,r)] := by
  intro t
  obtain ⟨valid,grant,_,paid,_⟩ := payment ok held (.response r usable) rows n
  obtain ⟨book,owner,_⟩ := joined held c (.response r usable) rows n
  have no : t.2 = none := by
    cases h : t.2 with
    | none => rfl
    | some image =>
      obtain ⟨_,cur,_,orig,revision,same,⟨_,good⟩,_,_,_,_,lo,hi,_⟩ := installed ok held h
      rcases bad with b|b|b|b|b|b
      · exact (b (grant.symm.trans cur)).elim
      · exact (b orig).elim
      · exact (b same).elim
      · exact (Nat.not_le_of_lt b (Nat.le_trans lo hi)).elim
      · exact (Bool.false_ne_true (b.symm.trans (Result.response.inj good).2)).elim
      · exact (b revision).elim
  have keep := refused held no
  refine ⟨no,keep,⟨?_,keep.symm ▸ ok.2⟩,?_,paid⟩
  · unfold t; rw [owner]; exact valid
  · unfold t; rw [book]; rfl

-- Receipt contents determine accounting and goal status. Candidate prose,
-- size, usability and even acceptance versus rejection cannot affect them.
@[coder_level 3] theorem independent (held : s.book.pending = some k.intent) (c : Catalog)
    (r : Session.Receipt) (u v : Bool) (xs ys : List Nat) (n m : Nat) :
    let x := (finish c s k (.response r u) xs n).1
    let y := (finish c s k (.response r v) ys m).1
    x.book.joint = y.book.joint ∧ charges x.book.closed = charges y.book.closed ∧ x.owner = y.owner := by
  intro x y
  obtain ⟨bx,ox,_⟩ := joined held c (.response r u) xs n
  obtain ⟨by',oy,_⟩ := joined held c (.response r v) ys m
  unfold x y; rw [bx,by',ox,oy]
  exact ⟨rfl,by simp only [charges,List.filterMap_append]; rfl,rfl⟩

@[coder_level 3] theorem recall_source (ok : Valid c initial s) (held : s.book.pending = some k.intent)
    {a : Result} {rows : List Nat} {n m : Nat} {image out : List CoreContext.Item}
    (hit : (finish c s k a rows n).2 = some image) (later : List ViewPairs.Request)
    (again : (ViewPairs.attempt c (finish c s k a rows n).1.view m (.recall true)).2 = some out) :
    let u := (ViewPairs.attempt c (finish c s k a rows n).1.view m (.recall true)).1
    out = (rows ++ c.tail).map (ViewPairs.load c) ∧
    ViewPairs.Preserved c initial (render c (ViewPairs.run c u later)) ∧
    ∀ limit marker, (ViewPairs.attempt c (ViewPairs.run c u later) limit (.recall marker)).2 = none := by
  obtain ⟨valid,_,_,_,_,_,_,full,_⟩ := installed ok held hit
  obtain ⟨_,_,_,same,_⟩ := ViewPairs.recalled c valid.2 again later m true
  have approved := (ViewPairs.issued c again).1
  exact ⟨by rw [same,full],ViewPairs.preserved c (ViewPairs.suffix c (ViewPairs.planned c valid.2 approved).1 later).1,
    fun limit marker => by rw [(ViewPairs.recalled c valid.2 again later limit marker).2.2.2.2]⟩
end Coder.System.ViewSettlement
