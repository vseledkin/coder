import Coder.System.RecallTrail

/-! Stable writer handoff. The marker and protected suffix are already
in the committed image. Fit of the content alone is necessary but not
sufficient when the request also includes instructions and offered tools.
Weights are supplied in common units; this is not a tokenizer theorem. -/
namespace Coder.System.RecallDispatch
open RecallWindow
open ViewPairs (Catalog load size refs Preserved)
open ViewRecall (Marker supply)
open ViewSettlement (Writer Valid)

@[coder_level 1] structure Offer where
  limit : Nat
  overhead : Nat
  live : Bool
  turns : Nat
  cap : Option Nat

@[coder_level 2] def gate (x : Offer) (image : List CoreContext.Item) : Gate :=
  ⟨x.cap,x.turns,x.live,some x.limit,size image + x.overhead⟩

-- The spending ledger is read from the writer, not supplied by the
-- caller. Only the historical receipt references come from the window.
@[coder_level 3] def handoff (c : Catalog) (w : Writer) (k : Marker) (x : Offer)
    (s : RecallWindow.State) : Option (Writer × RecallWindow.State) := do
  guard (s.phase == .pending && s.wire.isNone)
  let (u,some image) := supply c w k x.limit x.cap | none
  guard (refs image == s.source)
  let b := {s.book with ledger := w.book.joint.meter.bill}
  let sent := step {s with book := b} (.prepare (gate x image))
  guard sent.wire.isSome
  return (u,sent)

variable {c : Catalog} {w u : Writer} {s t : RecallWindow.State} {k : Marker} {x : Offer} {initial : List Nat}

@[coder_invariant, coder_level 3] def Bound (w : Writer) (s : RecallWindow.State) : Prop :=
  s.book.ledger = w.book.joint.meter.bill ∧ s.phase = .pending ∧ s.wire = none

@[coder_level 3] theorem issued (ok : Valid c initial w) (aligned : Bound w s)
    (hit : handoff c w k x s = some (u,t)) :
    Valid c initial u ∧ u.book = w.book ∧ u.owner = w.owner ∧ u.view.recalled ∧
    w.owner.checkpoint = k.checkpoint ∧ Lifecycle.key w.book.joint.localState = k.turn ∧
    Ownership.authority w.owner = some k.grant ∧ w.book.pending = none ∧
    s.source = k.source ++ c.tail ∧ t.wire = some s.source ∧ t.book = s.book ∧ t.phase = .waiting ∧
    ∃ image, refs image = s.source ∧ Preserved c initial image ∧ size image + x.overhead ≤ x.limit ∧
      Accepted s.book (gate x image) ∧ t = step s (.prepare (gate x image)) := by
  obtain ⟨bill,ready,fresh⟩ := aligned
  cases h : supply c w k x.limit x.cap with
  | mk next result =>
    cases result with
    | none => simp [handoff,ready,fresh,h,guard] at hit
    | some image =>
      have data := ViewRecall.delivered ok (show (supply c w k x.limit x.cap).2 = some image by rw [h])
      rw [h] at data
      obtain ⟨valid,book,owner,used,eq,pins,_,ck,turn,grant,idle,_⟩ := data
      have source : refs image = k.source ++ c.tail := by rw [eq,ViewPairs.load_refs]
      simp only [handoff,ready,fresh,h,← bill] at hit
      by_cases check : refs image = s.source
      · by_cases funds : allowed s.book (gate x image) = true
        · by_cases fitsNow : fits (gate x image) = true
          · simp [guard,check,step,funds,fitsNow] at hit
            obtain ⟨rfl,rfl⟩ := hit
            have fit : size image + x.overhead ≤ x.limit := by exact of_decide_eq_true fitsNow
            exact ⟨valid,book,owner,used,ck,turn,grant,idle,check.symm.trans source,rfl,rfl,rfl,
              image,check,pins,fit,authorized funds fitsNow,by simp [step,ready,funds,fitsNow]⟩
          · simp [guard,check,step,funds,fitsNow] at hit; contradiction
        · simp [guard,check,step,funds] at hit; contradiction
      · simp [guard,check] at hit; contradiction

@[coder_level 3] theorem paid_before_send {before : Book} {full : List Nat} {id : Nat}
    {r : Session.Receipt} {spans : List ContextPolicies.Entry}
    (ok : Valid c initial w) (aligned : Bound w s) (opened : openWindow before full id r false true spans = some s)
    (hit : handoff c w k x s = some (u,t)) (later : List Action) :
    let after := (later.foldl step (step t .bareOverflow)).book
    after.ledger = w.book.joint.meter.bill ∧ after.ledger = Accounting.record before.ledger r.call ∧
    after.journal = before.journal ++ [(before.ledger.calls+1,r)] ∧
    t.wire = some (full ++ [id]) ∧ full ++ [id] = k.source ++ c.tail := by
  obtain ⟨_,_,_,_,_,_,_,_,src,wire,paid,waiting,_⟩ := issued ok aligned hit
  obtain ⟨_,_,_,rfl,_⟩ := recognized opened
  rw [bare waiting]
  exact ⟨(congrArg Book.ledger paid).trans aligned.1,congrArg Book.ledger paid,congrArg Book.journal paid,wire,src⟩

open ViewSettlement.Demo in
@[coder_level 4] theorem example_window :
    let v := {before with view := {before.view with view := .projected}}
    let k : Marker := ⟨[0],v.owner.checkpoint,Lifecycle.key v.book.joint.localState,SettlementChecks.question.grant⟩
    let s : RecallWindow.State := {source := [0,2,3,4],book := ⟨v.book.joint.meter.bill,[]⟩}
    let x : Offer := ⟨15,2,true,1,none⟩
    Valid catalog [0] v ∧ Bound v s ∧ ViewRecall.ask v true = some k ∧
    ((handoff catalog v k x s).map fun pair => pair.2.wire) = some (some [0,2,3,4]) ∧
    handoff catalog v k {x with limit := 14} s = none ∧
    handoff catalog v k {x with live := false} s = none ∧
    handoff catalog v {k with checkpoint := k.checkpoint+1} x s = none ∧
    handoff catalog v k x {s with source := [0,2,4,3]} = none :=
  ⟨⟨start.1.1,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Coder.System.RecallDispatch
