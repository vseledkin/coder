import Coder.System.MixedJoin

/-! One child per raw stream. Recover the exact controller clock from the
shared events, not from a second run or by sorting two projected lists. -/
namespace Coder.System.RawChronology
open Common VisitReplay

@[coder_level 0] def delivery (raw : Rows) := raw.filter fun r => r.length == 23
@[coder_level 0] def admission (raw : Rows) :=
  (raw.filter fun r => r.length == 24).map List.dropLast

-- Count the very slots consumed by weave. Its take/drop alone could
-- silently accept a short final group or leave a trailing sample.
@[coder_level 1] def slots (g : Bool) : Rows → Nat
  | [] => 0
  | r :: rs => Chronology.width g r (phase (rs.headD [])) + slots g rs

@[coder_level 1] def fits (g : Bool) (i : Nat) (d a : Rows) : Bool :=
  !d.isEmpty && a.length == 3 + slots g d &&
    (a.mapIdx fun j r => r.length == 23 && r.take 3 == [g.toNat,i,j+1]).all id

@[coder_level 2] def merge (g : Bool) (p : Schedule) (d a : Rows) : Rows × Rows :=
  let tail := Chronology.weave g (p.limit == 1) 0 (a.drop 3) d
  ((a.take 3).map (· ++ [0]) ++ tail.1, (a.take 3).map (fun x => 1 :: x.drop 1) ++ tail.2)

-- Common.recover checks every delivery slot and consumes all events.
-- Rebuild the admission headers and tick positions; even an unknown tag
-- or an out-of-order shared row must fail the final equality.
@[coder_level 3] def inverse (g : Bool) (i : Nat) (p : Schedule) (xs : Rows) : Option Rows := do
  let es ← (xs.filter fun r => r.head? == some 0).mapM MixedJoin.untag
  let d ← recover g i p es
  let a := (xs.filter fun r => r.head? == some 1).map fun r => g.toNat :: r.drop 1
  let both := merge g p d a
  if fits g i d a = true ∧ both.2 = xs then some both.1 else none

@[coder_level 3] def decode (g : Bool) (i : Nat) (p : Schedule) (raw : Rows) : Option Rows :=
  let d := delivery raw
  let a := admission raw
  let both := merge g p d a
  if fits g i d a = true ∧ both.1 = raw ∧ inverse g i p both.2 = some raw then some both.2 else none

variable {g : Bool} {i : Nat} {p : Schedule} {raw xs : Rows}

@[coder_level 3] theorem exact_clock (ok : decode g i p raw = some xs) :
    let d := delivery raw
    let a := admission raw
    d ≠ [] ∧ a.length = 3 + slots g d ∧ merge g p d a = (raw,xs) ∧
      inverse g i p xs = some raw := by
  simp only [decode] at ok
  split at ok
  · rename_i h
    obtain ⟨fit,eq,back⟩ := h
    simp only [fits,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,beq_iff_eq] at fit
    exact ⟨fit.1.1,fit.1.2,Prod.ext eq (Option.some.inj ok),Option.some.inj ok ▸ back⟩
  · contradiction

@[coder_level 3] theorem unique (ok : decode g i p raw = some xs) {other : Rows}
    (also : decode g i p other = some xs) : raw = other :=
  Option.some.inj ((exact_clock ok).2.2.2.symm.trans (exact_clock also).2.2.2)

-- Small finite checks only for the admission header, arity and nonempty
-- output. The clocks, inverse and comparison below use the existing proofs.
@[coder_level 4] theorem headers : ∀ (j : Fin 6) (b : Bool),
    let plan := schedules[j.val]?.getD {budget := 0}
    let a := Admission.history b j plan
    fits b j (history b j plan) a = true ∧
    (a.map (fun x => 1 :: x.drop 1)).map (fun x => b.toNat :: x.drop 1) = a ∧
    (Chronology.pair b j plan).2 ≠ [] := by
  decide +kernel

@[coder_level 4] theorem read (j : Fin 6) (b : Bool) :
    let plan := schedules[j.val]?.getD {budget := 0}
    let both := Chronology.pair b j plan
    decode b j plan both.1 = some both.2 := by
  intro plan both
  have hit : schedules[j.val]? = some plan := by
    have lt : j.val < schedules.length := j.isLt
    unfold plan; rw [List.getElem?_eq_getElem lt]; rfl
  have complete : Chronology.complete b j plan := by
    have h := Chronology.joined j
    cases b; exact h.1; exact h.2.1
  obtain ⟨d,a,_,events,extra,_⟩ := complete
  obtain ⟨fit,head,_⟩ := headers j b
  have back : recover b j plan (trace b plan (history b j plan)) = some (history b j plan) := by
    obtain ⟨_,_,left,right,_⟩ := paired hit
    cases b; exact left; exact right
  have rev : inverse b j plan both.2 = some both.1 := by
    unfold inverse both
    rw [events,MixedJoin.invert]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [back]
    simp only [Option.bind_some]
    rw [extra,head]
    exact ite_eq_left ⟨fit,rfl⟩
  unfold decode delivery admission both
  rw [d,a]
  exact ite_eq_left ⟨fit,rfl,rev⟩

@[coder_level 4] theorem joined (j : Fin 6) :
    let plan := schedules[j.val]?.getD {budget := 0}
    let n := Chronology.pair false j plan
    let s := Chronology.pair true j plan
    ∃ shared, shared ≠ [] ∧ shared = n.2 ∧ shared = s.2 ∧
      decode false j plan n.1 = some shared ∧ decode true j plan s.1 = some shared ∧
      inverse false j plan shared = some n.1 ∧ inverse true j plan shared = some s.1 := by
  intro plan n s
  have eq : n.2 = s.2 := (Chronology.joined j).2.2
  have left := read j false
  have right : decode true j plan s.1 = some n.2 := eq.symm ▸ read j true
  exact ⟨n.2,(headers j false).2.2,rfl,eq,left,right,(exact_clock left).2.2.2,
    (exact_clock right).2.2.2⟩

namespace Controls

-- The fourth admission observation (first budget check) follows three
-- preflight rows and delivery ordinal 9. Only its last column is edited.
@[coder_level 0] def shifted (rows : Rows) := rows.modify 12 fun r => r.set 23 19

@[coder_level 0] def clock (rs : Rows) : Option (List Nat × Option Nat) :=
  rs[12]?.map fun r => (r.take 4,r[23]?)

@[coder_level 3] theorem displaced {d a bad : Rows} {es : List Event} {both : Rows × Rows}
    (whole : Chronology.lossless d a es both) (ok : decode g i p both.1 = some both.2)
    (de : delivery bad = delivery both.1) (ad : admission bad = admission both.1)
    (size : bad.length = both.1.length) (different : both.1 ≠ bad) :
    Chronology.lossless d a es (bad,both.2) ∧ decode g i p bad = none := by
  obtain ⟨left,right,num,rest⟩ := whole
  have same := (exact_clock ok).2.2.1
  refine ⟨⟨de.trans left,ad.trans right,size.trans num,rest⟩,?_⟩
  simp only [decode,de,ad,same,different,and_false,false_and,ite_false]

@[coder_level 4] theorem tick :
    let p := VisitSettlement.plan
    let pair := Chronology.pair true 4 p
    let bad := shifted pair.1
    clock pair.1 = some ([1,4,4,1],some 9) ∧ clock bad = some ([1,4,4,1],some 19) ∧
    Chronology.lossless (history true 4 p) (Admission.history true 4 p)
      (trace true p (history true 4 p)) (bad,pair.2) ∧
    decode true 4 p pair.1 = some pair.2 ∧ decode true 4 p bad = none := by
  intro p pair bad
  have edit : clock pair.1 = some ([1,4,4,1],some 9) ∧ clock bad = some ([1,4,4,1],some 19) ∧
      delivery bad = delivery pair.1 ∧ admission bad = admission pair.1 ∧
      bad.length = pair.1.length := by decide +kernel
  obtain ⟨nine,nineteen,d,a,size⟩ := edit
  have ok : decode true 4 p pair.1 = some pair.2 := read ⟨4,by decide⟩ true
  have whole : Chronology.complete true 4 p := (Chronology.joined ⟨4,by decide⟩).2.1
  have different : pair.1 ≠ bad := by
    intro eq
    rw [eq,nineteen] at nine
    contradiction
  have h := displaced (both := pair) whole ok d a size different
  exact ⟨nine,nineteen,h.1,ok,h.2⟩

end Controls
end Coder.System.RawChronology
