import Coder.System.RawChronology

/-! Read the order and attempt identities from the same recovered stream.
The shorter run has no delivery callback at its bound; its common stop
cannot be interpreted as proof of a negative queue poll. -/
namespace Coder.System.ClockBranch
open Common VisitReplay RawChronology

-- Admission: two cost checks, user save. Delivery: prepare → send → peer
-- → receive → settle → checked. Keep the admission checks at their cuts.
@[coder_level 0] def opening : List (Nat × Nat × Nat) := [(1,1,1),(1,1,1),(1,2,0)]
@[coder_level 0] def round (n outcome : Nat) : List (Nat × Nat × Nat) :=
  [(0,5,n),(1,1,1),(1,1,1),(0,6,0),(0,7,0),(1,3,0),(0,18,200),(1,4,200),
   (0,8,0),(0,9,outcome),(1,5,outcome),(0,10,0)]

-- Retain physical attempt, accepted reply, billing ordinal, units and
-- goal status at each settlement, distinct from the graph visit number.
@[coder_level 1] def debit (r : List Nat) : Option (List Nat) := do
  guard (r.take 2 == [0,9])
  return [← r[15]?,← r[16]?,← r[17]?,← r[11]?,← r[13]?]

@[coder_level 1] def deliveryIds (rows : Rows) : List Nat :=
  (delivery rows).filterMap fun r => if phase r = 11 then r[5]? else none

@[coder_level 4] theorem completion :
    let p := VisitSettlement.plan
    let n := (Chronology.pair false 4 p).1
    let s := (Chronology.pair true 4 p).1
    ∃ xs, decode false 4 p n = some xs ∧ decode true 4 p s = some xs ∧
      inverse false 4 p xs = some n ∧ inverse true 4 p xs = some s ∧
      xs.mapM MixedJoin.tag = some (opening ++ round 1 1 ++ [(0,14,0),(1,1,1),(0,16,0)] ++
        round 2 2 ++ [(0,17,0),(0,20,1)]) ∧
      xs.filterMap debit = [[1,1,1,27,1],[2,2,2,54,3]] ∧
      deliveryIds s = [20,41] ∧ MixedJoin.read (xs.take 27) = some ⟨2,1,2⟩ := by
  intro p n s
  obtain ⟨xs,_,eq,_,a,b,c,d⟩ := joined ⟨4,by decide⟩
  refine ⟨xs,a,b,c,d,?_⟩
  rw [eq]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by
    have obs := MixedJoin.observed false []
    rw [List.append_nil] at obs
    exact obs⟩

@[coder_level 4] theorem limit :
    let p : Schedule := {budget := 100,limit := 1}
    let n := (Chronology.pair false 2 p).1
    let s := (Chronology.pair true 2 p).1
    ∃ xs, decode false 2 p n = some xs ∧ decode true 2 p s = some xs ∧
      inverse false 2 p xs = some n ∧ inverse true 2 p xs = some s ∧
      xs.mapM MixedJoin.tag = some (opening ++ round 1 1 ++ [(0,17,0),(0,20,1)]) ∧
      xs.filterMap debit = [[1,1,1,27,1]] ∧ deliveryIds s = [] := by
  intro p n s
  obtain ⟨xs,_,eq,_,a,b,c,d⟩ := joined ⟨2,by decide⟩
  refine ⟨xs,a,b,c,d,?_⟩
  rw [eq]
  decide +kernel

end Coder.System.ClockBranch
