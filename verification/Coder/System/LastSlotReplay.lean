import Coder.System.LastSlot

namespace Coder.System.LastSlot
open Session VisitBridge Activation PartFuel

-- The two compared schedules have exactly one seed outside the goal,
-- no failed HTTP attempts and no duplicate or missing receipts. The
-- comparison projects turns and reminders, not VM IDs, onto native.
@[coder_level 4] def row (graph : Bool) : List Nat :=
  let p := 68
  let n := VisitFuel.cap 3
  let xs := if graph then LastSlot.run p n else []
  let main := asks xs
  let reminders := atSite xs "queue" "delivered"
  let begun := atSite xs "turn" "ready"
  let finals := atSite xs "final" "ready"
  let stop := graph && decide (xs.length < ((paid p ++ third p).flatMap Block.items).length)
  let summaries := if graph then (settled xs).length else p
  let starts := if graph then begun.length else 3
  let posts := if graph then main.length else starts
  let saves := if graph then reminders.length else starts-1
  let checks := 2 + 2*starts + summaries + saves
  let r := measured .progress
  let seed := Accounting.record {} r.call
  let atSave := List.replicate (summaries+2) r
  let items := 2 + 2*saves
  let rs := List.replicate (summaries+posts) r
  let b := ledger seed rs
  let stamps := List.range' 1 (seed.calls+summaries+posts)
  let owner := (fixture 3000).owner
  let owners := stamps.map fun _ => owner
  let paused := Goal.reopen { (initial (fixture 3000)).goal with used := units rs }
  [graph.toNat,xs.length,stop.toNat,main.headD 0,reminders.headD 0,begun[1]?.getD 0,
   main[1]?.getD 0,finals[1]?.getD 0,reminders[1]?.getD 0,begun[2]?.getD 0,
   summaries,posts,stamps.length,starts,posts,checks,saves,saves,
   (ledger seed atSave).calls,units atSave,items,3000-units atSave,starts-2,posts-2,
   seed.calls+posts,b.calls,stamps.getLast?.getD 0,seed.calls+posts,b.calls,saves,
   items+(posts-2),paused.used,(decide (paused.status = .paused)).toNat,stop.toNat,
   (owners.all (· == owner)).toNat,stamps.eraseDups.length]

@[coder_level 4] theorem witnesses :
    let n := VisitFuel.cap 3
    let xs := LastSlot.run 68 n
    xs = saved 68 ∧ xs.getLast? = some (root n "queue" "delivered") ∧
    VisitFuel.denied n 0 ((paid 68 ++ third 68).flatMap Block.items) = some (root (n+1) "turn" "ready") ∧
    asks xs = [358,377] ∧ (settled xs).length = 68 ∧
    atSite xs "turn" "ready" = [2,366] ∧ atSite xs "queue" "delivered" = [365,384] := by
  intro n xs
  obtain ⟨now,refused,_⟩ := cut 68
  obtain ⟨_,last,asksEq,bills⟩ := layout 68
  have same : xs = saved 68 := now
  rw [same]
  refine ⟨rfl,last,refused,asksEq,?_,?_⟩
  · rw [bills,List.length_map,List.length_range]
  · decide +kernel

end Coder.System.LastSlot

@[coder_level 4] def Coder.foregroundLastSlot := [false,true].map System.LastSlot.row
