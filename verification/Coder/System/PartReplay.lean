import Coder.System.PartBill

namespace Coder.System.PartFuel
open Session VisitBridge

@[coder_level 2] theorem limits (p : Nat) :
    let n := VisitFuel.cap 2
    (VisitFuel.denied n 0 ((route p).flatMap Activation.Block.items) = none ↔ p ≤ 42) ∧
    ((asks (run p n)).length = 2 ↔ p ≤ 43) ∧
    ((asks (run p n)).length = 1 ↔ 44 ≤ p ∧ p ≤ 47) := by
  intro n
  have live : n = 256 := by decide +revert
  have fits := LiveBudget.fits (route p) 256
  change VisitFuel.denied 256 0 ((route p).flatMap Activation.Block.items) = none ↔
    run p 256 = (route p).flatMap Activation.Block.items at fits
  rw [live,fits,(size p 256).2,sends]
  unfold queue
  split <;> split <;> simp <;> omega

@[coder_level 1] def atSite (xs : List Entry) (site outcome : String) :=
  (xs.filter fun e => e.frame == 0 && e.site == site && e.outcome == outcome).map Entry.id

@[coder_level 4] def row (p : Nat) : List Nat :=
  let n := VisitFuel.cap 2
  let xs := run p n
  let delivered := atSite xs "queue" "delivered"
  let begun := atSite xs "turn" "ready"
  let main := asks xs
  let reports := settled xs
  let seed := Accounting.record {} (measured .progress).call
  let rs := (reports ++ main).map (fun _ => measured .progress)
  let b := ledger seed rs
  let offers := SigilGoal.offer true false
  let error := ((route p).flatMap Activation.Block.items).length > n
  let output := !(atSite xs "queue" "done").isEmpty
  let wire := ["summary","goal"] ++ delivered.flatMap fun _ => ["assistant","developer"]
  [reports.length,xs.length,(decide error).toNat,output.toNat,
    delivered.headD 0,begun[1]?.getD 0,main.headD 0,main[1]?.getD 0,
    wire.length,offers.length,main.length,delivered.length,seed.calls+main.length,
    b.calls,units rs,(decide error).toNat]

@[coder_level 4] theorem witnesses :
    let n := VisitFuel.cap 2
    let t := run 46 n
    let u := run 42 n
    atSite t "queue" "delivered" = [255] ∧ t.getLast? = some (root 256 "turn" "ready") ∧
    VisitFuel.denied n 0 ((route 46).flatMap Activation.Block.items) = some (root 257 "edit" "ready") ∧
    asks t = [248] ∧ asks u = [228,247] ∧ u.getLast? = some (root 254 "queue" "done") := by
  decide +kernel

end Coder.System.PartFuel

@[coder_level 4] def Coder.foregroundFuel := [42,46].map System.PartFuel.row
