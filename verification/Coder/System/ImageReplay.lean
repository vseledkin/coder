import Coder.System.Image

/-! Two distinct reservations on one normalized local billing basis. The
opaque stamp and generation comparisons below are relational, not literal
Rust identifiers. The real ID, timestamp and saved basis are checked at
capture, not represented as part of the exported ledger. -/
namespace Coder.System.Image
open Recovery

@[coder_level 0] def fields (p : Pending) (s : Disk) : List Nat :=
  let status := match s.session.goal.status with
    | .active => 0 | .paused => 1 | .complete => 2 | _ => 3
  [s.session.bill.calls,s.session.bill.output,s.session.goal.used,status,
   (s.billing.last == some p.stamp).toNat,s.billing.receipt.toNat,s.billing.entries,
   if s.billing.entries == 0 then 0 else s.session.bill.output,
   s.repairs,s.pending.toNat,s.transcript.generation - p.generation]

@[coder_level 0] def job (out stamp : Nat) : Job :=
  {fixture with receipt := {fixture.receipt with output := some out},stamp}

@[coder_level 3] def rows (graph : Bool) (code : Nat) (k : Cut) : List (List Nat) :=
  let a := job 7 71
  let b := job 8 72
  [a,b].map fun j =>
    let p := capture j
    let s := interrupt j k
    let once := load j.config s p
    let twice := load j.config once p
    let counts := p.counts.getD ⟨0,0,0,0⟩
    -- Basis equality is a fixture input: the same local route with no price.
    [graph.toNat,code,(a.base.generation == b.base.generation).toNat,1,
      (a.stamp != b.stamp).toNat,counts.input,counts.cached,counts.written,
      p.output.getD 0,s.saved.toNat] ++ fields p s ++ fields p once ++ fields p twice

end Coder.System.Image

open Coder.System.Image in
@[coder_level 3] def Coder.pendingImage := [false,true].flatMap fun graph =>
  rows graph 1 .reserved ++ rows graph 4 .recorded ++ rows graph 8 .debited
