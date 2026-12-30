import Coder.System.RestorePrefix
import Coder.System.DirtyReplay
import Coder.System.CheckpointReplay

/-! A saved get_goal result with optional prior ordinary usage. Compare
intact, malformed and absent files with an exact last-good backup, before
or after charge metadata. There is no editable rollback at submission. -/
namespace Coder.System.RestorePrefix.Replay
open Recovery

open Session in
@[coder_level 1] def job : Job :=
  let c := Session.fixture 100
  let s := initial c
  ⟨c,dispatched s ⟨63,[fresh c s]⟩,measured .progress,2,⟨9,{},0⟩⟩

@[coder_level 3] def row (i k : Nat) (prior : Bool) (damage : Nat) (lost : Bool)
    (xs : List Nat) (d : Disk) : List Nat :=
  let opened := decide (k >= 2)
  let b := d.billing
  let g := d.session.goal
  let n := b.meter.calls
  let p := prior.toNat
  let merged := b.merged > 0
  let hidden := lost && opened && (p+n == 0)
  let items := if merged then xs ++ [4,5] else if hidden then [] else xs
  let exposed := opened || k == 0 || damage == 0
  let kind := if !exposed then 2-damage else if items == xs then 2 else 3
  let codes := CheckpointGate.digits items
  let ids := if b.entries == 0 then p else p*10+job.stamp
  let x := job.receipt.call
  [i,k,opened.toNat,d.transcript.generation-job.base.generation,d.pending.toNat,0,kind,
    if exposed then codes else 0,if merged then codes else CheckpointGate.digits xs,0,
    (!decide merged).toNat,exposed.toNat,hidden.toNat,hidden.toNat,p+b.meter.turns,p+n,
    p*12+n*x.input,p*2+n*x.cached,p*3+n*x.output,n,DirtyRefresh.Replay.status g.status,g.used,
    b.last.getD p,if b.receipt then job.stamp else 0,ids,d.repairs,hidden.toNat,1+(k-1),1,1,
    if opened then codes else 0,(!opened && (k == 1 || damage == 0)).toNat]

@[coder_level 3] def rows (guarded : Bool) (i : Nat) : List (List Nat) :=
  let prior := decide (i >= 6)
  let damage := i % 3
  let charged := i / 3 % 2 == 1
  let xs := if prior then [1,2,3] else [3]
  let d := interrupt job (if charged then .debited else .recorded)
  let lost := damage == 2 && !guarded
  let first := if lost then reopen job (DirtyRefresh.advance d) else
    if damage == 2 then ((resume job xs (some xs) d).getD ([],d)).2 else reopen job d
  let sample := fun k => row i k prior damage lost xs
  [sample 0 d,sample 1 d,sample 2 first,sample 3 (reopen job first)]

end Coder.System.RestorePrefix.Replay

@[coder_level 3] def Coder.missingTranscript := (List.range 12).flatMap (System.RestorePrefix.Replay.rows true)
