import Coder.System.LockIdentity
import Coder.System.LeaseReplay

/-! Reclaim after the editor was idle, with the original descriptor still
open. No other writer, no missing directory, and one explicit submission.
Exit diagnostics and file metadata are independently checked by the PTY. -/
namespace Coder.System.LockIdentity
open GoalResume

@[coder_level 4] def row (graph replace : Bool) :=
  let c := Session.fixture 100
  let fd : Identity := ⟨1,10⟩
  let path := if replace then {fd with ino := 11} else fd
  let seed : State := ⟨{disk := paused graph 100},none⟩
  let (verdict,ready) := apply fd c seed (.reclaim 7 (.path path))
  let retry := Restart.mk graph 1 45 (some 1000000000) (billed .complete 1)
  let done := match verdict with
    | .lease (.acquired key) => next fd c ready (.commit key retry)
    | _ => ready
  let error := decide (verdict = Result.replaced)
  let posts := calls done.core.disk - calls seed.core.disk
  let unchanged := (posts == 0).toNat
  [graph.toNat,(decide (path ≠ fd)).toNat,seed.core.held.isNone.toNat,1,
    error.toNat,error.toNat,(decide (verdict = Result.lease .busy)).toNat,0,1,
    unchanged,unchanged,unchanged,posts,posts,posts,
    if posts == 0 then 0 else 100 - ready.core.disk.state.goal.used,
    ready.core.held.isSome.toNat,done.core.held.isNone.toNat,
    (done.core.disk.state.goal.status == Goal.Status.complete).toNat] ++
    Lease.snapshot done.core.disk (graph.toNat * calls done.core.disk)

end Coder.System.LockIdentity

@[coder_level 4] def Coder.lockIdentity := [false,true].flatMap fun graph =>
  [false,true].map (System.LockIdentity.row graph)
