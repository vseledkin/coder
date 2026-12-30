import Coder.System.Lease
import Coder.System.PendingDraft

/-! The competing terminal starts with a one-charge snapshot. Its first
attempt is rejected before authority to submit is obtained. Only an
explicit retry can consume the draft, using the current owner's save. -/
namespace Coder.System.Lease
open GoalResume

@[coder_level 0] def snapshot (s : Saved) (exits : Nat) :=
  [calls s,s.state.goal.used,s.state.bill.cost / 10000000,s.models.length,exits]

@[coder_level 4] def row (first other tight : Bool) : List Nat :=
  let cfg := Session.fixture 100
  let seed : State := {disk := paused first 100}
  let owner := next cfg seed (.acquire 2 true)
  let (claim,waiting) := apply cfg owner (.acquire 1 true)
  let busy := claim == .busy
  let draft := Draft.enter true [Draft.Part.text 1]
  let returned := if busy then Draft.restore draft else []
  let pause := Restart.mk other 1 45 (some 1000000000) (billed .pause 1)
  let after := next cfg waiting (.commit ⟨2,1⟩ pause)
  let acquired := next cfg after (.acquire 1 true)
  let cap := if tight then 20000000 else 30000000
  let retry := Restart.mk first 1 46 (some cap) (billed .complete 1)
  let done := next cfg acquired (.commit ⟨1,2⟩ retry)
  let sent := calls after.disk < calls done.disk
  let exits := first.toNat + other.toNat
  [first.toNat,other.toNat,tight.toNat] ++ snapshot seed.disk first.toNat ++
    [100 - owner.disk.state.goal.used,calls owner.disk + 1,owner.disk.models.length,
     waiting.held.isSome.toNat,busy.toNat,(calls waiting.disk == calls owner.disk).toNat,
     after.held.isNone.toNat,returned.length,calls acquired.disk - calls after.disk] ++
    snapshot after.disk exits ++
    [(!sent).toNat,if sent then 100 - acquired.disk.state.goal.used else 0,
     (sent && acquired.held.isSome).toNat,calls done.disk] ++
    snapshot done.disk (exits + if sent then first.toNat else 0) ++
    [(done.disk.state.goal.status == .complete).toNat]

end Coder.System.Lease

@[coder_level 4] def Coder.leaseHandoff := [false,true].flatMap fun first =>
  [false,true].flatMap fun other => [false,true].map (System.Lease.row first other)
