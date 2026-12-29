import Coder.System.SocketSlots
import Coder.Sigil.Loopback
import Coder.Sigil.Disconnect

/-! Drop a dependent fragment after supersession. The failed adapter visit
returns no reply, but a terminal already attributed to the first response
is independent of both the graph result and the steering rollback. -/
namespace Coder.SigilDisconnect
open System.SocketSlots System.Session

@[coder_level 1] def opening (report : Option Receipt) : List Frame :=
  [.create (some "initial"),.send,.send,.send,.ack true,.ack false,.ack true,
   .terminal none report,.create (some "middle")]

@[coder_level 3] theorem superseded (r : Option Receipt) :
    let after := (run {} (opening r)).1
    after.notes = SigilQueue.events ∧ after.active = some "middle" ∧
    names after.rows = ["initial"] ∧ bills after.rows = r.toList ∧
    Steering.returned (Steering.run after.notes) false = [0,1,2] ∧
    step after (.terminal (some "initial") r) = none := by
  cases r <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 1] def predecessor (quoted : Bool) : Receipt :=
  let price := if quoted then some 20000000 else none
  ⟨some ⟨40,8,0,0⟩,some 2,price,.progress,price,true⟩

-- Unreported disconnects offer the unchanged view over HTTP. A reported
-- stop reaches the failed ask but contributes no returned graph call.
@[coder_level 3] def paidCut (quoted : Bool) : List Nat :=
  let s := (run {} (opening (some (predecessor quoted)))).1
  let rs := bills s.rows
  let retry := rs.isEmpty
  let sent := Steering.run s.notes
  let used := Steering.consumed sent false
  let back := Steering.returned sent false
  let replied : List Agent.Reply := []
  let saved := (SigilLoopback.history 1 replied).getLast?.getD 0
  let b := (rs.map Receipt.call).foldl Accounting.record {}
  [1,retry.toNat,b.calls,used.length,0,(!retry).toNat,replied.length,saved] ++
    (rs.flatMap fun r => [1,1,r.call.input,r.call.cached,((r.sample.map (·.written)).getD 0),
      r.call.output,r.cacheMeasured.toNat,r.call.counted.toNat,r.charge.isSome.toNat,
      (r.charge.getD 0)/1000]) ++ back.map SigilQueue.noteCode

@[coder_level 3] theorem disagreement (quoted : Bool) :
    (paidCut quoted).take 8 = [1,0,1,0,0,1,0,1] ∧
    (paidCut quoted).drop 18 = [3,4,3] ∧
    (paidCut quoted)[16]? = some quoted.toNat ∧
    (paidCut quoted)[17]? = some (if quoted then 20000 else 0) := by
  cases quoted <;> exact ⟨rfl,rfl,rfl,rfl⟩
end Coder.SigilDisconnect

@[coder_level 4] def Coder.sigilDisconnect :=
  Coder.SigilDisconnect.unreported ++ [Coder.SigilDisconnect.paidCut false, Coder.SigilDisconnect.paidCut true]
