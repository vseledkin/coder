import Coder.System.SocketDebt

/-! One non-goal socket call. Use only the socket word and steering
projection; a continuation after a positive ack supplies its own reply.
The fallback peer returns an unreported refusal, never another debit.
Money here is the provider's supplied price without a configured tariff. -/
namespace Coder.System.HeldReplay
open SocketDebt
open ResponsesPort.Controls (request)
open Session (Receipt)

@[coder_level 0] inductive Cut | delta | released | dropped
@[coder_level 1] def first : Receipt :=
  ⟨some ⟨40,8,0,0⟩,some 2,some 20000000,.progress,some 20000000,true⟩
@[coder_level 1] def last : Receipt :=
  ⟨some ⟨13,0,0,0⟩,some 7,some 30000000,.progress,some 30000000,true⟩
@[coder_level 1] def frames (c : Cut) : List Input :=
  let close := Input.terminal (ResponsesPort.key request []) first
  [.steer,.text "provisional parcel"] ++ match c with
    | .delta => [.disconnect,.replace]
    | .dropped => [close,.disconnect,.replace]
    | .released => [close,.ack true,.handoff]

@[coder_level 0] def retired : Effect → Option Receipt
  | .retire _ r => some r
  | _ => none
@[coder_level 0] def committed : Effect → Bool
  | .retire .handoff _ => true
  | _ => false
@[coder_level 0] def retry : Effect → Bool
  | .retry => true
  | _ => false

@[coder_level 1] def slots (rs : List Receipt) (i : Nat) : List Nat :=
  match rs[i]? with
  | some r => [1,i+1,(r.charge.getD 0)/1000]
  | none => [0,0,0]

@[coder_level 3] def observe (c : Cut) :=
  let s := run request Witness.start (frames c)
  let word := trace request Witness.start (frames c)
  let success := word.any committed
  let chain := Steering.run (s.notes ++ if success then [.next] else [])
  let sent := (Steering.consumed chain success).length
  let restored := (Steering.returned chain success).length
  let continuations := if success then chain.prior else []
  let rs := word.filterMap retired ++ continuations.map fun _ => last
  let b := (rs.map Receipt.call).foldl Accounting.record {}
  let attempts := word.countP retry
  [restored,attempts,1+attempts,success.toNat,1+sent,sent,if success then rs.length else 0,
    1+continuations.length,rs.length,b.calls,b.calls,b.input,b.cached,b.output,b.cost/1000,b.extra/1000]
    ++ slots rs 0 ++ slots rs 1

@[coder_level 3] theorem disconnect :
    let paid := trace request Witness.start (frames .dropped)
    let empty := trace request Witness.start (frames .delta)
    paid.filterMap mark = [.take first,.retire .disconnect first] ∧
    empty.filterMap mark = [.retry] ∧
    (observe .dropped).take 1 = (observe .delta).take 1 ∧
    (observe .dropped).drop 16 = [1,1,20000,0,0,0] ∧
    (observe .delta).drop 16 = [0,0,0,0,0,0] := ⟨rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem accepted :
    (trace request Witness.start (frames .released)).filterMap mark = [.take first,.retire .handoff first] ∧
    (observe .released).take 4 = [0,0,1,1] ∧
    (observe .released).drop 16 = [1,1,20000,1,2,30000] := ⟨rfl,rfl,rfl⟩
end Coder.System.HeldReplay

open Coder.System.HeldReplay in
@[coder_level 4] def Coder.socketHeld := [Cut.delta,.released,.dropped].map observe
