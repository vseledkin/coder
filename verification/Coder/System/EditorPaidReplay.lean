import Coder.System.EditorDispatch

/-! One cancellation and a clean or malformed local submission under two
caps. Publication and use are observable independently of POST traffic. -/
namespace Coder.System.EditorPaidReplay
open EditorPayment SigilEditorRenewal

@[coder_level 1] def lease : Lease := ⟨SigilEditorGuard.registered,7,⟨⟨11,12,13,14⟩,15,16⟩⟩

@[coder_level 2] def receipt (n : Nat) : Session.Receipt :=
  let r := EditorCycle.decoded n
  let c := Pricing.call r.counts 2 [] (some 15625)
  {r with charge := c.charge,quote := some c.quote}

@[coder_level 2] def ask (mode : SigilHosts.Mode) (s : State) (cap : Option Nat) (id : Nat)
    (action : SigilEditor.Action) :=
  receive lease mode s cap id action (receipt s.log.usage.calls)

@[coder_level 2] def opened : State :=
  {log := {chat := SigilEditor.acquire {} lease.peer (some lease.original.active)}}

@[coder_level 3] def ready (s : State) (cap : Option Nat) (id : Nat) :=
  prepare lease s cap id (exactSamples lease s.log)

@[coder_level 3] def cue (mode : SigilHosts.Mode) (cap : Option Nat) : Option State := do
  let base ← ready opened cap 3
  let live ← ask mode base cap 3 (.launch 3 .counter)
  hold live

@[coder_level 3] def prompt (mode : SigilHosts.Mode) (s : State) (cap : Option Nat)
    (id : Nat) (wrong : Bool) : Option (Nat × State) := do
  match ready s cap id with
  | none => if admission s cap id = .reached then some (1,s) else none
  | some u =>
    if wrong then some (2,u) else do
      let a ← ask mode u cap id (.launch id .counter)
      let b ← ask mode (settle a) cap id (.complete id)
      return (0,settle b)

@[coder_level 4] def row (graph : Bool) (limit : Nat) (wrong : Bool) : Option (List Nat) := do
  let cap := some (limit * 1000)
  let mode := if graph then SigilHosts.Mode.graph else .native
  let live ← cue mode cap
  let s := interrupt lease live
  let (code,t) ← prompt mode s cap 4 wrong
  let (value,after) := probe lease t
  let (second,u) ← if code = 2 then prompt mode after cap 5 false else some (code,after)
  let next := if code = 0 then ordinal t else if second = 0 then ordinal u else 0
  let (last,v) ← prompt mode u cap 6 false
  let unchanged := last == 1 && broker lease v.log == broker lease u.log &&
    rotations v.log == rotations u.log && v.log.wire.length == u.log.wire.length &&
    v.log.usage.cost == u.log.usage.cost && v.log.usage.calls == u.log.usage.calls
  return [graph.toNat,limit,wrong.toNat,ordinal live,
    (live.debt.isSome && live.log.chat.pending.isSome).toNat,(dropped lease s.log).toNat,
    (socket lease s).toNat,s.log.usage.cost / 1000,code,(rotations t.log != rotations s.log).toNat,
    (socket lease t).toNat,t.log.wire.length - s.log.wire.length,t.booked.length - s.booked.length,
    value,next,unchanged.toNat]

end Coder.System.EditorPaidReplay

open Coder.System.EditorPaidReplay in
@[coder_level 4] def Coder.editorRenewal := [false,true].flatMap fun g =>
  [15625,46875].flatMap fun limit => [false,true].map fun bad => (row g limit bad).getD []
