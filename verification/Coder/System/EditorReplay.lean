import Coder.System.EditorBarrier
import Coder.Pricing

/-! A finite, successful tool-free worker profile. Each submitted prompt
reaches one held POST and each released answer has one text update. Prices
are supplied by the peer for a model with no local tariff. -/
namespace Coder.System.EditorReplay
open EditorSlot EditorConnection

@[coder_level 0] def cap : Option Nat := some 20000000
@[coder_level 0] def counts (i : Fin 2) : Pricing.Counts :=
  if i = 0 then ⟨100,80,5,2⟩ else ⟨40,0,0,0⟩

@[coder_level 2] def receipt (i : Fin 2) : Session.Receipt :=
  let output := if i = 0 then 7 else 2
  let quote := if i = 0 then 20000 else 10000
  let c := Pricing.call (some (counts i)) output [] (some quote)
  ⟨some (counts i),some output,c.charge,.progress,some c.quote,true⟩

@[coder_level 2] def submit (i : Fin 2) (id tag : Nat) : Input 2 := ⟨i,.prompt ⟨id,tag⟩⟩
@[coder_level 2] def book (i : Fin 2) : Input 2 := ⟨i,.debit i.val 0 (receipt i)⟩
@[coder_level 2] def finish (i : Fin 2) : Input 2 := ⟨i,.release i.val 0⟩

@[coder_level 2] def schedule : List (Input 2) :=
  [submit 0 4 2,submit 0 4 0,submit 0 5 1,book 0,finish 0,
    submit 0 6 3,submit 1 7 4,book 1,finish 1]

@[coder_level 3] def play (xs : List (Input 2)) : Pool 2 :=
  xs.foldl (EditorConnection.next cap) (fun _ => {})

@[coder_level 2] def response (s : Pool 2) (e : Input 2) (v : Verdict) : Option (Request × Nat) :=
  match e.op,v with
  | .prompt _,.prompt .start => none
  | .prompt r,.prompt .duplicate => some (r,32600)
  | .prompt r,.prompt .busy => some (r,32000)
  | .prompt r,.prompt _ => some (r,32603)
  | .release _ _,.released => (s e.target).job.map fun j => (j.request,0)
  | _,_ => none

@[coder_level 4] def row (graph : Bool) (t : Pool 2) (i : Fin 2) (r : Request) (err : Nat) :=
  let a := t i
  let started := a.accepted.length
  let done := a.completed.length
  let b := a.bill
  let both := (t 0).accepted ++ (t 1).accepted
  let leaked := both.filter fun x => [0,1,3].contains x.prompt
  [graph.toNat,r.prompt,i.val,r.rpc,if err = 32600 then 0 else r.rpc,err,(err == 0).toNat,
    (t 0).completed.length + (t 1).completed.length,both.length,started,started,started,
    a.calls.length,done,done,graph.toNat * done,started + done,b.calls,b.input,b.cached,
    (a.receipts.map fun x => (x.sample.map Pricing.Counts.written).getD 0).sum,b.output,b.cost / 1000,
    (a.calls.map Accounting.Call.quote).sum / 1000,(a.receipts.filter Session.Receipt.cacheMeasured).length,
    leaked.length]

@[coder_level 4] def observe (graph : Bool) (s : Pool 2) : List (Input 2) → List (List Nat)
  | [] => []
  | e :: es =>
    let (v,t) := process cap s e
    let out := response s e v
    out.toList.map (fun pair => row graph t e.target pair.1 pair.2) ++ observe graph t es

@[coder_level 4] theorem windows :
    let paid := play (schedule.take 4)
    let idle := play (schedule.take 5)
    let held := play (schedule.take 2)
    let b := submit 1 6 4
    let active := EditorConnection.next cap idle b
    guard cap held 1 ⟨4,0⟩ = .duplicate ∧ guard cap paid 0 ⟨5,1⟩ = .busy ∧
    spent (paid 0) = cap ∧ guard cap idle 0 ⟨5,1⟩ = .reached ∧
    guard cap idle 1 ⟨6,4⟩ = .start ∧ guard cap active 0 ⟨6,3⟩ = .duplicate ∧
    guard cap active 0 ⟨4,3⟩ = .reached ∧ opens cap (fun _ => {}) schedule = [0,0,1] ∧
    (play schedule 0).accepted = [⟨4,2⟩] ∧ (play schedule 1).accepted = [⟨7,4⟩] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.EditorReplay

open Coder.System.EditorReplay in
@[coder_level 4] def Coder.acpPriority := [false,true].flatMap fun g => observe g (fun _ => {}) schedule
