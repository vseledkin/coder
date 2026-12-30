import Coder.System.Basis

/-! A matching, as yet unpaid, interrupted tool checkpoint. Each schedule
changes the active settings while stopped. Quiet opens submit nothing. -/
namespace Coder.System.BasisReplay
open Basis

-- The selected rates are integral microdollars per token. No extended
-- writes here; the configured default for that tier is twice ordinary.
@[coder_level 0] def original : Tariff := ⟨"temporary","responses",[10,2,12,24,30],false,none,none,none⟩
@[coder_level 0] def current : Tariff := ⟨"local","responses",[20,5,27,54,40],false,none,none,none⟩

@[coder_level 0] def first (cache : Nat) : Usage :=
  { input := 10000, reads := if cache = 0 then some 5000 else if cache = 1 then some 0 else none,
    written := 1000, extended := 0, output := 1000 }

@[coder_level 0] def follow : Usage :=
  { input := 2000, reads := some 800, written := 200, extended := 0, output := 100 }

@[coder_level 1] def checkpoint (saved : Bool) (cache : Nat) : Pending :=
  let p := capture 1 ⟨1,10⟩ original (first cache)
  if saved then p else {p with basis := none}

@[coder_level 1] def initial (saved : Bool) (cache : Nat) : State :=
  {current, generation := 1, pending := some (checkpoint saved cache)}

@[coder_level 1] theorem ready (saved : Bool) (cache : Nat) :
    Ready (initial saved cache) (checkpoint saved cache) := by
  refine ⟨rfl,?_,?_,List.nodup_nil,by simp [ids,initial]⟩
  · cases saved <;> rfl
  · cases saved <;> simp [Usable,counts,Pricing.Valid,checkpoint,capture,first] <;>
      split <;> first | decide | split <;> decide

@[coder_level 0] def label (t : Tariff) : Nat :=
  if t.model = "temporary" then 1 else if t.model = "local" then 2 else 0

@[coder_level 1] def latest : Option Row → List Nat
  | none => List.replicate 8 0
  | some r =>
    let c := r.call
    [label r.tariff,label r.tariff,(receipt r.tariff r.usage).cacheMeasured.toNat,
      c.input,c.cached,r.usage.written,c.output,c.charge.getD 0 / 1000]

@[coder_level 1] structure View where
  ledger : State
  sessions : Nat := 1
  recoveries : Nat := 0
  posts : Nat := 1
  scope : Tariff := original

-- Open on a matching generation, with no outstanding journal repair.
-- Stage 3 also begins a new authorized turn but no response has arrived.
@[coder_level 2] def advance (v : View) (stage : Nat) : View :=
  let s := v.ledger
  if stage = 0 then v
  else if stage = 4 then
    {v with ledger := (pay s ⟨2,20⟩ follow).getD s}
  else
    let y := (reopen s .success).state
    {ledger := y, sessions := v.sessions + 1,
     recoveries := v.recoveries + s.pending.isSome.toNat,
     posts := v.posts + (stage == 3).toNat, scope := y.current}

@[coder_level 1] def snapshot (v : View) : List Nat :=
  let s := v.ledger
  let b := s.bill
  let writes := (s.paid.map fun r => r.usage.written).sum
  let unknown := (s.paid.map fun r =>
    if (receipt r.tariff r.usage).cacheMeasured then 0 else r.usage.input).sum
  [v.posts,s.pending.isSome.toNat,v.sessions,v.recoveries,v.posts,s.paid.length,
   (ids s).reverse.foldl (fun n id => n * 10 + id) 0,(last s).getD 0,0,label s.current,
   label v.scope,b.calls,b.calls,b.input,b.cached,writes,b.output,unknown,
   b.complete.toNat,b.priced.toNat,b.cost / 1000] ++ latest s.paid.head?

@[coder_level 4] def timeline (n : Nat) (saved : Bool) (cache : Nat) (early : Bool) :=
  let stages := if early then [0,1,2,3,4] else [0,3,4,1,2]
  let start : View := {ledger := initial saved cache}
  (stages.foldl (fun (acc : View × List (List Nat)) stage =>
    let v := advance acc.1 stage
    (v,acc.2 ++ [[n,saved.toNat,cache,early.toNat,stage] ++ snapshot v])) (start,[])).2

@[coder_level 4] def observations :=
  (List.range 6).flatMap (fun i => timeline i (decide (i < 3)) (i % 3) false) ++
    timeline 6 true 0 true ++ timeline 7 true 2 true

-- A successful recovery before admitting the next payment commutes with
-- any number of additional quiet opens on either side of the payment.
@[coder_level 2] theorem placement {s : State} {p : Pending} (valid : Ready s p)
    (before early late : List Fault) (stamp : Stamp) (u : Usage) :
    let y := run s (before ++ .success :: early)
    let z := done s p
    pay y stamp u = pay z stamp u ∧
    ∃ t, pay y stamp u = some t ∧ run t late = t ∧ t.bill.calls = s.bill.calls + 2 ∧
      t.paid = ⟨stamp,s.current,u⟩ :: expected s p :: s.paid := by
  rw [finish valid]
  exact ⟨rfl,post (done s p) ⟨stamp,s.current,u⟩,rfl,idle rfl _,rfl,rfl⟩

-- The visible rows must retain missing-read evidence, even though the
-- ordinary meter charges the same estimate as an observed cold cache.
@[coder_level 3] theorem witness :
    let firstOpen := fun saved cache => advance {ledger := initial saved cache} 3
    let resumed := fun saved cache => advance (firstOpen saved cache) 4
    let warm := resumed true 0
    let lost := resumed false 0
    let cold := resumed true 1
    let unknown := resumed true 2
    (pay (initial true 0) ⟨2,20⟩ follow).isNone ∧
    (firstOpen true 0).ledger.bill.cost = 92000000 ∧
    (firstOpen false 0).ledger.bill.cost = 172000000 ∧
    (firstOpen true 0).ledger.current = current ∧
    ids warm.ledger = [2,1] ∧ warm.ledger.bill.cost = 125400000 ∧
    lost.ledger.bill.cost = 205400000 ∧
    ProviderCache.total [request original (first 0),request current follow] = some 125400 ∧
    cold.ledger.bill.cost = unknown.ledger.bill.cost ∧
    ProviderCache.total [request original (first 1),request current follow] = some 165400 ∧
    ProviderCache.total [request original (first 2),request current follow] = none ∧
    (snapshot cold)[17]? = some 0 ∧ (snapshot unknown)[17]? = some 10000 := by
  intro firstOpen resumed warm lost cold unknown
  repeat' first | apply And.intro | decide

end Coder.System.BasisReplay

@[coder_level 4] def Coder.pendingBillingBasis := Coder.System.BasisReplay.observations
