import Coder.System.RecallTrail

/-! Two launches of one native task. Input identities are one-based positions
in the current history; zero denotes an inserted note. The model has no
local tariff. Quotes arrive in micro-USD; the ledger uses nano-USD. -/
namespace Coder.System.HybridReplay
open RecallWindow

@[coder_level 0] def reading (i reads o : Nat) (usd : Option Nat) : Session.Receipt :=
  let counts := some (Pricing.Counts.mk i reads 1 0)
  let price := Pricing.call counts o [] usd
  ⟨counts,some o,price.charge,.progress,some price.quote,true⟩

@[coder_level 0] def seed := reading 48 0 520 (some 10000)
@[coder_level 0] def marker := reading 320 16 4 (some 20000)
@[coder_level 0] def earlier := post ⟨{},[]⟩ seed

-- The short note costs less than the removed reply. The window has
-- headroom for the whole history; the provider can still reject it.
@[coder_level 0] def entries := ContextPolicies.step .hybrid [] ⟨48,520,some 12,true⟩
@[coder_level 0] def request := openWindow earlier [1,2,3] 4 marker false true entries
@[coder_level 0] def room : Gate := ⟨none,5,true,some 16000,800⟩
@[coder_level 0] def packet (ids : List Nat) (invitation : Bool) := [ids.length] ++ ids ++ [invitation.toNat]

@[coder_level 0] def projection (e : ContextPolicies.Entry) :=
  (if e.user then [1] else []) ++ (if e.memory then [0] else [2])

@[coder_level 4] def row : List Nat := Id.run do
  let some pending := request | return []
  let sent := step pending (.prepare room)
  let some ids := sent.wire | return []
  let stopped := step sent .bareOverflow
  let book := stopped.book
  let l := book.ledger
  let journal := book.journal
  let writes := (journal.map fun x => (x.2.sample.map (·.written)).getD 0).sum
  let projected := entries.flatMap projection ++ [3]
  let submissions := [[1],projected,ids]
  let accepted := (entries.filter (·.memory)).length
  let mode := routing sent ⟨.projected,false,false,true⟩
  let summary := (SigilCompaction.eligible mode .overflow).toNat
  let declined := decide (stopped.phase = .remoteFull)
  let replay := sent.wire.isSome
  let pinned := decide (mode.mode = .checkpoint)
  return [submissions.length + summary,summary,submissions.length,journal.length,l.calls,l.calls,summary] ++
    journal.map Prod.fst ++ [l.input,l.cached,writes,l.output] ++
    (journal.map fun x => x.2.call.quote / 1000) ++ [l.cost / 1000] ++
    packet [1] true ++ packet projected true ++ packet ids (!replay) ++
    [replay.toNat,0,entries.length,accepted,replay.toNat,earlier.ledger.calls,
     summary,summary,0,0,stopped.source.length,(stopped.source == sent.source).toNat,
     declined.toNat,(pinned && declined).toNat,declined.toNat]

@[coder_level 3] theorem boundaries : ∃ s, request = some s ∧
    (step s (.prepare {room with cap := some 30000000})).phase = .refused ∧
    (step s (.prepare {room with cap := some 30000001})).wire = some [1,2,3,4] ∧
    (step s (.prepare {room with size := 16001})).phase = .localFull ∧
    (step s (.prepare {room with size := 16000})).phase = .waiting ∧
    (step s (.prepare {room with turns := 0})).wire = none ∧
    (step s (.prepare {room with live := false})).wire = none ∧
    (step (step s (.prepare room)) (.report seed false)).book.ledger.calls = 3 ∧
    (step (step s (.prepare room)) .bareOverflow).book.ledger.calls = 2 := by
  exact ⟨⟨post earlier marker,[1,2,3,4],.pending,none⟩,rfl,by decide⟩

@[coder_level 3] theorem unknown_blocked (limit : Nat) :
    let book := post earlier (reading 320 16 4 none)
    allowed book {room with cap := some limit} = false ∧ allowed book room := by
  exact ⟨rfl,rfl⟩
end Coder.System.HybridReplay

@[coder_level 4] def Coder.hybridOverflow := [Coder.System.HybridReplay.row]
