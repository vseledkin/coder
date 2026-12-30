import Coder.System.EditorCycle
import Coder.Pricing

/-! A registered ACP chat, serialized at worker boundaries. Wire entries are
answered POSTs. Their charges are supplied by the provider, not by the
unpriced editor fixture. The last answer may still own a pending tool batch. -/
namespace Coder.System.EditorPayment
open SigilEditor (Trace engine route)
open SigilEditorRenewal EditorConnection

@[coder_level 1] structure State where
  log : Trace := {}
  booked : List Session.Receipt := []
  debt : Option Session.Receipt := none

@[coder_level 2] def meter (rs : List Session.Receipt) :=
  (rs.map Session.Receipt.call).foldl Accounting.record {}

@[coder_invariant, coder_level 3] def Balanced (s : State) : Prop :=
  s.log.usage = meter s.booked ∧ s.log.wire.length = s.booked.length + s.debt.toList.length

@[coder_level 2] def settle (s : State) : State :=
  match s.debt with
  | none => s
  | some r => {log := {s.log with usage := Accounting.record s.log.usage r.call},
               booked := s.booked ++ [r]}

@[coder_level 3] theorem payment {s : State} (ok : Balanced s) :
    Balanced (settle s) ∧ (settle s).debt = none ∧ settle (settle s) = settle s ∧
    (settle s).booked = s.booked ++ s.debt.toList ∧ (settle s).log.wire = s.log.wire ∧
    (settle s).log.chat = s.log.chat := by
  obtain ⟨bill,len⟩ := ok
  cases e : s.debt <;> simp [Balanced,settle,e,bill,len,meter]

-- Only for a reaped worker: use the same connection guard and the same
-- protected meter. It is not a one-job-per-POST projection.
@[coder_level 2] def admission (s : State) (limit : Option Nat) (id : Nat) :=
  guard (n := 1) limit (fun _ => {bill := s.log.usage}) 0 ⟨id,id⟩

@[coder_level 3] theorem admissible (s : State) (limit : Option Nat) (id : Nat) :
    admission s limit id = .start ↔ ∀ n ∈ limit, ∃ v ∈ Accounting.publish s.log.usage.priced
      (s.log.usage.cost + s.log.usage.extra), v < n := by
  simp [admission,start_iff,EditorSlot.occupied,EditorSlot.spent]

-- The successful publication boundary, before strict submission. A later
-- local rejection cannot rewind a marker already published by the host.
@[coder_level 2] def publish (l : Lease) (s : State) : State :=
  let c : SigilEditor.Connection := ⟨l.peer,true,0,false,rotations s.log + 1⟩
  {s with log := {s.log with chat := {s.log.chat with live := some c}}}

@[coder_level 3] def prepare (l : Lease) (s : State) (cap : Option Nat) (id : Nat)
    (a : Samples) : Option State :=
  if s.debt.isSome || s.log.chat.pending.isSome then none
  else if check l.request (atGeneration l (rotations s.log)) a.prior ≠ .workspace then none
  else if admission s cap id ≠ .start then none
  else if dropped l s.log then
    if authority l s.log a = .workspace then some (publish l s) else none
  else if (broker l s.log).isSome then some s else none

@[coder_level 3] theorem authorized {l : Lease} {s u : State} {cap : Option Nat}
    {id : Nat} {a : Samples} (hit : prepare l s cap id a = some u) :
    s.debt = none ∧ s.log.chat.pending = none ∧ admission s cap id = .start ∧
    SigilEditorGuard.select l.request = .workspace ∧ a.prior = some (atGeneration l (rotations s.log)) ∧
    ((dropped l s.log ∧ a = exactSamples l s.log ∧ u = publish l s) ∨
     ((broker l s.log).isSome ∧ u = s)) := by
  simp only [prepare,ne_eq,ite_not,checked,permit] at hit
  split at hit
  · contradiction
  rename_i idle
  simp at idle
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  split at hit
  · split at hit <;> try contradiction
    grind
  · split at hit <;> try contradiction
    grind

@[coder_level 3] theorem ownership {l : Lease} {s u : State} {cap : Option Nat}
    {id : Nat} {a : Samples} (ok : Balanced s) (hit : prepare l s cap id a = some u) :
    Balanced u ∧ u.debt = none ∧ u.booked = s.booked ∧ u.log.usage = s.log.usage ∧
    u.log.wire = s.log.wire ∧ u.log.chat.saved = s.log.chat.saved ∧
    broker l u.log = some (atGeneration l (rotations u.log)) ∧
    rotations u.log = rotations s.log + (dropped l s.log).toNat := by
  obtain ⟨paid,_,_,_,_,cases⟩ := authorized hit
  rcases cases with ⟨drop,_,rfl⟩ | ⟨live,rfl⟩
  · obtain ⟨tools,owned,_⟩ := (drop_iff _ _).mp drop
    exact ⟨ok,paid,rfl,rfl,rfl,rfl,by simp [broker,bound,publish,tools,owned],
      by simp [drop,publish,rotations]⟩
  · have off : dropped l u.log = false := by
      apply Bool.eq_false_iff.mpr
      intro h; simp [absent h] at live
    simp [broker] at live
    exact ⟨ok,paid,rfl,rfl,rfl,rfl,by simp [broker,live],by simp [off]⟩

end Coder.System.EditorPayment
