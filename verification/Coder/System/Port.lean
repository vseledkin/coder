import Coder.System.Refinement

/-! One external operation in flight. The result lives first at the
producer. Enqueuing preserves that evidence until the receiver consumes
it; a proposal with the right key but different payload must not retire it.
The queue is a specification cut, not necessarily an OS message channel. -/
namespace Coder.System.Port
variable {K R : Type}

@[coder_level 1] inductive Phase (R : Type) where
  | issued | working | answered (result : R)

@[coder_level 1] structure State (K R : Type) where
  slot : Option (K × Phase R) := none
  queue : Option (K × R) := none
  issued : Nat := 0
  retired : Nat := 0

@[coder_level 1] inductive Event (K R : Type) where
  | issue (key : K)
  | launch (key : K)
  | produce (key : K) (result : R)
  | enqueue (key : K) (result : R)
  | consume (key : K) (result : R)
  | reject (key : K) (result : R)

@[coder_invariant, coder_level 1] def Valid (s : State K R) : Prop :=
  s.issued = s.retired + s.slot.isSome.toNat ∧
  ∀ k r, s.queue = some (k,r) → s.slot = some (k,.answered r)

-- A rejected proposal is not an attempted external effect.
@[coder_level 1] def Allowed (s : State K R) : Event K R → Prop
  | .issue _ => s.slot = none ∧ s.queue = none
  | .launch k => s.slot = some (k,.issued) ∧ s.queue = none
  | .produce k _ => s.slot = some (k,.working) ∧ s.queue = none
  | .enqueue k r => s.slot = some (k,.answered r) ∧ s.queue = none
  | .consume k r => s.slot = some (k,.answered r) ∧ s.queue = some (k,r)
  | .reject k r => s.queue ≠ some (k,r)

@[coder_level 1] inductive Step : State K R → Event K R → State K R → Prop where
  | issue {s k} : s.slot = none → Step s (.issue k)
      {s with slot := some (k,.issued), issued := s.issued+1}
  | launch {s k} : s.slot = some (k,.issued) → Step s (.launch k) {s with slot := some (k,.working)}
  | produce {s k r} : s.slot = some (k,.working) → Step s (.produce k r)
      {s with slot := some (k,.answered r)}
  | enqueue {s k r} : s.slot = some (k,.answered r) → s.queue = none → Step s (.enqueue k r)
      {s with queue := some (k,r)}
  | consume {s k r} : s.queue = some (k,r) → Step s (.consume k r)
      {s with slot := none, queue := none, retired := s.retired+1}
  | reject {s k r} : s.queue ≠ some (k,r) → Step s (.reject k r) s

@[coder_level 1] def system (K R : Type) : Machine (State K R) (Event K R) :=
  ⟨(· = {}),Step,Valid,Allowed⟩

@[coder_level 2] theorem safe : Safe (system K R) := by
  constructor
  · rintro _ rfl; change Valid ({} : State K R); simp [Valid]
  intro s e t v h
  change Valid s at v
  have empty (early : ∀ k r, s.slot ≠ some (k,.answered r)) : s.queue = none := by
    cases eq : s.queue with
    | none => rfl
    | some p => exact (early _ _ (v.2 p.1 p.2 eq)).elim
  change Step s e t at h
  change Allowed s e ∧ Valid t
  cases h with
  | issue eq | launch eq | produce eq =>
    have no := empty (by simp [eq])
    have count := v.1
    simp [Valid,Allowed,eq,no] at count ⊢
    omega
  | enqueue eq no => simp [Valid,Allowed,eq,no,v.1]
  | consume eq =>
    have matchKey := v.2 _ _ eq
    simp [Valid,Allowed,eq,matchKey,v.1]
  | reject bad => exact ⟨bad,v⟩

end Coder.System.Port
