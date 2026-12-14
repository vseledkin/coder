/- One tool slot in a saved turn. Only the process that reserved the
   slot can launch it. Recovery of the placeholder reports interruption. -/
namespace Coder.Journal

inductive Slot | fresh | pending | launched | saved | interrupted
  deriving DecidableEq

inductive Event | reserve | launch | record | resume (grant : Bool)

structure State where
  slot : Slot := .fresh
  permission : Bool
  executions : Nat := 0

def step (s : State) : Event → State
  | .reserve => if s.slot = .fresh then {s with slot := .pending} else s
  | .launch =>
    if s.slot = .pending ∧ s.permission then
      {s with slot := .launched, executions := s.executions + 1}
    else s
  | .record => if s.slot = .launched then {s with slot := .saved} else s
  | .resume grant =>
    let slot := if s.slot = .pending ∨ s.slot = .launched then .interrupted else s.slot
    {s with slot, permission := grant}

def Valid (s : State) : Prop :=
  s.executions ≤ 1 ∧ (s.slot = .fresh ∨ s.slot = .pending → s.executions = 0)

theorem preserves (s : State) (e : Event) (h : Valid s) : Valid (step s e) := by
  cases e <;> simp [step, Valid] <;> unfold Valid at h <;> grind

theorem at_most_once (grant : Bool) (events : List Event) :
    (events.foldl step {permission := grant}).executions ≤ 1 := by
  suffices ∀ s, Valid s → Valid (events.foldl step s) from
    (this {permission := grant} (by simp [Valid])).1
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun s h => ih _ (preserves s e h)

theorem permission_on_resume (s : State) (grant : Bool) :
    (step s (.resume grant)).permission = grant := rfl

theorem no_replay (s : State) (h : s.slot = .pending ∨ s.slot = .launched)
    (grant : Bool) (events : List Event) :
    (events.foldl step (step s (.resume grant))).executions = s.executions := by
  suffices ∀ t, t.slot = .interrupted → (events.foldl step t).executions = t.executions from
    this (step s (.resume grant)) (by simp [step, h])
  induction events with
  | nil => intros; rfl
  | cons e es ih =>
    intro t ht
    rw [List.foldl_cons, ih _ (by cases e <;> simp [step, ht])]
    cases e <;> simp [step, ht]

end Coder.Journal
