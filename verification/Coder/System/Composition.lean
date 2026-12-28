import Coder.System.Levels

/-! A component step may rely on its environment, but a parent must
establish that precondition. Local safety does not imply compatibility. -/
namespace Coder.System

@[coder_level 1] structure Machine (State Event : Type) where
  init : State → Prop
  step : State → Event → State → Prop
  valid : State → Prop
  permitted : State → Event → Prop

variable {S E T F U G : Type}

@[coder_level 2] inductive Reachable (m : Machine S E) : S → Prop
  | start {s} : m.init s → Reachable m s
  | next {s e t} : Reachable m s → m.step s e t → Reachable m t

@[coder_level 2] structure Safe (m : Machine S E) : Prop where
  initial : ∀ s, m.init s → m.valid s
  transition : ∀ s e t, m.valid s → m.step s e t → m.permitted s e ∧ m.valid t

@[coder_level 2] theorem Safe.reachable {m : Machine S E} (safe : Safe m) {s} (h : Reachable m s) : m.valid s := by
  induction h with
  | start init => exact safe.initial _ init
  | next _ step ih => exact (safe.transition _ _ _ ih step).2

@[coder_level 2] theorem Safe.dispatch {m : Machine S E} (safe : Safe m) {s e t}
    (h : Reachable m s) (step : m.step s e t) : m.permitted s e :=
  (safe.transition _ _ _ (safe.reachable h) step).1

/-- A refinement may hide an internal event only when the projection stutters. -/
structure Projection (parent : Machine S E) (child : Machine T F) where
  state : S → T
  event : E → Option F
  start : ∀ s, parent.init s → child.init (state s)
  simulate : ∀ s e t, parent.step s e t →
    match event e with
    | none => state t = state s
    | some f => child.step (state s) f (state t)

variable {p : Machine S E} {q : Machine T F} {r : Machine U G}

def Projection.compose (a : Projection p q) (b : Projection q r) : Projection p r where
  state := b.state ∘ a.state
  event := fun e => (a.event e).bind b.event
  start := fun s h => b.start _ (a.start s h)
  simulate := by
    intro s e t step
    have h := a.simulate _ _ _ step
    cases he : a.event e with
    | none => simp [he] at h ⊢; rw [h]
    | some f => simp [he] at h ⊢; exact b.simulate _ _ _ h

theorem Projection.reachable (a : Projection p q) {s} (h : Reachable p s) :
    Reachable q (a.state s) := by
  induction h with
  | start init => exact .start (a.start _ init)
  | @next x e y _ step ih =>
    have sim := a.simulate _ _ _ step
    cases he : a.event e with
    | none => simp [he] at sim; rwa [sim]
    | some f => simp [he] at sim; exact .next ih sim

/-- Separate local guarantees from the parent's relational invariant.
Every parent effect must be justified even if a projection hides it. -/
theorem combine (a : Projection p q) (b : Projection p r) (qa : Safe q) (rb : Safe r)
    (join : S → Prop)
    (valid : ∀ s, p.valid s ↔ q.valid (a.state s) ∧ r.valid (b.state s) ∧ join s)
    (init : ∀ s, p.init s → join s)
    (bridge : ∀ s e t, p.valid s → p.step s e t → p.permitted s e ∧ join t) : Safe p := by
  constructor
  · intro s h
    exact (valid s).mpr ⟨qa.initial _ (a.start s h), rb.initial _ (b.start s h), init s h⟩
  · intro s e t hs h
    have preserve {X Y : Type} {m : Machine X Y} (v : Projection p m) (ok : Safe m)
        (before : m.valid (v.state s)) : m.valid (v.state t) := by
      have sim := v.simulate _ _ _ h
      cases he : v.event e with
      | none => simp [he] at sim; rwa [sim]
      | some f => simp [he] at sim; exact (ok.transition _ _ _ before sim).2
    obtain ⟨left, right, _⟩ := (valid s).mp hs
    obtain ⟨permit, joined⟩ := bridge _ _ _ hs h
    exact ⟨permit, (valid t).mpr ⟨preserve a qa left, preserve b rb right, joined⟩⟩

end Coder.System
