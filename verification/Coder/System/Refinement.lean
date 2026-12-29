import Coder.System.Composition

/-! Forward simulation with observable effects. Unlike a component projection,
a refinement cannot hide a step with a nonempty observation. The observation
alphabet must include attempts and failures, not just successful commits. -/
namespace Coder.System

variable {S E T F U G O : Type}

/-- A finite execution with exactly the observed sequence, including repetitions. -/
@[coder_level 2] inductive Execution (m : Machine S E) (observe : E → List O) : S → List O → S → Prop
  | nil {s} : Execution m observe s [] s
  | cons {s e t xs u} : m.step s e t → Execution m observe t xs u →
      Execution m observe s (observe e ++ xs) u

@[coder_level 1] theorem Execution.reachable {m : Machine S E} {obs : E → List O}
    {s xs t} (run : Execution m obs s xs t) (start : Reachable m s) : Reachable m t := by
  induction run with
  | nil => exact start
  | cons hit _ ih => exact ih (.next start hit)

/-- Step correspondence need only hold on reachable concrete inputs. The
concrete permission test may differ from the abstract one; it must follow
from it at the original dispatch state, including for silent internal work. -/
structure Refinement (p : Machine S E) (q : Machine T F)
    (emit : E → List O) (observe : F → List O) where
  state : S → T
  event : E → Option F
  start : ∀ s, p.init s → q.init (state s)
  simulate : ∀ s e t, Reachable p s → p.step s e t →
    match event e with
    | none => state t = state s ∧ emit e = [] ∧ p.permitted s e
    | some f => q.step (state s) f (state t) ∧ emit e = observe f ∧
        (q.permitted (state s) f → p.permitted s e)

namespace Refinement
variable {p : Machine S E} {q : Machine T F} {r : Machine U G}
    {emit : E → List O} {observe : F → List O} {out : G → List O}
    (a : Refinement p q emit observe)

include a in
theorem reachable {s} (h : Reachable p s) : Reachable q (a.state s) := by
  induction h with
  | start init => exact .start (a.start _ init)
  | @next x e y prefixRun step ih =>
    have sim := a.simulate _ _ _ prefixRun step
    cases he : a.event e with
    | none => simp only [he] at sim; rwa [sim.1]
    | some f => simp only [he] at sim; exact .next ih sim.1

include a in
theorem dispatch (safe : Safe q) {s e t} (h : Reachable p s) (step : p.step s e t) :
    p.permitted s e := by
  have reach := a.reachable h
  have sim := a.simulate _ _ _ h step
  cases he : a.event e with
  | none => simp only [he] at sim; exact sim.2.2
  | some f => simp only [he] at sim; exact sim.2.2 (safe.dispatch reach sim.1)

include a in
theorem visible {s e t} (h : Reachable p s) (step : p.step s e t) (effect : emit e ≠ []) :
    ∃ f, a.event e = some f ∧ q.step (a.state s) f (a.state t) ∧ emit e = observe f := by
  have sim := a.simulate _ _ _ h step
  cases he : a.event e with
  | none => simp only [he] at sim; exact False.elim (effect sim.2.1)
  | some f => simp only [he] at sim; exact ⟨f,rfl,sim.1,sim.2.1⟩

include a in
theorem trace {s xs t} (h : Reachable p s) (run : Execution p emit s xs t) :
    Execution q observe (a.state s) xs (a.state t) := by
  induction run with
  | nil => exact .nil
  | @cons x e y xs z step _ ih =>
    have sim := a.simulate _ _ _ h step
    have tail := ih (.next h step)
    cases he : a.event e with
    | none => simp only [he] at sim; rw [sim.2.1,List.nil_append,← sim.1]; exact tail
    | some f => simp only [he] at sim; rw [sim.2.1]; exact .cons sim.1 tail

def compose (b : Refinement q r observe out) : Refinement p r emit out where
  state := b.state ∘ a.state
  event := fun e => (a.event e).bind b.event
  start := fun _ h => b.start _ (a.start _ h)
  simulate := by
    intro s e t reach step
    -- Simulation through the middle machine needs its own reachable prefix.
    have sim := a.simulate s e t reach step
    cases he : a.event e with
    | none =>
      simp only [he] at sim
      exact ⟨congrArg b.state sim.1,sim.2⟩
    | some f =>
      simp only [he] at sim
      have sub := b.simulate _ _ _ (a.reachable reach) sim.1
      simp only [Option.bind]
      cases hf : b.event f with
      | none => simp only [hf] at sub; exact ⟨sub.1,sim.2.1.trans sub.2.1,sim.2.2 sub.2.2⟩
      | some g => simp only [hf] at sub; exact ⟨sub.1,sim.2.1.trans sub.2.1,sim.2.2 ∘ sub.2.2⟩

end Refinement
end Coder.System
