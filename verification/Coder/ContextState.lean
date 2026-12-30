import Coder.System.Levels
import Coder.MarkedContext

/-! Histories form the free monoid on events. Viewed as a one-object category
(composition in execution order), its actions on histories and memory states
are functors to types. A summary that respects each event gives a natural
transformation between them. No claim about arbitrary LLM responses. -/
namespace Coder.ContextState

@[coder_level 1] structure Summary (E S : Type) where
  encode : List E → S
  step : S → E → S
  square : ∀ h e, encode (h ++ [e]) = step (encode h) e

variable {E S : Type}

-- The commuting square for generators extends to all morphisms.
@[coder_level 1] theorem natural (a : Summary E S) (h future : List E) :
    a.encode (h ++ future) = future.foldl a.step (a.encode h) := by
  induction future generalizing h with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ← a.square, ← ih, List.append_assoc, List.singleton_append]

@[coder_level 1] def Equivalent (observe : List E → Bool) (h k : List E) :=
  ∀ future, observe (h ++ future) = observe (k ++ future)

-- A readout needs to factor through the summary; compositionality alone
-- would also admit the useless summary that forgets everything.
@[coder_level 1] theorem sufficient (a : Summary E S) (read : S → Bool) (observe : List E → Bool)
    (correct : ∀ h, observe h = read (a.encode h)) (h k : List E)
    (same : a.encode h = a.encode k) : Equivalent observe h k := by
  intro future
  rw [correct, correct (k ++ future), natural, natural, same]

-- Appending accepted notes is compositional, not necessarily sufficient.
open MarkedContext in
@[coder_level 1] def notes (m : Meter) : Summary Exchange (List Entry) where
  encode := project m
  step old e := old ++ [retain m e]
  square h e := by simp [project]

/- Railway analogy: a red light does not say whether the track is occupied
or the route is unlocked. In this toy coding gate, track-clear and route-locked
correspond to a passing test and a review for the current revision. These
are host observations, not model assertions or real release permissions. -/
namespace Gate

@[coder_level 0] inductive Event where
  | test (passed : Bool)
  | review (approved : Bool)
  | edit
  | other

@[ext, coder_level 1] structure State where
  tested : Bool := false
  reviewed : Bool := false
  deriving DecidableEq

@[coder_level 1] def update (s : State) : Event → State
  | .test b => {s with tested := b}
  | .review b => {s with reviewed := b}
  | .edit => {}
  | .other => s

@[coder_level 1] def memory : Summary Event State where
  encode h := h.foldl update {}
  step := update
  square h e := by simp [List.foldl_append]

@[coder_level 0] def ready (s : State) := s.tested && s.reviewed
@[coder_level 1] def signal (h : List Event) := ready (memory.encode h)

-- A positive review probes the test bit, and a passing test probes the
-- review bit. No two distinct states can be merged by a sufficient summary.
@[coder_level 1] theorem minimal (h k : List Event) :
    Equivalent signal h k ↔ memory.encode h = memory.encode k := by
  constructor
  · intro eq
    have t := eq [.review true]
    have r := eq [.test true]
    simp only [signal, memory.square, ready] at t r
    simp [memory, update] at t r
    exact State.ext t r
  · exact sufficient memory ready signal (fun _ => rfl) h k

@[coder_level 1] theorem red_is_insufficient :
    signal [.test true] = signal [.review true] ∧
    signal [.test true, .review true] ≠ signal [.review true, .review true] ∧
    signal [.test true, .review true, .edit] = false := by decide

-- Same accepted model note, different host facts. The projection cannot
-- recover a distinction the model failed to mark, even if it saves tokens.
open MarkedContext in
@[coder_level 3] theorem note_collision (m : Meter) (test review : Exchange) (text : String)
    (ht : retain m test = .note text) (hr : retain m review = .note text)
    (label : Exchange → Event) (t : label test = .test true) (r : label review = .review true) :
    (notes m).encode [test] = (notes m).encode [review] ∧
    ¬ Equivalent signal [label test] [label review] := by
  constructor
  · simp [notes, project, ht, hr]
  · rw [t, r]
    exact fun eq => red_is_insufficient.2.1 (eq [.review true])

end Gate
end Coder.ContextState
