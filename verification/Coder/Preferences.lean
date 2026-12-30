import Coder.System.Levels
/- Same-protocol resumes with valid options. Both settings are opaque IDs.
   A model that requires fitting a different effort is handled by Effort. -/
namespace Coder.Preferences

@[coder_level 0] structure Settings where
  model : Nat
  effort : Nat
  deriving DecidableEq

@[coder_level 0] structure Flags where
  model : Option Nat := none
  effort : Option Nat := none

structure State where
  saved : Settings
  flags : Flags := {}
  messages : Nat := 0

def active (s : State) : Settings :=
  ⟨s.flags.model.getD s.saved.model, s.flags.effort.getD s.saved.effort⟩

inductive Event
  | resume (flags : Flags)
  | submit
  | refresh (stored : Settings)
  | chooseModel (model : Nat)
  | chooseEffort (effort : Nat)

def step (s : State) : Event → State
  | .resume f => {s with flags := f}
  | .submit => {s with messages := s.messages + 1}
  | .refresh v => {s with saved := v}
  | .chooseModel m => {s with saved.model := m, flags.model := none}
  | .chooseEffort e => {s with saved.effort := e, flags.effort := none}

-- A disk observer sees explicit selections and other writers' updates.
-- It cannot observe process-local flags or the number of submissions.
def persist (d : Settings) : Event → Settings
  | .resume _ | .submit => d
  | .refresh v => v
  | .chooseModel m => {d with model := m}
  | .chooseEffort e => {d with effort := e}

@[coder_level 2] theorem projection (s : State) (events : List Event) :
    (events.foldl step s).saved = events.foldl persist s.saved := by
  induction events generalizing s with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.foldl_cons, ih]
    cases event <;> rfl

@[coder_level 2] theorem reopen (s : State) (events : List Event) :
    active (step (events.foldl step s) (.resume {})) =
      events.foldl persist s.saved := by
  rw [← projection]
  rfl

theorem override_survives_refresh (s : State) (other : Settings) (m e : Nat) :
    active (step (step s (.resume ⟨some m, some e⟩)) (.refresh other)) = ⟨m, e⟩ := rfl

theorem choices_independent (s : State) (m e : Nat) :
    active (step s (.chooseModel m)) = {active s with model := m} ∧
    active (step s (.chooseEffort e)) = {active s with effort := e} ∧
    (step s (.chooseModel m)).saved.effort = s.saved.effort ∧
    (step s (.chooseEffort e)).saved.model = s.saved.model := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Coder.Preferences
