import Coder.System.Levels
/- Secure Responses in an interactive session, with retries disabled.
   A rejection here is a transport error eligible for fallback. -/
namespace Coder.Transport

@[coder_level 0] inductive Backend | ring | aws
  deriving DecidableEq

@[coder_level 0] inductive Phase | ready | socket | http | crashed | closed
  deriving DecidableEq

@[coder_level 0] inductive Event | submit | reject | answer | quit
  deriving DecidableEq

@[coder_level 1] structure Session where
  backend : Option Backend
  live : Bool
  phase : Phase := .ready
  attempts : Nat := 0

-- With both backends linked rustls cannot infer a unique default.
@[coder_level 1] def start (prior : Option Backend) (live : Bool) : Session :=
  { backend := prior <|> some .ring, live }

@[coder_level 1] def dial (s : Session) (via : Phase) : Session :=
  match s.backend with
  | none => { s with phase := .crashed }
  | some _ => { s with phase := via, attempts := s.attempts + 1 }

@[coder_level 1] def step (s : Session) (e : Event) : Session :=
  match s.phase, e with
  | .ready, .submit => dial s (if s.live then .socket else .http)
  | .socket, .reject => dial { s with live := false } .http
  | .http, .reject | .socket, .answer | .http, .answer => { s with phase := .ready }
  | .ready, .quit => { s with phase := .closed }
  | _, _ => s

@[coder_invariant, coder_level 2] def Safe (s : Session) : Prop := s.backend ≠ none ∧ s.phase ≠ .crashed

theorem step_safe (s : Session) (e : Event) (h : Safe s) : Safe (step s e) := by
  obtain ⟨b, l, p, n⟩ := s
  cases b <;> cases p <;> cases e <;> simp_all [Safe, step, dial] <;> split <;> simp

theorem history_safe (prior : Option Backend) (live : Bool) (events : List Event) :
    Safe (events.foldl step (start prior live)) := by
  have init : Safe (start prior live) := by cases prior <;> simp [Safe, start]
  generalize start prior live = s at *
  induction events generalizing s with
  | nil => exact init
  | cons e es ih => exact ih _ (step_safe s e init)

theorem no_reupgrade (s : Session) (h : s.live = false) (events : List Event) :
    (events.foldl step s).live = false := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih (step s e)
    unfold step
    split <;> simp [dial, h] <;> split <;> simp

def failed (prior : Option Backend) :=
  [Event.submit, .reject, .reject].foldl step (start prior true)

theorem recover (prior : Option Backend) :
    (failed prior).phase = .ready ∧ (failed prior).attempts = 2 ∧
    (step (failed prior) .submit).phase = .http := by
  cases prior <;> simp [failed, start, step, dial]

-- Removing installation admits the observed first-prompt crash.
example : (step {backend := none, live := true} .submit).phase = .crashed := rfl

end Coder.Transport
