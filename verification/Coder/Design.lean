import Coder.System.Levels
import Coder.Agent
import Coder.Journal
import Coder.Transport

/- Compose a single prompt from provider exchanges. Inputs describe the
   outcome after any fallback, before the next model step is scheduled. -/
namespace Coder.Design

@[coder_level 1] structure State where
  connection : Transport.Session
  turn : Agent.Turn := {}

@[coder_level 0] structure Exchange where
  rejectUpgrade : Bool
  reply : Option Agent.Reply

@[coder_level 1] def start (live : Bool) : State := { connection := Transport.start none live }

def step (limit : Nat) (allow : Bool) (s : State) (e : Exchange) : State :=
  if s.turn.status ≠ .running ∨ s.turn.calls ≥ limit then s else
  let first := Transport.step s.connection .submit
  let via := if first.phase = .socket ∧ (e.rejectUpgrade ∨ e.reply.isNone) then
               Transport.step first .reject
             else first
  match e.reply with
  | some r => ⟨Transport.step via .answer, Agent.step limit allow s.turn r⟩
  | none => ⟨Transport.step via .reject, { s.turn with status := .error }⟩

@[coder_invariant, coder_level 1] def Ready (s : Transport.Session) := s.backend ≠ none ∧ s.phase = .ready

@[coder_level 2] theorem returns_ready (limit : Nat) (allow : Bool) (s : State) (e : Exchange)
    (h : Ready s.connection) : Ready (step limit allow s e).connection := by
  unfold step
  split
  · exact h
  · obtain ⟨⟨b, live, phase, n⟩, t⟩ := s
    obtain ⟨reject, reply⟩ := e
    cases b <;> cases live <;> cases reject <;> cases reply <;>
      simp_all [Ready, Transport.step, Transport.dial]

@[coder_level 1] theorem failure_preserves_calls (limit : Nat) (allow : Bool) (s : State) (reject : Bool) :
    (step limit allow s ⟨reject, none⟩).turn.calls = s.turn.calls := by
  unfold step
  split <;> rfl

@[coder_invariant] def Valid (limit : Nat) (allow : Bool) (s : State) :=
  Ready s.connection ∧ Agent.Valid limit allow s.turn

theorem preserves (limit : Nat) (allow : Bool) (s : State) (e : Exchange)
    (h : Valid limit allow s) : Valid limit allow (step limit allow s e) := by
  refine ⟨returns_ready limit allow s e h.1, ?_⟩
  have prior := h.2
  unfold step
  split
  · exact prior
  · cases result : e.reply with
    | some r => exact Agent.preserves limit allow s.turn r prior
    | none => simp [Agent.Valid] at prior ⊢; exact ⟨prior.1, prior.2.1, prior.2.2.1, prior.2.2.2.1⟩

-- Covers arbitrary histories, including a failed exchange between replies.
@[coder_level 3] theorem valid_history (limit : Nat) (allow live : Bool) (events : List Exchange) :
    Valid limit allow (events.foldl (step limit allow) (start live)) := by
  have init : Valid limit allow (start live) := by
    simp [Valid, Ready, Agent.Valid, start, Transport.start]
  generalize start live = s at *
  induction events generalizing s with
  | nil => exact init
  | cons e es ih => exact ih _ (preserves limit allow s e init)

-- Any pattern of upgrade rejections followed by successful replies
-- must project to the same agent state as direct delivery.
theorem projection (limit : Nat) (allow : Bool) (s : State)
    (rs : List (Bool × Agent.Reply)) :
    ((rs.map fun (fail, r) => Exchange.mk fail (some r)).foldl (step limit allow) s).turn =
    (rs.map Prod.snd).foldl (Agent.step limit allow) s.turn := by
  induction rs generalizing s with
  | nil => rfl
  | cons pair rs ih =>
    simp only [List.map_cons, List.foldl_cons, ih]
    unfold step
    split
    · simp_all [Agent.step]
    · rfl

-- Project the per-call journal protocol onto the agent's execution count.
def slot (allow : Bool) (r : Agent.Reply) : Journal.State :=
  let events : List Journal.Event := match r with
    | .bash => [.reserve, .launch, .record]
    | .incomplete => [.reserve]
    | _ => []
  events.foldl Journal.step {permission := allow}

theorem executions_agree (limit : Nat) (allow : Bool) (t : Agent.Turn) (r : Agent.Reply)
    (active : t.status = .running) (budget : t.calls < limit) :
    (Agent.step limit allow t r).runs = t.runs + (slot allow r).executions := by
  cases r <;> cases allow <;> simp [Agent.step, active, Nat.not_le_of_lt budget, slot, Journal.step]

end Coder.Design
