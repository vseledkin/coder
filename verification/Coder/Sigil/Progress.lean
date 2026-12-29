import Coder.System.Levels
import Coder.Progress

/-! Graph loopback with one completed fixture call per tool reply. The short
HTTP fixtures exercise the response threshold (no elapsed time); a separate
clock trace exercises the time threshold and ordinary queued delivery. -/
namespace Coder.SigilProgress
open Progress

@[coder_level 1] def queued (s : State) (now : Nat) (delivered : Bool) : State :=
  if delivered then fresh now else s

theorem queued_reset (s : State) (now later : Nat) :
    queued s now false = s ∧ poll (queued s now true) later = (fresh now, 0) := by
  exact ⟨rfl, visible_resets s now later⟩

def clock : List Nat :=
  let (a, first) := poll (fresh 0) 60
  let (b, second) := poll (observe a 60 false) 60
  let (c, third) := poll (observe b 61 false) 119
  let (d, fourth) := poll c 120
  let (e, fifth) := poll (queued (observe d 121 false) 122 true) 122
  let (f, sixth) := poll (observe e 123 false) 180
  let (_, seventh) := poll f 182
  [first, second, third, fourth, fifth, sixth, seventh]

@[coder_level 3] structure Trace where
  reminder : State := fresh 0
  visits : Nat := 0
  requests : List Nat := []
  usage : Nat := 0
  tools : Nat := 0
  journal : List Nat := []

-- The graph visits progress.ready even when the host policy is disabled.
@[coder_level 3] def progress (enabled : Bool) (s : Trace) : Trace :=
  let (next, n) := if enabled then poll s.reminder 0 else (s.reminder, 0)
  {s with visits := s.visits + 1, reminder := next,
          journal := if n == 0 then s.journal else s.journal ++ [n]}

@[coder_level 0] def send (s : Trace) : Trace :=
  {s with requests := s.requests ++ [s.journal.length]}

-- A recoverable InvalidReasoning (prior encrypted content) takes the edge
-- back to context, not progress. Only the successful reply settles usage.
@[coder_level 1] def exchange (repair : Bool) (s : Trace) : Trace :=
  let accepted := send (if repair then send s else s)
  {accepted with usage := accepted.usage + 1}

theorem resend (enabled : Bool) (s : Trace) :
    let p := progress enabled s
    exchange true p =
      {p with usage := s.usage + 1, requests := s.requests ++ [p.journal.length, p.journal.length]} := by
  simp [exchange, send, progress]

@[coder_level 3] def completeTool (enabled visible : Bool) (s : Trace) : Trace :=
  {s with tools := s.tools + 1,
          reminder := if enabled then observe s.reminder 0 visible else s.reminder}

-- The script is a list of tool reply visibilities followed by one answer.
-- Only the answer exchange may need a reasoning repair. Test the turn cap
-- before polling, including after the last tool in the script.
@[coder_level 3] def run (enabled repair : Bool) : Nat → List Bool → Trace → Trace
  | 0, _, s => s
  | _ + 1, [], s => exchange repair (progress enabled s)
  | left + 1, visible :: rest, s =>
    let reply := exchange false (progress enabled s)
    run enabled repair left rest (completeTool enabled visible reply)

theorem outer_counts (enabled repair : Bool) (limit : Nat) (tools : List Bool) (s : Trace) :
    let t := run enabled repair limit tools s
    let turns := min limit (tools.length + 1)
    t.visits = s.visits + turns ∧ t.usage = s.usage + turns ∧
    t.tools = s.tools + min limit tools.length ∧
    t.requests.length = s.requests.length + turns +
      (if tools.length < limit then repair.toNat else 0) := by
  induction limit generalizing tools s with
  | zero => simp [run]
  | succ n ih =>
    cases tools with
    | nil => cases repair <;> simp [run, exchange, send, progress] <;> omega
    | cons v vs =>
      specialize ih vs (completeTool enabled v (exchange false (progress enabled s)))
      simp [run, completeTool, exchange, send, progress] at ih ⊢
      omega

theorem disabled (repair : Bool) (limit : Nat) (tools : List Bool) (s : Trace) :
    let t := run false repair limit tools s
    t.journal = s.journal ∧ t.reminder = s.reminder := by
  induction limit generalizing tools s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases tools with
    | nil => cases repair <;> exact ⟨rfl, rfl⟩
    | cons v vs => exact ih vs (completeTool false v (exchange false (progress false s)))

-- A visible update renews the budget, not the transcript. Bound each
-- journal index, rather than bounding the cumulative number of notes.
@[coder_invariant] def valid (s : Trace) := s.reminder.sent ≤ budget ∧ ∀ n ∈ s.journal, 0 < n ∧ n ≤ budget

@[coder_level 3] theorem bounded (repair : Bool) (limit : Nat) (tools : List Bool) (s : Trace) (h : valid s) :
    valid (run true repair limit tools s) := by
  induction limit generalizing tools s with
  | zero => exact h
  | succ n ih =>
    have hp : valid (progress true s) := by
      have hb := Progress.bounded s.reminder 0 h.1
      refine ⟨hb.1, ?_⟩
      simp [progress]
      split
      · exact h.2
      · simp [List.mem_append]
        intro i hi
        rcases hi with old | rfl
        · exact h.2 i old
        · omega
    cases tools with
    | nil => cases repair <;> exact hp
    | cons v vs =>
      apply ih
      cases v
      · exact hp
      · exact ⟨Nat.zero_le _, hp.2⟩

@[coder_level 0] def row (s : Trace) : List Nat :=
  [s.visits, s.requests.length, s.usage, s.tools, s.journal.length] ++ s.requests ++ s.journal

-- ANSI whitespace (fourth) and zero-width text (ninth) are silent.
@[coder_level 3] def mixed := run true false 12 ((List.range 11).map (· == 5)) {}

@[coder_level 3] theorem native_agreement : [mixed.requests, mixed.journal] = Progress.requests := by rfl

@[coder_level 0] def silent := List.replicate 5 false

-- The next poll would emit a note, but the exhausted run never performs it.
@[coder_level 3] theorem cap :
    let t := run true false 5 silent {}
    t.journal = [] ∧ (poll t.reminder 0).2 = 1 := by
  exact ⟨rfl, rfl⟩

@[coder_level 3] def cases : List (List Nat) :=
  [row mixed, row (run false false 6 silent {}), row (run true true 6 silent {}),
   row (run true false 5 silent {})]

end Coder.SigilProgress

@[coder_level 3] def Coder.sigilProgress := SigilProgress.cases
def Coder.sigilClock := [SigilProgress.clock]
