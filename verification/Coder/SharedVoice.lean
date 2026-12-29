import Coder.System.Levels
/-! Proposed shared `coder-voice` protocol, not the current per-TUI implementation.

One domain = same user, trusted Coder home, compatible protocol and model pair.
An exclusive OS lock must serialize starts through process exit. Events below
are in that order; elapsed monotonic milliseconds precede each event. A client
is an authenticated connection, not a client-supplied identifier. A generation
models a fresh ticket even across restarts (e.g. boot nonce + request number).
Only an explicit recording request starts a process. Connected terminals,
heartbeats and unrelated typing do not count as voice activity. -/
namespace Coder.SharedVoice

@[coder_level 0] abbrev Client := Nat

@[coder_level 0] structure Ticket where
  client : Client
  generation : Nat
  deriving DecidableEq, Repr

@[coder_level 0] inductive Stage | loading | recording | finishing | draining
  deriving DecidableEq, Repr

inductive Phase
  | cold
  | idle (ms : Nat)
  | held (client : Client) (stage : Stage)
  deriving DecidableEq, Repr

structure State where
  generation : Nat := 0
  phase : Phase := .cold
  deriving DecidableEq, Repr

@[coder_level 0] inductive Signal
  | ready | partialText | stop | finalText | cancel | drained | failed
  deriving DecidableEq, Repr

inductive Event
  | request (client : Client)
  | signal (ticket : Ticket) (op : Signal)
  | elapse (ms : Nat)
  deriving DecidableEq, Repr

inductive Effect
  | none | launch (ticket : Ticket) | capture (ticket : Ticket) | busy
  | flush | discard | deliver (ticket : Ticket) | exit
  deriving DecidableEq, Repr

@[coder_level 0] abbrev Transition := State × Effect

@[coder_level 0] def idleLimit : Nat := 5 * 60 * 1000

def owner (s : State) : Option Ticket :=
  match s.phase with
  | .held c _ => some ⟨c, s.generation⟩
  | _ => none

def request (s : State) (c : Client) : Transition :=
  let ticket : Ticket := ⟨c, s.generation + 1⟩
  match s.phase with
  | .cold => (⟨ticket.generation, .held c .loading⟩, .launch ticket)
  | .idle _ => (⟨ticket.generation, .held c .recording⟩, .capture ticket)
  | .held .. => (s, .busy)

/-- A disconnect or `/voice off` is a cancellation of that connection's ticket.
    `drained` confirms reset of the device, both models' stream state and pending
    work. A failed load or worker death uses `failed`, never `drained`. -/
def signal (s : State) (t : Ticket) (op : Signal) : Transition :=
  if owner s ≠ some t then (s, .none) else
  let hold := fun stage => {s with phase := .held t.client stage}
  let released := {s with phase := .idle 0}
  match s.phase, op with
  | .held _ .loading, .ready => (hold .recording, .capture t)
  | .held _ .recording, .stop => (hold .finishing, .flush)
  | .held _ .recording, .partialText
  | .held _ .finishing, .partialText => (s, .deliver t)
  -- Silence/stop words may finalize a recording before a manual stop.
  | .held _ .recording, .finalText
  | .held _ .finishing, .finalText => (released, .deliver t)
  | .held _ .draining, .drained => (released, .none)
  | .held _ .draining, .cancel => (s, .none)
  | .held .., .cancel => (hold .draining, .discard)
  | .held .., .failed => ({s with phase := .cold}, .exit)
  | _, _ => (s, .none)

def elapse (s : State) (ms : Nat) : Transition :=
  match s.phase with
  | .idle age =>
    if age + ms > idleLimit then ({s with phase := .cold}, .exit)
    else ({s with phase := .idle (age + ms)}, .none)
  | _ => (s, .none)

def step (s : State) : Event → Transition
  | .request c => request s c
  | .signal t op => signal s t op
  | .elapse ms => elapse s ms

@[coder_level 0] def live (s : State) : Nat := match s.phase with | .cold => 0 | _ => 1

@[coder_level 0] def starts : Effect → Nat | .launch _ => 1 | _ => 0
@[coder_level 0] def exits : Effect → Nat | .exit => 1 | _ => 0

/-- Count actual launch and exit effects, not just states. -/
@[coder_level 2] def counts (s : State) : List Event → Nat × Nat
  | [] => (0, 0)
  | e :: es =>
    let (next, effect) := step s e
    let (up, down) := counts next es
    (starts effect + up, exits effect + down)

theorem balance (s : State) (e : Event) :
    let (next, effect) := step s e
    live s + starts effect = live next + exits effect := by
  cases s with
  | mk n phase =>
    cases e with
    | request c => cases phase <;> rfl
    | elapse ms =>
      cases phase with
      | idle age => by_cases h : age + ms > idleLimit <;> simp [step, elapse, h] <;> rfl
      | _ => rfl
    | signal t op =>
      simp only [step, signal]
      split
      · simp [starts, exits]
      · cases phase with
        | held c stage => cases stage <;> cases op <;> rfl
        | _ => cases op <;> rfl

@[coder_level 2] theorem count_bounds (s : State) (es : List Event) :
    let (up, down) := counts s es
    down ≤ live s + up ∧ live s + up ≤ down + 1 := by
  induction es generalizing s with
  | nil => cases h : s.phase <;> simp [counts, live, h]
  | cons e es ih =>
    have h := balance s e
    have tail := ih (step s e).1
    simp only [counts] at *
    omega

@[coder_level 2] theorem singleton (es : List Event) :
    let (up, down) := counts {} es
    down ≤ up ∧ up ≤ down + 1 := by simpa [live] using count_bounds {} es

theorem exclusive (n : Nat) (a b : Client) (stage : Stage) :
    request ⟨n, .held a stage⟩ b = (⟨n, .held a stage⟩, .busy) := rfl

theorem cold_race (n : Nat) (a b : Client) :
    let first := request ⟨n, .cold⟩ a
    first.2 = .launch ⟨a, n+1⟩ ∧ request first.1 b = (first.1, .busy) := by
  exact ⟨rfl, rfl⟩

theorem stale_ignored (s : State) (t : Ticket) (op : Signal) (h : owner s ≠ some t) :
    signal s t op = (s, .none) := by simp [signal, h]

theorem private_delivery (s : State) (t recipient : Ticket) (op : Signal)
    (h : (signal s t op).2 = .deliver recipient) : owner s = some recipient := by
  unfold signal at h
  split at h
  · contradiction
  · split at h <;> simp_all

theorem active_survives (n ms : Nat) (c : Client) (stage : Stage) :
    elapse ⟨n, .held c stage⟩ ms = (⟨n, .held c stage⟩, .none) := rfl

theorem timeout_iff (n age ms : Nat) :
    (elapse ⟨n, .idle age⟩ ms).2 = .exit ↔ 300000 < age + ms := by
  simp [elapse, idleLimit]; split <;> simp_all

@[coder_level 2] theorem warm_reuse (n age ms : Nat) (c : Client) (h : age + ms ≤ 300000) :
    request (elapse ⟨n, .idle age⟩ ms).1 c =
      (⟨n+1, .held c .recording⟩, .capture ⟨c,n+1⟩) := by
  simp [elapse, idleLimit, Nat.not_lt.mpr h, request]

@[coder_level 2] theorem wake_after_timeout (n age ms : Nat) (c : Client) (h : 300000 < age + ms) :
    request (elapse ⟨n, .idle age⟩ ms).1 c =
      (⟨n+1, .held c .loading⟩, .launch ⟨c,n+1⟩) := by
  simp [elapse, idleLimit, h, request]

/-- Even the same client cannot apply a delayed message from an earlier lease. -/
theorem old_ticket_ignored (n old : Nat) (c : Client) (stage : Stage) (op : Signal)
    (h : old < n) :
    signal ⟨n, .held c stage⟩ ⟨c, old⟩ op = (⟨n, .held c stage⟩, .none) := by
  apply stale_ignored
  simp [owner, Nat.ne_of_gt h]

/-- A late result cannot be delivered while cancellation is being drained. -/
theorem draining_drops_final (n : Nat) (c : Client) (t : Ticket) :
    signal ⟨n, .held c .draining⟩ t .finalText = (⟨n, .held c .draining⟩, .none) := by
  unfold signal
  split <;> rfl

/-- Trace the effects visible to clients and to the process supervisor. -/
@[coder_level 2] def trace (s : State) : List Event → List Effect
  | [] => []
  | e :: es =>
    let (next, effect) := step s e
    effect :: trace next es

/-- The first client wins. A second attempt is never queued behind a recording.
    After cancellation even the original client's result is stale. -/
@[coder_level 2] theorem handoff :
    trace {} [.request 1, .request 2, .signal ⟨1,1⟩ .ready, .signal ⟨1,1⟩ .cancel,
      .request 2, .signal ⟨1,1⟩ .finalText, .signal ⟨1,1⟩ .drained, .request 2,
      .signal ⟨1,1⟩ .stop, .signal ⟨2,2⟩ .partialText, .signal ⟨2,2⟩ .stop,
      .signal ⟨2,2⟩ .finalText, .signal ⟨2,2⟩ .finalText] =
    [.launch ⟨1,1⟩, .busy, .capture ⟨1,1⟩, .discard, .busy, .none, .none,
      .capture ⟨2,2⟩, .none, .deliver ⟨2,2⟩, .flush, .deliver ⟨2,2⟩, .none] := by decide

/-- A long recording is not idle. The timer starts at completion, not launch. -/
@[coder_level 2] theorem restart :
    trace {} [.request 1, .signal ⟨1,1⟩ .ready, .elapse 600000, .signal ⟨1,1⟩ .finalText,
      .elapse 300000, .elapse 1, .request 1, .signal ⟨1,1⟩ .ready, .signal ⟨1,2⟩ .ready] =
    [.launch ⟨1,1⟩, .capture ⟨1,1⟩, .none, .deliver ⟨1,1⟩, .none, .exit,
      .launch ⟨1,2⟩, .none, .capture ⟨1,2⟩] := by decide

end Coder.SharedVoice
