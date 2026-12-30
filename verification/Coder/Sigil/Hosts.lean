import Coder.System.Levels
import Coder.Accounting
import Coder.Interactive
import Coder.SigilCoder

/-! 07.25.3–4: trusted, text-only Full sessions with successful local writes.
Project the ordered host actions onto each session, using its identity as the
normalized cache key. One physical send per accepted prompt; no tools, retries,
steering or queued delivery. A recovered draft is not a submission. A stream update identifies all text visible so far
(zero means none). Cancellation supplies no decoded reply or usage report; cost is unknown. -/
namespace Coder.SigilHosts
open Product.Interactive

@[coder_level 0] inductive Mode | native | graph
@[coder_level 0] inductive Stop | cancelled | endTurn deriving DecidableEq
@[coder_level 0] inductive Exit | loopbackFailure | success deriving DecidableEq

@[coder_level 1] inductive Action
  | submit (prompt : Nat)
  | visible (text : Nat)
  | cancel
  | answer (text : Nat)
  | reload

@[coder_level 0] abbrev Event := Nat × Action
@[coder_level 0] abbrev History := List Entry

@[coder_level 1] structure Pending where
  input : History
  visible : Nat := 0

-- Requests and replay are observations, not additional durable contents.
-- Only the pending stream belongs to the live process. Reload reads saved
-- history without appending the replay to it.
@[coder_level 1] structure Common where
  saved : History := []
  pending : Option Pending := none
  requests : List (Nat × History) := []
  replay : List Nat := []
  results : List Stop := []
  usage : List Accounting.Call := []

@[coder_level 1] structure Session where
  common : Common := {}
  exits : List Exit := []

@[coder_level 0] def assistants (xs : History) := xs.filterMap fun
  | .assistant n => some n
  | _ => none

-- Observed input includes measured reads. No price is inferred from them.
@[coder_level 0] def reported : Accounting.Call :=
  {input := 40, cached := 8, output := 2, counted := true, charge := none}

@[coder_level 2] def engine (mode : Mode) (rs : List Agent.Reply) : Agent.Turn :=
  match mode with
  | .native => Agent.run 1 false rs
  | .graph => rs.foldl (SigilCoder.advance 1 false) {}

-- The only two reply histories admitted here. Both leave the tool and
-- execution counters at zero; only a decoded answer consumes a call.
theorem tool_free (mode : Mode) :
    engine mode [] = {} ∧ engine mode [.answer] = {status := .done, calls := 1} := by
  cases mode <;> exact ⟨rfl, rfl⟩

@[coder_level 0] def logExit (mode : Mode) (r : Stop) : List Exit :=
  match mode, r with
  | .native, _ => []
  | .graph, .cancelled => [.loopbackFailure]
  | .graph, .endTurn => [.success]

def finish (mode : Mode) (s : Session) (p : Pending) (answer : Option Nat) : Session :=
  let t := engine mode (answer.toList.map fun _ => .answer)
  let stop := if t.status = .done then Stop.endTurn else .cancelled
  let ending := match answer with
    | none => End.interrupt p.visible 0
    | some text => End.answer text
  let c := s.common
  { common := {c with
      pending := none, saved := p.input ++ reply ending,
      results := c.results ++ [stop], usage := c.usage ++ List.replicate t.calls reported}
    exits := s.exits ++ logExit mode stop }

def act (mode : Mode) (key : Nat) (s : Session) (a : Action) : Session :=
  let c := s.common
  match c.pending, a with
  | none, .submit prompt =>
    let input := c.saved ++ [.user prompt 0]
    {s with common := {c with pending := some {input}, requests := c.requests ++ [(key,input)]}}
  | some p, .visible text => {s with common := {c with pending := some {p with visible := text}}}
  | some p, .cancel => finish mode s p none
  | some p, .answer text => finish mode s p (some text)
  | none, .reload => {s with common := {c with replay := assistants c.saved}}
  | _, _ => s

@[coder_level 1] def route (mode : Mode) (key : Nat) (s : Session) (e : Event) :=
  if e.1 = key then act mode key s e.2 else s

def run (mode : Mode) (key : Nat) (es : List Event) : Session :=
  es.foldl (route mode key) {}

-- Even if the other session is mid-stream, cancellation cannot alter its
-- pending request, affect its next answer or redirect its receipts.
@[coder_level 2] theorem cancellation_isolated (mode : Mode) (a b : Nat) (different : a ≠ b)
    (before after : List Event) :
    run mode b (before ++ (a, .cancel) :: after) = run mode b (before ++ after) := by
  simp [run, List.foldl_append, route, different]

theorem no_fabrication (mode : Mode) (key : Nat) (s : Session) (p : Pending)
    (held : s.common.pending = some p) (late : Nat) :
    let done := act mode key s .cancel
    done.common.saved = p.input ++
      (if p.visible == 0 then [] else [.assistant p.visible]) ++ [.interrupted] ∧
    done.common.pending = none ∧ done.common.usage = s.common.usage ∧
    done.common.results = s.common.results ++ [.cancelled] ∧
    act mode key done (.answer late) = done ∧ act mode key done .cancel = done := by
  cases mode <;> simp [act, held, finish, reply, engine, Agent.run]

-- Exact prefix and suffix, even when the session already contained the same
-- text. The second request uses the original key and no replayed user turn.
@[coder_level 2] theorem durable_partial (mode : Mode) (key prompt text next : Nat) (h : text ≠ 0)
    (s : Session) (idle : s.common.pending = none) :
    let first := act mode key s (.submit prompt)
    let shown := act mode key first (.visible text)
    let loaded := act mode key (act mode key shown .cancel) .reload
    let resumed := act mode key loaded (.submit next)
    let input := s.common.saved ++ [.user prompt 0]
    let saved := input ++ [.assistant text, .interrupted]
    loaded.common.saved = saved ∧ loaded.common.replay = assistants saved ∧
    resumed.common.requests = s.common.requests ++ [(key,input), (key,saved ++ [.user next 0])] := by
  simp [act, idle, finish, reply, h]

-- An active stream is the sole possible gap between physical requests and
-- results. The graph journal mirrors every settled stop in order, including
-- failure; the native journal never contains a graph exit.
@[coder_invariant] def Valid (mode : Mode) (s : Session) : Prop :=
  let c := s.common
  c.requests.length = c.results.length + c.pending.isSome.toNat ∧
  c.usage.length = c.results.count .endTurn ∧
  s.exits = c.results.flatMap (logExit mode)

private theorem preserves (mode : Mode) (key : Nat) (s : Session) (a : Action)
    (h : Valid mode s) : Valid mode (act mode key s a) := by
  cases hp : s.common.pending with
  | none => cases a <;> simp_all [act, Valid]
  | some p =>
    obtain ⟨cancel, answer⟩ := tool_free mode
    cases a <;> simp_all [act, Valid, finish, List.count_append]

theorem bounded_effects (mode : Mode) (key : Nat) (es : List Event) :
    Valid mode (run mode key es) := by
  suffices ∀ s, Valid mode s → Valid mode (es.foldl (route mode key) s) from
    this {} ⟨rfl, rfl, rfl⟩
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih =>
    intro s h
    apply ih
    unfold route
    split
    · exact preserves mode key _ _ h
    · exact h

-- Compare the entire common projection, not just receipt counts.
theorem native_agreement (key : Nat) (es : List Event) :
    (run .graph key es).common = (run .native key es).common := by
  have same : engine .graph = engine .native :=
    funext fun rs => SigilCoder.history_agrees 1 false rs
  suffices ∀ g n : Session, g.common = n.common →
      (es.foldl (route .graph key) g).common = (es.foldl (route .native key) n).common from
    this {} {} rfl
  induction es with
  | nil => exact fun _ _ h => h
  | cons e es ih =>
    intro g n eq
    apply ih
    rcases e with ⟨id, a⟩
    by_cases target : id = key
    · cases hp : n.common.pending <;>
        cases a <;> simp [route, target, act, eq, hp, finish, same]
    · simp [route, target, eq]

-- A = 1, B = 2. Distinct text identities let the observer distinguish the
-- interrupted fragment (11) from either completed answer (21 and 31).
@[coder_level 0] def startA : List Event := [(1, .submit 10), (1, .visible 11)]
@[coder_level 0] def resumeA : List Event := [(1, .reload), (1, .submit 30), (1, .answer 31)]
@[coder_level 0] def terminal := startA ++ [(1, .cancel)] ++ resumeA
@[coder_level 0] def acp := startA ++ [(2, .submit 20), (1, .cancel), (2, .answer 21)] ++ resumeA

-- A's complete session (including exits) agrees with the single-session
-- terminal trace. Neither transcript, wire input nor receipt crosses keys.
@[coder_level 4] theorem session_ownership (mode : Mode) :
    let a := run mode 1 acp
    let b := run mode 2 acp
    let resumed : History := [.user 10 0, .assistant 11, .interrupted, .user 30 0]
    a = run mode 1 terminal ∧
    a.common = {
      saved := resumed ++ [.assistant 31], replay := [11],
      requests := [(1, [.user 10 0]), (1, resumed)],
      results := [.cancelled, .endTurn], usage := [reported]} ∧
    b.common = {
      saved := [.user 20 0, .assistant 21], requests := [(2, [.user 20 0])],
      results := [.endTurn], usage := [reported]} := by
  cases mode <;> exact ⟨rfl, rfl, rfl⟩

@[coder_level 0] def resumedInput (s : Session) : History := (s.common.requests[1]?.map Prod.snd).getD []

-- Queue a different draft while the stream is visible. Interruption restores
-- it to the composer. The user clears it before restarting the session.
def interruptedDraft (draft : Nat) : State :=
  Product.Interactive.step {} ⟨false, .typeText 10, .interrupt 11 draft⟩

theorem draft_not_sent (draft : Nat) :
    let saved := interruptedDraft draft
    textId saved.draft = draft ∧ saved.transcript = [.user 10 0, .assistant 11, .interrupted] ∧
    request saved ⟨true, .typeText 30, .answer 31⟩ = resumedInput (run .graph 1 terminal) := by
  exact ⟨rfl, rfl, rfl⟩

@[coder_level 4] def terminalRow :=
  let s := run .graph 1 terminal
  let c := s.common
  [c.requests.length, c.results.count .cancelled, (resumedInput s).count (.assistant 11),
   (resumedInput s).count .interrupted, c.usage.length, c.results.length,
   s.exits.length, s.exits.count .success,
   (textId (interruptedDraft 12).draft == 12).toNat, (resumedInput s).count (.user 12 0)]

@[coder_level 4] def acpRow :=
  let a := run .graph 1 acp
  let b := run .graph 2 acp
  let exits := a.exits ++ b.exits
  [a.common.requests.length + b.common.requests.length, a.common.results.count .cancelled,
   b.common.results.count .endTurn, a.common.replay.count 11,
   (resumedInput a).count (.assistant 11), (assistants a.common.saved).count 11,
   a.common.results.count .endTurn, a.common.usage.length, b.common.usage.length,
   exits.length, exits.count .success]

end Coder.SigilHosts

@[coder_level 4] def Coder.sigilTerminal := [SigilHosts.terminalRow]
@[coder_level 4] def Coder.sigilAcp := [SigilHosts.acpRow]
