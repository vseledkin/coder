import Coder.System.Levels
import Coder.Accounting
import Coder.Retry
import Coder.SigilCoder

/-! 07.27. Ordinary Full print, one prompt, non-streaming Responses, no
reconnect, fallback or tools. A transport retry replays the prepared request;
a visible max_output_tokens cutoff instead starts a fresh model call. -/
namespace Coder.SigilProvider

@[coder_level 0] inductive Layer | request | stream deriving DecidableEq

@[coder_level 1] structure Policy where
  streams : Nat := 5
  cap : Option Nat := none

-- Milliseconds. Only the unbounded, unadvised case uses the representative
-- first backoff; its jitter cannot affect eligibility in these fixtures.
@[coder_level 0] def delay (advice : Option Nat) := advice.getD 200

@[coder_level 1] def eligible (advice cap : Option Nat) (spent streams : Nat) (fresh : Bool) : Retry.Step :=
  if Retry.fits cap spent (delay advice) then
    Retry.next .server fresh false advice.isSome (0 < streams) false
  else .stop

-- Maximum ordered retry events for a persistent server fault. Each stream
-- retry opens a new batch with one request retry, but does not reset spent.
@[coder_level 2] def schedule (advice cap : Option Nat) (spent streams : Nat) : List Layer :=
  if eligible advice cap spent streams true = .request then
    .request :: match streams with
    | 0 => []
    | n + 1 =>
      let next := spent + delay advice
      if eligible advice cap next (n + 1) false = .stream then
        .stream :: schedule advice cap (next + delay advice) n
      else []
  else []

@[coder_level 2] theorem retry_bounds (advice cap : Option Nat) (spent streams : Nat) :
    let es := schedule advice cap spent streams
    es.count .stream ≤ streams ∧ es.count .request ≤ es.count .stream + 1 ∧
    es.length ≤ 2 * streams + 1 := by
  induction streams generalizing spent with
  | zero => rw [schedule]; split <;> decide
  | succ n ih =>
    specialize ih (spent + delay advice + delay advice)
    rw [schedule]
    split
    · dsimp only
      split <;> simp <;> omega
    · simp

@[coder_level 1] private theorem allowed_wait (advice : Option Nat) (cap spent streams : Nat) (fresh : Bool)
    (h : eligible advice (some cap) spent streams fresh ≠ .stop) : spent + delay advice ≤ cap := by
  unfold eligible at h
  split at h
  · rename_i fits; simpa [Retry.fits] using fits
  · contradiction

@[coder_level 2] theorem wait_limit (advice : Option Nat) (cap spent streams : Nat) (h : spent ≤ cap) :
    spent + (schedule advice (some cap) spent streams).length * delay advice ≤ cap := by
  induction streams generalizing spent with
  | zero =>
    rw [schedule]
    split
    · rename_i req
      simpa using allowed_wait advice cap spent 0 true (by rw [req]; decide)
    · simpa using h
  | succ n ih =>
    rw [schedule]
    split
    · rename_i req
      have fits := allowed_wait advice cap spent (n + 1) true (by rw [req]; decide)
      dsimp only
      split
      · rename_i stream
        specialize ih _ (allowed_wait advice cap (spent + delay advice) (n + 1) false
          (by rw [stream]; decide))
        simp only [List.length_cons, Nat.succ_mul]
        omega
      · simpa using fits
    · simpa using h

@[coder_level 2] theorem advised_exhaustion (ms spent streams : Nat) :
    let es := schedule (some ms) none spent streams
    es.count .request = streams + 1 ∧ es.count .stream = streams := by
  induction streams generalizing spent with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    specialize ih (spent + ms + ms)
    have step : schedule (some ms) none spent (n + 1) =
        .request :: .stream :: schedule (some ms) none (spent + ms + ms) n := by
      rw [schedule]; rfl
    simp [step, ih.1, ih.2]

@[coder_level 2] theorem unadvised_stops (spent streams : Nat) : schedule none none spent streams = [.request] := by
  cases streams <;> rfl

@[coder_level 0] inductive Reply
  | refusal (discarded : String) | malformed | cutoff (partialText : String) | answer (text : String)

-- Assistant entries in the journal. A refusal discards even a text block
-- that preceded the refusal in the same completed provider envelope.
@[coder_level 0] def Reply.visible : Reply → List String
  | .cutoff text | .answer text => [text]
  | .refusal _ | .malformed => []

@[coder_level 0] structure Exchange where
  retries : List Layer := []
  reply : Option Reply := none

-- A rate-limited attempt with a delay is a stream retry, even on HTTP
-- without SSE. It cannot spend the per-batch server-error request allowance.
@[coder_level 2] def throttled (ms : Nat) (cap : Option Nat) (spent : Nat) : Nat → List Layer
  | 0 => []
  | n + 1 =>
    if Retry.fits cap spent ms && Retry.next .stream true false true true false == .stream then
      .stream :: throttled ms cap (spent + ms) n
    else []

@[coder_level 2] theorem throttle_budget (ms : Nat) (cap : Option Nat) (spent streams : Nat) :
    let es := throttled ms cap spent streams
    es.count .request = 0 ∧ es.length ≤ streams ∧
    (∀ n ∈ cap, spent ≤ n → spent + es.length * ms ≤ n) := by
  induction streams generalizing spent with
  | zero => simp [throttled]
  | succ n ih =>
    specialize ih (spent + ms)
    rw [throttled]
    split
    · rename_i ok
      simp only [Bool.and_eq_true] at ok
      have fits := ok.1
      rcases ih with ⟨h, l, w⟩
      refine ⟨by simp [h], by simpa using l, ?_⟩
      intro limit hl _
      cases cap with
      | none => contradiction
      | some cap =>
        have eq : limit = cap := Option.some.inj hl.symm
        subst limit
        simp [Retry.fits] at fits
        specialize w cap rfl fits
        simp only [List.length_cons, Nat.succ_mul]
        omega
    · simp

-- The fixture either keeps failing or offers exactly one reply after the
-- first failure. A denied retry cannot consume that reply. Only the two
-- transient HTTP statuses in this experiment enter server recovery.
@[coder_level 2] def http (code : Nat) (p : Policy) (advice : Option Nat) (after : Option Reply) : Exchange :=
  let es := if code = 503 then schedule advice p.cap 0 p.streams
    else if code = 429 then advice.toList.flatMap fun ms => throttled ms p.cap 0 p.streams
    else []
  match after with
  | none => {retries := es}
  | some r => if es.isEmpty then {} else {retries := es.take 1, reply := some r}

@[coder_level 1] theorem permanent (p : Policy) (advice : Option Nat) (after : Option Reply) :
    http 400 p advice after = {} ∧ http 401 p advice after = {} := by
  cases after <;> exact ⟨rfl, rfl⟩

@[coder_level 1] theorem denied_retry (code streams cap ms : Nat) (r : Reply) (short : cap < ms) :
    http code {streams, cap := some cap} (some ms) (some r) = {} := by
  have empty : schedule (some ms) (some cap) 0 streams = [] := by
    rw [schedule.eq_def]
    simp [eligible, Retry.fits, delay, Nat.not_le.mpr short]
  have limited : throttled ms (some cap) 0 streams = [] := by
    cases streams <;> simp [throttled, Retry.fits, Nat.not_le.mpr short]
  simp [http, empty, limited]

@[coder_level 0] inductive Exit | success | refused | invalid | transport | turnLimit deriving DecidableEq

-- Below threshold, the normalized body is determined by the fixed prompt
-- and number of previous partial-answer/continuation pairs. Keep the key
-- separate. Posting IDs are session-local ordinals, not provider text.
@[coder_level 1] structure Trace where
  sends : List (Nat × Nat) := []
  retries : List Layer := []
  postings : List (Nat × Accounting.Call) := []
  visible : List String := []
  exit : Option Exit := none

@[coder_level 0] def usage (i : Nat) : Accounting.Call :=
  {input := 40, cached := if i = 0 then 8 else 0, output := 2, counted := true, charge := none}

@[coder_level 1] def advance (graph : Bool) := if graph then SigilCoder.advance 3 false else Agent.step 3 false

-- Missing script input is not an answer. Only a cutoff can consume a suffix.
def run (graph : Bool) (key : Nat) (t : Agent.Turn) : List Exchange → Trace
  | [] => {}
  | e :: rest =>
    let tail : Trace := match e.reply with
      | none => {exit := some .transport}
      | some (.refusal _) => {exit := some .refused}
      | some .malformed => {exit := some .invalid}
      | some r =>
        let next := advance graph t (match r with | .cutoff _ => .cutoff | _ => .answer)
        match next.status with
        | .running => run graph key next rest
        | .done => {exit := some .success}
        | _ => {exit := some .turnLimit}
    {tail with
      sends := List.replicate (e.retries.length + 1) (key, t.calls) ++ tail.sends
      retries := e.retries ++ tail.retries
      visible := e.reply.toList.flatMap Reply.visible ++ tail.visible
      postings := e.reply.toList.map (fun _ => (t.calls, usage t.calls)) ++ tail.postings}

theorem native_agreement (key : Nat) (t : Agent.Turn) (xs : List Exchange) :
    run true key t xs = run false key t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons e es ih => simp only [run, advance, ite_true, Bool.false_eq_true, ite_false,
      SigilCoder.step_agrees, ih]

-- Every physical send is either followed by a retry, produces exactly one
-- receipt, or is the single final transport failure. No retry is billed.
@[coder_level 2] theorem settlement_counts (graph : Bool) (key : Nat) (t : Agent.Turn) (xs : List Exchange) :
    let tr := run graph key t xs
    tr.sends.length = tr.retries.length + tr.postings.length + (tr.exit == some .transport).toNat := by
  induction xs generalizing t with
  | nil => rfl
  | cons e es ih =>
    cases e with | mk layers reply =>
      cases reply with
      | none => simp [run]
      | some r =>
        have cut := ih (advance graph t .cutoff)
        have final := ih (advance graph t .answer)
        cases r <;> simp [run]
        all_goals split <;> (try simp) <;> omega

@[coder_level 1] theorem refusal_private (graph : Bool) (key : Nat) (layers : List Layer) (text : String)
    (rest : List Exchange) :
    run graph key {} (⟨layers, some (.refusal text)⟩ :: rest) =
      ⟨List.replicate (layers.length + 1) (key, 0), layers, [(0, usage 0)], [], some .refused⟩ := by
  simp [run, Reply.visible]

@[coder_level 1] theorem terminal_failure (graph : Bool) (key : Nat) (layers : List Layer) (rest : List Exchange) :
    run graph key {} (⟨layers, none⟩ :: rest) =
      ⟨List.replicate (layers.length + 1) (key, 0), layers, [], [], some .transport⟩ ∧
    run graph key {} (⟨layers, some .malformed⟩ :: rest) =
      ⟨List.replicate (layers.length + 1) (key, 0), layers, [(0, usage 0)], [], some .invalid⟩ := by
  simp [run, Reply.visible]

@[coder_level 0] def received (r : Reply) : Exchange := {reply := some r}

theorem cutoff_continues (graph : Bool) (key : Nat) (part answer : String) (rest : List Exchange) :
    run graph key {} (received (.cutoff part) :: received (.answer answer) :: rest) =
      ⟨[(key, 0), (key, 1)], [], [(0, usage 0), (1, usage 1)], [part, answer], some .success⟩ := by
  cases graph <;> rfl

@[coder_level 2] def cases : List (List Exchange) :=
  let advice := some 10
  let repeated (p : Policy) := [http 503 p advice none]
  [[received (.refusal "discarded")], [received .malformed],
   [received (.cutoff "partial"), received (.answer "answer")],
   [http 400 {} none none], [http 401 {} none none],
   [http 429 {} advice (some (.answer "answer"))], [http 503 {} advice (some (.answer "answer"))],
   [http 503 {} none none], repeated {streams := 0}, repeated {streams := 1},
   repeated {cap := some 20}, repeated {cap := some 5}, repeated {},
   [http 429 {streams := 0} advice none], [http 429 {streams := 2} advice none],
   [http 429 {cap := some 20} advice none], [http 429 {} none none]]

@[coder_level 2] def Trace.ledger (tr : Trace) := (tr.postings.map Prod.snd).foldl Accounting.record {}

-- No script runs dry. IDs are consecutive even when a reply was unusable;
-- the second measured cache read is zero, not an omitted observation.
@[coder_level 4] theorem fixture_integrity : ∀ xs ∈ cases,
    let tr := run true 0 {} xs
    let l := tr.ledger
    tr.exit.isSome ∧ tr.sends.all (fun send => send.1 == 0) ∧
    tr.postings.map Prod.fst = List.range l.calls ∧ l.complete ∧
    l.input = 40 * l.calls ∧ l.output = 2 * l.calls ∧
    l.cached = (if l.calls = 0 then 0 else 8) := by decide

def row (xs : List Exchange) : List Nat :=
  let tr := run true 0 {} xs
  let ledger := tr.ledger
  let exits := tr.exit.toList
  let status := match tr.exit with | some .success => 0 | some .refused => 2 | _ => 1
  [status, tr.sends.length, tr.retries.count .request, tr.retries.count .stream,
   ledger.calls, exits.length, exits.count .success, ledger.cached]

end Coder.SigilProvider

@[coder_level 4] def Coder.sigilProvider := SigilProvider.cases.map SigilProvider.row
