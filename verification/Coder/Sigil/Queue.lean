import Coder.System.Levels
import Coder.Steering

/-! Loopback steering with one successful socket exchange and at most one
further outer turn. A cutoff is a settled reply, not a socket rollback.
Queue entries are wire positions, even when two notes have identical text. -/
namespace Coder.SigilQueue

-- One-based outer turns. DrainSteering visits the first turn but leaves
-- the fixture notes available for live steering on the initial request.
def drain (turn : Nat) (pending : List Nat) : List Nat × List Nat :=
  if 1 < turn then (pending, []) else ([], pending)

theorem first_turn_guard (pending : List Nat) : drain 1 pending = ([], pending) := rfl

@[coder_level 0] def notes := ["fixture note A", "fixture note B", "fixture note A"]
def initial := drain 1 (List.range notes.length)
def events : List Steering.Event := initial.2.map (fun _ => .send) ++
  [.ack true, .ack false, .ack true, .next]

@[coder_level 2] def steered := Steering.consumed (Steering.run events) true
@[coder_level 2] def deferred := Steering.returned (Steering.run events) true

@[coder_level 2] theorem position_identity : steered = [0,2] ∧ deferred = [1] ∧
    steered.filterMap (fun i => notes[i]?) = ["fixture note A", "fixture note A"] ∧
    deferred.filterMap (fun i => notes[i]?) = ["fixture note B"] ∧
    steered.Nodup ∧ ∀ i ∈ deferred, i ∉ steered := by
  refine ⟨by decide, by decide, by decide, by decide, Steering.once events true, ?_⟩
  exact fun i hi => ((Steering.partition events true i).mp hi).2

@[coder_level 0] inductive Reply | completed (text : String) | cutoff
  deriving DecidableEq

@[coder_level 0] inductive Visit
  | drainReady (ids : List Nat)
  | request
  | settled (reply : Reply) (accepted : List Nat)
  | queueDelivered (ids : List Nat)
  deriving DecidableEq

structure Trace where
  visits : List Visit
  pending : List Nat
  output : Option String
  deriving DecidableEq

-- DeliverNext runs only after a final answer. A cutoff instead takes the
-- tail edge to BeginTurn; only the next drain can submit the deferred batch.
@[coder_level 2] def finish (limit : Nat) (reply : Reply) (pending : List Nat) : Trace :=
  let next := fun (queue : List Nat) =>
    let (sent, rest) := drain 2 queue
    Trace.mk [.drainReady sent, .request, .settled (.completed "answer") []] rest (some "answer")
  match reply with
  | .completed text =>
    if 1 < limit ∧ pending ≠ [] then
      let t := next []
      {t with visits := .queueDelivered pending :: t.visits}
    else ⟨[], pending, some text⟩
  | .cutoff => if 1 < limit then next pending else ⟨[], pending, none⟩

@[coder_level 2] theorem deferred_delivery (limit : Nat) (room : 1 < limit) (text : String)
    (pending : List Nat) (nonempty : pending ≠ []) :
    finish limit (.completed text) pending =
      ⟨[.queueDelivered pending, .drainReady [], .request, .settled (.completed "answer") []],
        [], some "answer"⟩ ∧
    finish limit .cutoff pending =
      ⟨[.drainReady pending, .request, .settled (.completed "answer") []], [], some "answer"⟩ := by
  simp [finish, room, nonempty, drain]

theorem cap (text : String) (pending : List Nat) :
    finish 1 (.completed text) pending = ⟨[], pending, some text⟩ ∧
    finish 1 .cutoff pending = ⟨[], pending, none⟩ := by simp [finish]

-- The initial user prompt is "begin", not an ordinary queued submission.
@[coder_level 3] def trace (limit : Nat) (reply : Reply) : Trace :=
  if limit = 0 then ⟨[], List.range notes.length, none⟩ else
    let t := finish limit reply deferred
    {t with visits := [.drainReady initial.1, .request, .settled (.completed "first reply") steered,
      .settled reply []] ++ t.visits}

@[coder_level 2] theorem outer_bound (limit : Nat) (reply : Reply) :
    (trace limit reply).visits.count .request ≤ limit := by
  match limit with
  | 0 => exact Nat.le_refl 0
  | 1 => cases reply <;> exact Nat.le_refl 1
  | n + 2 => cases reply <;> exact Nat.le_add_left 2 n

-- A final view authorizes at most one delivery. Even an exhausted BeginTurn
-- consumes this authority: it cannot carry a previous, larger budget forward.
@[coder_level 0] inductive Step | finalized (session : Nat) | beginTurn | deliver (session : Nat)

def delivery : Option Nat × Nat → Step → Option Nat × Nat
  | (_, n), .finalized id => (some id, n)
  | (_, n), .beginTurn => (none, n)
  | (token, n), .deliver id => (none, n + (token == some id).toNat)

@[coder_level 2] theorem no_stale_delivery (state : Option Nat × Nat) (id next : Nat) :
    let first := delivery state (.deliver id)
    (delivery (delivery state .beginTurn) (.deliver id)).2 = state.2 ∧
    (delivery first (.deliver next)).2 = first.2 := by
  cases state <;> simp [delivery]

-- Outer connections, durable usage events, steered and ordinary users,
-- queue.delivered visits and drain.ready visits, respectively.
@[coder_level 0] def counts (vs : List Visit) : List Nat :=
  let batches := vs.filterMap fun | .settled _ ids => some ids | _ => none
  let delivered := vs.filterMap fun | .queueDelivered ids => some ids | _ => none
  let drained := vs.filterMap fun | .drainReady ids => some ids | _ => none
  [vs.count .request, batches.length, batches.flatten.length,
    delivered.flatten.length + drained.flatten.length, delivered.length, drained.length]

@[coder_level 0] def noteCode (i : Nat) := if i == 1 then 4 else 3

@[coder_level 3] def row (limit : Nat) (reply : Reply) : List Nat :=
  let t := trace limit reply
  counts t.visits ++ t.pending.map noteCode

end Coder.SigilQueue

@[coder_level 3] def Coder.sigilQueue := [SigilQueue.row 2 (.completed "middle reply"), SigilQueue.row 2 .cutoff,
  SigilQueue.row 1 (.completed "middle reply")]
