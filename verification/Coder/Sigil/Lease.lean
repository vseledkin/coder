import Coder.System.Levels
import Coder.Startup

/-! 07.25.1: one trusted task, valid metadata, direct answers and successful
writes. The owner waits for HTTP while contenders try the same lock. Only
transcript, metadata and usage journal can change in this projection. The
wire trace belongs to the observer, not the task or a surviving process.
The same contract applies to historical, default, native Full and graph runs. -/
namespace Coder.SigilLease

@[coder_level 0] inductive Message | user (id : Nat) | assistant (id : Nat)
  deriving DecidableEq

@[coder_level 0] abbrev History := List Message

@[coder_level 1] structure Disk where
  transcript : History := []
  modelCalls : Nat := 0
  journal : List Nat := []  -- settled call ordinals, not prices

@[coder_level 1] structure State where
  disk : Disk := {}
  pending : Option History := none  -- sole owner and its outstanding input
  requests : List History := []

-- Acquisition precedes loading the transcript and sending the request.
@[coder_level 3] def start (s : State) (prompt : Nat) : Startup.Result × State :=
  let result := Startup.openTask s.pending.isSome true
  match result with
  | .accepted =>
    let input := s.disk.transcript ++ [.user prompt]
    (.accepted, {s with pending := some input, requests := s.requests ++ [input]})
  | denied => (denied, s)

-- A direct answer commits one exchange and one receipt before release.
@[coder_level 1] def finish (s : State) (answer : Nat) : State :=
  match s.pending with
  | none => s
  | some input =>
    let call := s.disk.modelCalls + 1
    let disk : Disk := ⟨input ++ [.assistant answer], call, s.disk.journal ++ [call]⟩
    {s with disk, pending := none}

@[coder_level 1] theorem busy_unchanged (s : State) (prompt : Nat) (held : s.pending.isSome = true) :
    start s prompt = (.busy, s) := by
  simp [start, held, Startup.openTask]

theorem contenders_unchanged (s : State) (prompts : List Nat) (held : s.pending.isSome = true) :
    prompts.foldl (fun t p => (start t p).2) s = s := by
  induction prompts with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons, busy_unchanged s p held, ih]

@[coder_level 1] theorem settle_once (s : State) (answer late : Nat) :
    (finish s answer).pending = none ∧ finish (finish s answer) late = finish s answer := by
  cases h : s.pending <;> simp [finish, h]

-- No process-local history is carried into the next start. Exact wire and
-- journal suffixes rule out replay even if two prompts have identical text.
@[coder_level 4] theorem resume_no_replay (d : Disk) (first reply next answer : Nat) (contenders : List Nat) :
    let owner := (start {disk := d} first).2
    let held := contenders.foldl (fun t p => (start t p).2) owner
    let saved := finish held reply
    let resumed := start saved next
    let done := finish resumed.2 answer
    let input := d.transcript ++ [.user first]
    let exchange := input ++ [.assistant reply]
    let wire := exchange ++ [.user next]
    saved.pending = none ∧ saved.disk.transcript = exchange ∧
    saved.disk.modelCalls = d.modelCalls + 1 ∧ saved.disk.journal = d.journal ++ [d.modelCalls + 1] ∧
    resumed.1 = .accepted ∧ done.requests = [input, wire] ∧ done.pending = none ∧
    done.disk.transcript = wire ++ [.assistant answer] ∧ done.disk.modelCalls = d.modelCalls + 2 ∧
    done.disk.journal = d.journal ++ [d.modelCalls + 1, d.modelCalls + 2] := by
  have held : (start {disk := d} first).2.pending.isSome = true := rfl
  simp only [contenders_unchanged _ contenders held]
  simp [start, Startup.openTask, finish]

@[coder_level 0] def changedFiles (before after : Disk) : Nat :=
  (before.transcript != after.transcript).toNat + (before.modelCalls != after.modelCalls).toNat +
    (before.journal != after.journal).toNat

@[coder_level 0] def exitCode : Startup.Result → Nat
  | .accepted => 0
  | .invalid => 1
  | .busy => 2

@[coder_level 4] def row (first contender reply next answer : Nat) : List Nat :=
  let owner := (start {} first).2
  let (result, held) := start owner contender
  let saved := finish held reply
  let done := finish (start saved next).2 answer
  [exitCode result, (result == .busy).toNat, changedFiles owner.disk held.disk,
   held.requests.length - owner.requests.length, saved.disk.modelCalls, done.disk.modelCalls,
   (done.requests.getLast?.getD []).length]

end Coder.SigilLease

-- The busy contender repeats the same prompt as the owner.
@[coder_level 4] def Coder.sigilLease : List (List Nat) := [SigilLease.row 10 10 30 40 50]
