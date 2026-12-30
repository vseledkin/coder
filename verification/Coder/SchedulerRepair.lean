import Coder.System.Levels
/-! Sequential specification of the scheduler's atomic operations. The probe
also checks outcome invariants across racing threads; this is not a proof of
an OS scheduler or of all possible concurrent executions. -/
namespace Coder.SchedulerRepair

@[coder_level 0] abbrev Lease := Nat × Nat
@[coder_level 1] structure State where
  ready : List Lease := []
  running : List Lease := []
  retired : List Nat := []
  events : List Nat := []

@[coder_level 1] def add (s : State) (id : Nat) : State :=
  if (s.ready ++ s.running).any (·.1 == id) || s.retired.contains id then s
  else {s with ready := s.ready ++ [(id,1)]}

@[coder_level 1] def claim (s : State) : State :=
  match s.ready with
  | [] => s
  | t :: rest => {s with ready := rest, running := t :: s.running}

@[coder_level 1] def retry (s : State) (t : Lease) : State :=
  if s.running.contains t then
    {s with running := s.running.erase t, ready := s.ready ++ [(t.1,t.2+1)]}
  else s

@[coder_level 1] def settle (s : State) (id tag : Nat) : State :=
  { ready := s.ready.filter (·.1 != id), running := s.running.filter (·.1 != id),
    retired := id :: s.retired, events := s.events ++ [10*id+tag] }

@[coder_level 1] def cancel (s : State) (id : Nat) : State :=
  if (s.ready ++ s.running).any (·.1 == id) then settle s id 2 else s

@[coder_level 1] def finish (s : State) (t : Lease) : State :=
  if s.running.contains t then settle s t.1 1 else s

@[coder_level 1] def drain (s : State) : State := {s with events := []}

@[coder_level 1] theorem stale (s : State) (t : Lease) (h : t ∉ s.running) :
    finish s t = s ∧ retry s t = s := by simp [finish,retry,h]

theorem once (s : State) (id tag n : Nat) :
    finish (settle s id tag) (id,n) = settle s id tag := by
  have h : (id,n) ∉ (settle s id tag).running := by simp [settle]
  simp [finish, h]

theorem retired (s : State) (id tag : Nat) :
    add (drain (settle s id tag)) id = drain (settle s id tag) := by
  simp [add, drain, settle]

@[coder_level 1] def queue (ids : List Nat) := ids.foldl add ({} : State)
@[coder_level 0] def ids (s : State) := s.ready.map Prod.fst
def observations :=
  let a := claim (queue [4])
  let b := claim (retry a (4,1))
  let f := finish a (4,1)
  let c := cancel a 4
  let pair := claim (claim (queue [9,3]))
  [ids (add (queue [7]) 7), (claim (queue [9,3,8])).running.map Prod.fst,
   ids (cancel (queue [3,5,8]) 5), c.events, (finish b (4,1)).events,
   ids (retry (add a 8) (4,1)), (finish f (4,1)).events,
   [(cancel (queue [6]) 6).events.length, (drain (cancel (queue [6]) 6)).events.length],
   (finish (cancel pair 3) (9,1)).events, ids (add (drain c) 4),
   (finish b (4,2)).events, ids (retry b (4,1)),
   (cancel (queue []) 0).events, (cancel f 4).events,
   [(finish f (4,1)).events.length],
   [(finish c (4,1)).events.length, (cancel f 4).events.length]]
end Coder.SchedulerRepair

def Coder.schedulerRepair := Coder.SchedulerRepair.observations
