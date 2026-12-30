import Coder.System.Levels
import Coder.Sigil.Progress
import Coder.Sigil.Queue

/-! One successful WebSocket per outer turn, with live steering only on the
first socket. Each tool reply finishes one silent fixture call. Time stays
at zero, so only the response threshold can cause a progress reminder. -/
namespace Coder.SigilJoint
open SigilProgress

@[coder_level 0] inductive Socket | acknowledged | continued | unacknowledged
  deriving DecidableEq

@[coder_level 1] def events (socket : Socket) : List Steering.Event :=
  let sends := SigilQueue.initial.2.map (fun _ => Steering.Event.send)
  match socket with
  | .acknowledged => sends ++ [.ack true, .ack false, .ack true]
  | .continued => SigilQueue.events
  | .unacknowledged => sends

@[coder_level 2] def chain (socket : Socket) := Steering.run (events socket)
@[coder_level 2] def steered (socket : Socket) := Steering.consumed (chain socket) true
def ordinary (socket : Socket) := (SigilQueue.drain 2 (Steering.returned (chain socket) true)).1

-- Wire positions distinguish the two As. Even accepted positions fall back
-- in original order if the server never starts a continuation.
theorem delivery (socket : Socket) :
    (steered socket, ordinary socket) =
      (if socket = .continued then ([0,2], [1]) else ([], [0,1,2])) ∧
    (steered socket ++ ordinary socket).Nodup ∧
    (steered socket ++ ordinary socket).length = SigilQueue.notes.length := by
  cases socket <;> decide

-- The visible "first reply" settles before the silent tool reply on the
-- same create. Each prior batch adds usage and resets the interval, not a
-- graph visit or request. The ordinary drain follows the tool output.
def beforeSecond (socket : Socket) : Trace :=
  let sent := send (progress true {})
  let prior := (chain socket).prior
  let reply := {sent with
    usage := sent.usage + prior.length + 1
    reminder := queued sent.reminder 0 (!prior.isEmpty)}
  let tool := completeTool true false reply
  {tool with reminder := queued tool.reminder 0 (!(ordinary socket).isEmpty)}

theorem drain_reset (socket : Socket) :
    beforeSecond socket =
      {visits := 1, requests := [0], tools := 1,
       usage := (chain socket).prior.length + 1, reminder := Progress.fresh 0} := by
  cases socket <;> rfl

-- Count *additional* silent tools so the first socket always ends in a tool.
def trace (socket : Socket) (more : Nat) :=
  run true false (more + 1) (List.replicate more false) (beforeSecond socket)

theorem accounting (socket : Socket) (more : Nat) :
    let t := trace socket more
    t.visits = more + 2 ∧ t.requests.length = t.visits ∧ t.tools = more + 1 ∧
    t.usage = t.visits + (chain socket).prior.length := by
  have h := outer_counts true false (more + 1) (List.replicate more false) (beforeSecond socket)
  simp only [trace, drain_reset, List.length_replicate, List.length_cons, List.length_nil,
    Bool.toNat_false, ite_self] at h ⊢
  omega

-- At a poll, i counts silent tools since the ordinary drain. Until the
-- budget is exhausted each posted note accounts for one full interval.
@[coder_invariant, coder_level 2] private def aligned (i : Nat) (s : Trace) : Prop :=
  let r := s.reminder
  s.journal.length = r.sent ∧ r.sent ≤ Progress.budget ∧ r.sent * Progress.threshold ≤ i ∧
    (r.sent < Progress.budget → i = r.sent * Progress.threshold + r.silent ∧
      r.silent ≤ Progress.threshold)

@[coder_level 0] def cumulative (i : Nat) := min (i / Progress.threshold) Progress.budget

@[coder_level 2] private theorem poll_step (i : Nat) (s : Trace) (h : aligned i s) :
    let p := progress true s
    p.journal.length = cumulative i ∧
      aligned (i + 1) (completeTool true false (exchange false p)) := by
  simp [aligned, cumulative, completeTool, exchange, send, progress, Progress.observe,
    Progress.poll, Progress.rules, Progress.blocks, Progress.threshold, Progress.delay,
    Progress.budget] at h ⊢
  split <;> by_cases early : s.reminder.silent < 5 <;> simp_all <;> omega

@[coder_level 2] private theorem silent_tail (more i : Nat) (s : Trace) (h : aligned i s) :
    let t := run true false (more + 1) (List.replicate more false) s
    t.requests = s.requests ++ (List.range' i (more + 1)).map cumulative ∧
    t.journal.length = cumulative (i + more) := by
  induction more generalizing i s with
  | zero =>
    have step := poll_step i s h
    change s.requests ++ [(progress true s).journal.length] = s.requests ++ [cumulative i] ∧ _
    exact ⟨by rw [step.1], step.1⟩
  | succ n ih =>
    have step := poll_step i s h
    let next := completeTool true false (exchange false (progress true s))
    have tail := ih (i + 1) next step.2
    rw [List.replicate_succ, run]
    have req : next.requests = s.requests ++ [cumulative i] := by
      change s.requests ++ [(progress true s).journal.length] = _
      rw [step.1]
    rw [req, List.append_assoc, show i + 1 + n = i + (n + 1) by omega] at tail
    exact tail

-- A continuation changes usage and note ownership, never this schedule.
theorem schedule (socket : Socket) (more : Nat) :
    let t := trace socket more
    t.requests = 0 :: (List.range (more + 1)).map cumulative ∧
    t.journal.length = cumulative more := by
  have h : aligned 0 (beforeSecond socket) := by
    rw [drain_reset]
    simp [aligned, Progress.fresh]
  simpa [trace, drain_reset, List.range_eq_range'] using silent_tail more 0 (beforeSecond socket) h

def row (socket : Socket) (more : Nat) :=
  let t := trace socket more
  [t.visits, t.requests.length, t.usage, t.tools, (steered socket).length,
    (ordinary socket).length, t.journal.length] ++ t.requests

def cases : List (List Nat) :=
  [row .acknowledged 4, row .acknowledged 5, row .continued 5, row .unacknowledged 10]

theorem boundaries : cases = [
    [6,6,6,5,0,3,0, 0,0,0,0,0,0],
    [7,7,7,6,0,3,1, 0,0,0,0,0,0,1],
    [7,7,8,6,2,1,1, 0,0,0,0,0,0,1],
    [12,12,12,11,0,3,2, 0,0,0,0,0,0,1,1,1,1,1,2]] := by rfl

end Coder.SigilJoint

def Coder.sigilJoint := SigilJoint.cases
