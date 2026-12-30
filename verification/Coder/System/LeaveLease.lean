import Coder.System.HandoffReturn

/-! The same refresh check must enable both the native ledger and transcript.
The metadata fast path needs two distinct coherence assumptions. The transcript
is not a field of GoalResume.Saved, and equal ledgers do not imply equal text. -/
namespace Coder.System.LeaveLease
open HandoffReturn

@[coder_level 2] def idleInput (s : Refresh.State) (k : Lease.Key) (x : Refresh.Checks)
    (disk : List Nat) : LeaveGuard.Idle := ⟨(s.localView k.process).force,x,disk⟩

@[coder_level 2] def status (s : Refresh.State) (k : Lease.Key) (x : Refresh.Checks) :=
  Refresh.check (s.localView k.process).force x

-- A stale key cannot borrow the gate of a later acquisition, even for
-- the same process. This edge only inspects the native model command.
@[coder_level 3] def exitAt (s : Refresh.State) (k : Lease.Key) (x : Refresh.Checks)
    (disk : List Nat) (req : LeaveGuard.Request) (z : HandoffPrompt.Result) : Option Replay :=
  if s.gate = .checking k then replay z (idleInput s k x disk) req else none

variable {s : Refresh.State} {k : Lease.Key} {x : Refresh.Checks} {disk n : List Nat}
  {req : LeaveGuard.Request} {a : HandoffOpen.Attempt} {z : HandoffPrompt.Result}
  {r : Replay} {fd : LockIdentity.Identity} {c : Session.Config} {seed : GoalResume.Saved}

@[coder_level 3] theorem guard (path : HandoffPrompt.Framed a n z)
    (hit : exitAt s k x disk req z = some r) :
    s.gate = .checking k ∧ (Refresh.updated s k (status s k x)).gate = .ready k ∧
    Consent req ∧ LeaveGuard.read (idleInput s k x disk) n = some r.items := by
  unfold exitAt at hit
  split at hit
  · rename_i wait
    obtain ⟨_,yes,read,_⟩ := (exact_replay path _ _ _).mp hit
    refine ⟨wait,?_,yes,read⟩
    unfold status; unfold LeaveGuard.read idleInput at read
    simp only at read
    cases h : Refresh.check (s.localView k.process).force x <;> simp [h,Refresh.updated,Refresh.State.put] at read ⊢
  · contradiction

@[coder_level 3] theorem owned (path : HandoffPrompt.Framed a n z)
    (reach : Reachable (Refresh.system fd c seed) s)
    (ledger : Refresh.Coherent s k (status s k x))
    (text : LeaveGuard.Coherent (idleInput s k x disk) n)
    (hit : exitAt s k x disk req z = some r) :
    let t := Refresh.updated s k (status s k x)
    Reachable (Refresh.system fd c seed) t ∧ t.gate = .ready k ∧
    t.lock.evidence = some (k,fd) ∧ t.localView k.process = ⟨s.lock.core.disk,false⟩ ∧
    t.lock.core.disk = s.lock.core.disk ∧ r.items = disk ∧ Consent req := by
  intro t
  obtain ⟨wait,ready,yes,read⟩ := guard path hit
  have next : Reachable (Refresh.system fd c seed) t :=
    .next (e := Refresh.Event.refresh k x (status s k x)) reach (Refresh.Step.refresh (fd := fd) (c := c) x wait ledger)
  have valid : Refresh.Valid fd c t := (Refresh.safe fd c seed).reachable next
  have owner := valid.2.1
  change t.gate = _ at ready
  rw [ready] at owner
  have same : t.lock.core.disk = s.lock.core.disk := by
    unfold t; cases status s k x <;> rfl
  refine ⟨next,ready,?_,by rw [← same]; exact valid.2.2 k ready,same,
    (LeaveGuard.latest text read).1,yes⟩
  rw [valid.1.2]
  cases h : t.lock.core.held with
  | none => simp [h,Refresh.Gate.owner] at owner
  | some w =>
    have eq : k = w.key := by simpa [h,Refresh.Gate.owner] using owner
    simp [eq]

@[coder_level 3] theorem stale (h : s.gate ≠ .checking k) (x : Refresh.Checks)
    (disk : List Nat) (req : LeaveGuard.Request) (z : HandoffPrompt.Result) :
    exitAt s k x disk req z = none := by simp [exitAt,h]

end Coder.System.LeaveLease
