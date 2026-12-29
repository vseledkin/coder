import Coder.System.LeaveChallenge

/-! A changed revision at return discards the old in-memory transcript.
The two paths can have different parked contents and different external
permission histories. The sampled disk contents and validation inputs are
coupled; the peer is not assumed unable to write the workspace. -/
namespace Coder.System.LeaveReload
open LeaveGuard HandoffReturn LeaveLease

variable {a b : HandoffOpen.Attempt} {n m : List Nat} {z w : HandoffPrompt.Result}
  {s : Refresh.State} {k : Lease.Key} {x : Refresh.Checks} {disk : List Nat} {req : Request}

-- Compare two outcomes at the same decision point, including failures to
-- reload. Neither cache coherence hypothesis is needed for this projection.
@[coder_level 3] theorem discard (path : HandoffPrompt.Framed a n z)
    (changed : x.revision = some false) :
    exitAt s k x disk req z =
    if s.gate = .checking k ∧ idle z.state ∧ stop req = none ∧ status s k x = .reloaded
    then some ⟨disk,command req⟩ else none := by
  have old : status s k x ≠ .current := by
    intro cur
    have := (Refresh.current_iff _ _).mp cur
    grind
  unfold exitAt
  rw [projection path]
  unfold LeaveGuard.read idleInput
  simp only [status] at old ⊢
  split
  · split <;> simp_all <;> split <;> grind
  · simp_all

@[coder_level 4] theorem erase (left : HandoffPrompt.Framed a n z)
    (right : HandoffPrompt.Framed b m w) (cut : idle z.state = idle w.state)
    (changed : x.revision = some false) (s : Refresh.State) (k : Lease.Key)
    (disk : List Nat) (req : Request) :
    exitAt s k x disk req z = exitAt s k x disk req w := by
  rw [discard left changed,discard right changed,cut]

-- Successful return after revision change refreshes the ledger and loads
-- the disk transcript under the same key. Obtain both coherence implications
-- by ruling out the metadata fast path, not by assuming matching caches.
@[coder_level 3] theorem repair {fd : LockIdentity.Identity} {c : Session.Config}
    {seed : GoalResume.Saved} {r : Replay} (path : HandoffPrompt.Framed a n z)
    (reach : Reachable (Refresh.system fd c seed) s) (changed : x.revision = some false)
    (hit : exitAt s k x disk req z = some r) :
    let t := Refresh.updated s k .reloaded
    Reachable (Refresh.system fd c seed) t ∧ t.gate = .ready k ∧
    t.lock.evidence = some (k,fd) ∧ t.localView k.process = ⟨s.lock.core.disk,false⟩ ∧
    t.lock.core.disk = s.lock.core.disk ∧ r.items = disk ∧ Consent req := by
  have out : status s k x = .reloaded := by
    rw [discard path changed] at hit
    split at hit
    · exact ‹_ ∧ _ ∧ _ ∧ _›.2.2.2
    · contradiction
  have no : status s k x ≠ .current := by simp [out]
  rw [← out]
  exact owned path reach (fun h => (no h).elim) (fun h => (no h).elim) hit

namespace Controls
open HandoffOpen.Controls (choice)
open HandoffPrompt.Controls (edit replies)
open LeaveChallenge (choose)

-- With no changed revision the same ledger and disk sample do not justify
-- erasing both old texts. The stale transcript violates fast-path coherence.
@[coder_level 3] def readBack (fd : LockIdentity.Identity) (seed : GoalResume.Saved)
    (old : List Nat) (x : Refresh.Checks) (events : List PermissionLoop.Event) :=
  let k : Lease.Key := ⟨6,1⟩
  let s := Refresh.claimed fd (Refresh.initial seed) k
  (HandoffPrompt.run choice old edit (.typed 30) events).bind (exitAt s k x [45] choose)

@[coder_level 3] theorem compare (fd : LockIdentity.Identity) (seed : GoalResume.Saved) :
    let altered : Refresh.Checks := {revision := some false}
    let ready := [PermissionLoop.Event.report false,.finish]
    let ask := readBack fd seed
    let result := some (Replay.mk [45] (some choose.pick.row))
    ask [20] altered replies = result ∧ ask [45] altered ready = result ∧
    ask [20] {} replies ≠ ask [45] {} ready ∧
    ask [20] {altered with routePermits := false} replies = none ∧
    ask [45] {altered with sameCwd := false} ready = none := by
  exact ⟨rfl,rfl,by change some (Replay.mk [20] (some choose.pick.row)) ≠ some (Replay.mk [45] (some choose.pick.row)); simp,rfl,rfl⟩
end Controls
end Coder.System.LeaveReload
