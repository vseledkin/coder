import Coder.System.ReturnDisplay

/-! Native return from a split negotiation, including an installed model
that was no longer offered at prepare. A successful refresh that installs
a new route must also configure the driver *before* the Leave guard.
Checks, post-recovery items, route and timeline are supplied observations
from the same acquisition; key equality alone cannot establish their origin. -/
namespace Coder.System.OfferLease
open LeaveLease HandoffReturn HandoffOptions

@[coder_level 3] def attempt (s : Refresh.State) (k : Lease.Key) (x : Refresh.Checks)
    (configured : Bool) (disk : List Nat) (req : LeaveGuard.Request) (z : HandoffPrompt.Result) :=
  if status s k x = .reloaded ∧ configured = false then none else exitAt s k x disk req z

variable {s : Refresh.State} {k : Lease.Key} {x : Refresh.Checks} {configured : Bool}
  {disk n : List Nat} {req : LeaveGuard.Request} {z : HandoffPrompt.Result} {r : Replay}
  {a : Case} {i : HandoffPrompt.Input} {d : HandoffPrompt.Draft} {es : List PermissionLoop.Event}

-- In particular no stability, successful prompt or intact transport premise.
@[coder_level 4] theorem joined {fd : LockIdentity.Identity} {c : Session.Config}
    {seed : GoalResume.Saved} (path : run a n i d es = some z)
    (reach : Reachable (Refresh.system fd c seed) s)
    (ledger : Refresh.Coherent s k (status s k x))
    (text : LeaveGuard.Coherent (idleInput s k x disk) n)
    (hit : attempt s k x configured disk req z = some r) (log : Option (List ReturnDisplay.Entry)) :
    let t := Refresh.updated s k (status s k x)
    (report a).outcome = .installed a.sid ∧
    PermissionLoop.Valid (HandoffOpen.route (evidence a) n a.sid) z.state ∧
    (status s k x = .reloaded → configured) ∧ s.gate = .checking k ∧
    Reachable (Refresh.system fd c seed) t ∧ t.gate = .ready k ∧
    t.lock.evidence = some (k,fd) ∧ t.localView k.process = ⟨s.lock.core.disk,false⟩ ∧
    t.lock.core.disk = s.lock.core.disk ∧ r.items = disk ∧ Consent req ∧
    ReturnDisplay.visible z (idleInput s k x disk) req log =
      some ⟨disk,ReturnDisplay.timeline log,LeaveGuard.command req⟩ := by
  intro t
  obtain ⟨selected,frame,valid⟩ := framed path
  unfold attempt at hit
  split at hit
  · contradiction
  · rename_i early
    obtain ⟨next,ready,key,view,same,items,yes⟩ := owned frame reach ledger text hit
    exact ⟨selected,valid,by grind,(guard frame hit).1,next,ready,key,view,same,items,yes,
      ReturnDisplay.sources frame text hit log⟩

@[coder_level 4] theorem replaced {b : Case} {m : List Nat} {j : HandoffPrompt.Input}
    {e : HandoffPrompt.Draft} {fs : List PermissionLoop.Event} {w : HandoffPrompt.Result}
    (one : run a n i d es = some z) (two : run b m j e fs = some w)
    (cut : idle z.state = idle w.state) (changed : x.revision = some false) :
    attempt s k x configured disk req z = attempt s k x configured disk req w := by
  unfold attempt
  rw [LeaveReload.erase (framed one).2.1 (framed two).2.1 cut changed]

@[coder_level 3] theorem disconnected (fd : LockIdentity.Identity) (seed : GoalResume.Saved) :
    let k : Lease.Key := ⟨6,1⟩
    let s := Refresh.claimed fd (Refresh.initial seed) k
    let req := LeaveChallenge.choose
    let result := run Controls.dropped [40] HandoffPrompt.Controls.edit (.typed 30) []
    let back := fun cfg pick => result.bind (attempt s k {revision := some false} cfg [45] pick)
    result.map (fun z => (z.state.phase,z.state.picker.prompts)) = some (.offline,[]) ∧
    back false req = none ∧ back true {req with leave := false} = none ∧
    back true req = some ⟨[45],some req.pick.row⟩ := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Coder.System.OfferLease
