import Coder.Connection
import Coder.System.Protected
import Coder.System.Refresh

/-! Explicit peer reconnect on direct Responses. `identity` names the full
connection (endpoint, protocol, credential selection and mode), not the
provider conversation or the selected model. No gateway rewriting here.
The record was re-read after a changed revision, with stable directory and
session identity. No unrelated configuration, meter or loading failure. -/
namespace Coder.System.Refresh
open GoalResume

@[coder_level 1] def reconnect (s : Connection.State) (r : Connection.Route) :=
  Connection.step s ⟨r,.explicitResume,true,true⟩

@[coder_level 1] def recheck (s t : Connection.State) : Checks :=
  {revision := some false,routePermits := decide (s.route.identity = t.route.identity)}

-- Same-service reconnect also rotates the provider conversation. This is
-- not a signal that the old service may continue after an endpoint switch.
theorem rotation (s : Connection.State) (r : Connection.Route) (force : Bool) :
    let t := reconnect s r
    t.epoch = s.epoch + 1 ∧ t.route = r ∧
    check force (recheck s t) =
      if s.route.identity = r.identity then .reloaded else .incompatible := by
  intro t
  have switch : t = {s with route := r, epoch := s.epoch + 1, items := if r.identity = s.route.identity then s.items else Connection.convert s.items} := by
    simp [t,reconnect,Connection.step,Connection.authorized]
  rw [switch]
  cases force <;> by_cases h : s.route.identity = r.identity <;> simp [recheck,check,reload,h]

variable (fd : LockIdentity.Identity) (c : Session.Config)

theorem redirected {s : State} {k : Lease.Key} (waiting : s.gate = .checking k)
    (old : Connection.State) (r : Connection.Route) (other : old.route.identity ≠ r.identity) :
    let x := recheck old (reconnect old r)
    let t := updated s k .incompatible
    Step fd c s (.refresh k x .incompatible) t ∧ t.lock = s.lock ∧
    ∀ key e, Step fd c t (.denied key e) t ∧ ∀ u, ¬ Step fd c t (.commit key e) u := by
  intro x t
  have result : check (s.localView k.process).force x = .incompatible :=
    (rotation old r _).2.2.trans (by simp [other])
  have step : Step fd c s (.refresh k x .incompatible) t := by
    unfold t; rw [← result]
    exact .refresh x waiting (by rw [result]; intro h; cases h)
  have deny := refused fd c step ⟨by decide,by decide⟩
  exact ⟨step,deny.1,deny.2.2.2.2⟩

theorem retained_route {s : State} {k : Lease.Key} (valid : Valid fd c s)
    (waiting : s.gate = .checking k) (old : Connection.State) (r : Connection.Route)
    (same : old.route.identity = r.identity) :
    let x := recheck old (reconnect old r)
    let t := updated s k .reloaded
    Step fd c s (.refresh k x .reloaded) t ∧
    (t.localView k.process).saved = s.lock.core.disk ∧
    ∀ e, ∃ u, Step fd c t (.commit k e) u ∧ u.lock.core.disk = restart c s.lock.core.disk e := by
  intro x t
  have result : check (s.localView k.process).force x = .reloaded :=
    (rotation old r _).2.2.trans (by simp [same])
  have ready := admit fd c valid waiting x .reloaded result (.inr rfl) (by intro h; cases h)
  exact ⟨ready.1,by simp [t,updated,State.put],ready.2.2.2.2⟩

-- A reload only makes the latest ledger available; it cannot turn a
-- previously unpriced recovery into room under a spending cap.
@[coder_level 4] theorem charged {src b p}
    (source : Reachable (Reservation.system c) (.held src b p)) (cut : Recovery.Cut)
    (prior : List Nat) (model : Nat) (matched : prior.length = src.bill.calls)
    {s t k a} (reach : Reachable (system fd c (Transfer.seed c src b p cut prior model)) s)
    (hit : Step fd c s (.commit k a) t) (limit : Nat) (cap : a.cap = some limit)
    (barrier : b.receipt.charge = none ∨ limit ≤ src.bill.cost + src.bill.extra +
        max (b.receipt.charge.getD 0) (b.receipt.quote.getD 0)) :
    s.lock.evidence = some (k,fd) ∧ t.lock.core.disk = s.lock.core.disk ∧
      prior ++ [model] <+: t.lock.core.disk.models := by
  obtain ⟨_,evidence,cache,post,_⟩ := latest fd c ((safe fd c _).reachable reach) hit
  let first := Transfer.seed c src b p cut prior model
  let proj := (projection fd c first).compose (LockIdentity.projection fd c first)
  have keep := Transfer.projected source cut prior model matched proj reach
  have stop : restart c s.lock.core.disk a = s.lock.core.disk := keep.2.2 a limit cap barrier
  rw [cache,stop] at post
  rw [post]
  exact ⟨evidence,rfl,keep.1⟩

@[coder_level 4] def row (graph redirect : Bool) :=
  let cfg := Session.fixture 100
  let fd := LockIdentity.Identity.mk 3 41
  let disk := paused graph 100
  let old : Connection.State := ⟨⟨10,.responses,0,false⟩,[.user 1,.call 2,.result 2],1,0,none⟩
  let target := {old.route with identity := if redirect then 11 else 10}
  let switched := reconnect old target
  let peer := Lease.Key.mk 9 1
  let mine := Lease.Key.mk 7 2
  let pay := Restart.mk graph 1 44 (some 1000000000) (billed .pause 1)
  let finish := Restart.mk graph 1 45 (some 1000000000) (billed .complete 1)
  let owner := updated (claimed fd (initial disk) peer) peer .current
  let wait := claimed fd (savedAfter cfg owner ⟨peer,disk⟩ pay) mine
  let before := wait.lock.core.disk
  let result := check (wait.localView mine.process).force (recheck old switched)
  let after := updated wait mine result
  let cache := (after.localView mine.process).saved
  let done := if after.gate == Gate.ready mine then restart cfg cache finish else before
  let posts := calls done - calls before
  let failed := decide (result = Outcome.incompatible)
  [graph.toNat,redirect.toNat,(switched.epoch != old.epoch).toNat,
    (switched.route.identity != old.route.identity).toNat,failed.toNat,failed.toNat,
    (posts == 0).toNat,posts,posts,posts,if posts == 0 then 0 else 100 - cache.state.goal.used,
    done.state.goal.used]

end Coder.System.Refresh

@[coder_level 4] def Coder.refreshIdentity := [false,true].flatMap fun graph =>
  [false,true].map (System.Refresh.row graph)
