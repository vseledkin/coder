import Coder.System.LeaseLoss
import Coder.System.AuthorityCases

/-! A saved grant controls restoration, not the live permission in a
second terminal. A successful peer removal is a separate store observation,
not an action of the old lock owner. Model only the change to the grant file;
no claim that a peer can take the lock from the current holder. -/
namespace Coder.System.Authority.PeerGrant
open Ownership

@[coder_level 2] def forget (c : Context) (s : Joint) : Joint :=
  let chat := s.env.shell
  let next := BashGrants.write chat.grants
    ⟨c.owner.root.record,s.env.route.route.identity,true,.revoke⟩
  {s with env := {s.env with shell := {chat with grants := next}}}

@[coder_level 2] def restore (c : Context) (s : Joint) (fingerprint : Nat) : Bool :=
  BashGrants.enabled s.env.shell.grants ⟨c.owner.root.record,fingerprint,true,.inheritGrant⟩

@[coder_level 1] def manual (s : Joint) (available : Bool) : Manual.Field → Bool
  | .granted => s.env.shell.active
  | .available => available
  | _ => false

variable {c : Context} {s : Joint}

@[coder_level 3] theorem local_only (ok : Valid c s) :
    Valid c (forget c s) ∧ (∀ id, restore c (forget c s) id = false) ∧
    (∀ g, Current c (forget c s) g ↔ Current c s g) ∧
    (∀ available, Manual.allows (manual (forget c s) available) Manual.runGuard = true ↔
      s.env.shell.active = true ∧ available = true) ∧
    (∀ x, launch (forget c s).writer x = launch s.writer x) := by
  refine ⟨ok,fun id => ?_,fun _ => Iff.rfl,fun _ => Manual.authorization _,fun _ => rfl⟩
  exact (BashGrants.revoked _ _ _ id).2

-- Once this writer has relinquished the lock, the live bit is not enough
-- to dispatch on its old lease, whether or not the saved record is removed.
@[coder_level 3] theorem relinquished {seed : GoalResume.Saved} {u t : Joint}
    {xs : List Event} {r : Option Policy} (reach : Reachable (system c seed) s)
    (w : Lease.Writer) (owns : s.env.lock.core.held = some w) (key : w.key = c.owner.lease)
    (drop : Step c s (.lock (.idle w.key) (.lease .abandoned) r) u)
    (run : Trace c seed u xs t) :
    (∀ id, restore c (forget c t) id = false) ∧ (∀ x, launch (forget c t).writer x = none) := by
  have ok := (safe c seed).reachable (run.reachable
    (Reachable.next (t := u) (e := Event.lock (.idle w.key) (.lease .abandoned) r) reach drop))
  exact ⟨(local_only ok).2.1,(release reach w owns key drop run).2⟩

open Cases in
@[coder_level 4] theorem parked :
    let free := LockIdentity.next ctx.owner.descriptor ctx.config pending.env.lock (.idle ctx.owner.lease)
    let old := refresh ctx pending {pending.env with lock := free}
    let other := LockIdentity.next ctx.owner.descriptor ctx.config free (.reclaim 9 (.path ctx.owner.descriptor))
    let now := refresh ctx old {old.env with lock := other}
    Reachable (system ctx disk) pending ∧
    Trace ctx disk pending [.lock (.idle ctx.owner.lease) (.lease .abandoned) (some none),
      .lock (.reclaim 9 (.path ctx.owner.descriptor)) (.lease (.acquired ⟨9,2⟩)) (some none)] now ∧
    restore ctx now g.route = true ∧ restore ctx (forget ctx now) g.route = false ∧
    (forget ctx now).env.shell.active = true ∧ launch (forget ctx now).writer x = none := by
  intro free old other now
  refine ⟨Cases.split.1,?_,rfl,rfl,rfl,rfl⟩
  exact .cons (t := old) ⟨rfl,rfl⟩ (.cons (t := now) ⟨rfl,rfl⟩ .nil)

end Coder.System.Authority.PeerGrant
