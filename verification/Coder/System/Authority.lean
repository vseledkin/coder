import Coder.Connection
import Coder.Trust
import Coder.System.OwnerFrames

/-! A serialized terminal selection. The canonical path and connection fingerprint
are environment inputs. A project-bearing payload needs visibility of that
project; a plain payload does not. Tool exposure is a separate consent check.
The lock is the live descriptor sample, not a claim about later path lookups. -/
namespace Coder.System.Authority
open Ownership

@[coder_level 1] structure Context where
  owner : Binding
  projectKey : String
  projectPayload : Bool
  config : Session.Config

@[coder_level 2] structure Environment where
  lock : LockIdentity.State
  trust : Trust.Table
  route : Connection.State
  shell : BashGrants.Chat

@[coder_level 3] structure Joint where
  env : Environment
  writer : State

@[coder_level 2] def held (c : Context) (e : Environment) : Bool :=
  e.lock.evidence == some (c.owner.lease,c.owner.descriptor)

@[coder_level 2] def visible (c : Context) (e : Environment) : Bool :=
  !c.projectPayload || Trust.visible e.trust c.projectKey

@[coder_level 3] def policy (c : Context) (e : Environment) : Option (Nat × Bool) :=
  if held c e && visible c e then some (e.route.route.identity,e.shell.active) else none

@[coder_invariant, coder_level 3] def Valid (c : Context) (s : Joint) : Prop :=
  Coherent s.writer ∧ LockIdentity.Valid c.owner.descriptor c.config s.env.lock ∧
  s.writer.selection.binding = c.owner ∧ s.writer.selection.policy = policy c s.env

-- A semantic requirement phrased without the evaluator, including the actual
-- lease holder rather than merely the selection's stored key.
@[coder_level 3] def Current (c : Context) (s : Joint) (g : Grant) : Prop :=
  g.binding = c.owner ∧ g.epoch = s.writer.selection.epoch ∧
  s.env.lock.core.held.map Lease.Writer.key = some c.owner.lease ∧
  (c.projectPayload = true → s.env.trust c.projectKey = some "trusted") ∧
  g.route = s.env.route.route.identity ∧ g.tools = s.env.shell.active

variable {c : Context} {s : Joint} {g : Grant}

@[coder_level 3] theorem current_iff (ok : Valid c s) :
    authority s.writer.selection = some g ↔ Current c s g := by
  have own : held c s.env = true ↔
      s.env.lock.core.held.map Lease.Writer.key = some c.owner.lease := by
    simp only [held,beq_iff_eq,ok.2.1.2]
    cases s.env.lock.core.held <;> simp
  have project : visible c s.env = true ↔
      (c.projectPayload = true → s.env.trust c.projectKey = some "trusted") := by
    cases p : c.projectPayload <;> simp [visible,p,Trust.visible,Trust.explicit_only]
  unfold authority
  rw [ok.2.2.2,ok.2.2.1]
  unfold policy
  split
  · rename_i yes
    obtain ⟨live,read⟩ := Bool.and_eq_true_iff.mp yes
    cases g
    simp only [Option.map_some,Option.some.injEq,Grant.mk.injEq,Current]
    exact ⟨fun h => ⟨h.1.symm,h.2.1.symm,own.mp live,project.mp read,h.2.2.1.symm,h.2.2.2.symm⟩,fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.2.2.1.symm,h.2.2.2.2.2.symm⟩⟩
  · rename_i no
    simp only [Bool.and_eq_true,own,project] at no
    exact iff_of_false (by simp) (fun h => no ⟨h.2.2.1,h.2.2.2.1⟩)

-- Authentication of a terminal event is an input assumption. Data bearing
-- the same decoded command can never enter a consent-changing transition.
@[coder_level 0] inductive Origin where
  | terminal | graph | model | tool | paste | recovered
  deriving DecidableEq

@[coder_level 1] inductive Choice where
  | trust (allow : Bool)
  | shell (stored : Bool) (on : Bool)
  | switch (a : Connection.Attempt)

-- An eligible, unlocked terminal. Explicit disable still attempts to repair
-- the durable grant after a failed removal. Route adoption drops live consent
-- rather than carrying it to a different connection.
@[coder_level 2] def decideAt (c : Context) (e : Environment) : Choice → Environment
  | .trust b => {e with trust := Trust.record e.trust c.projectKey b}
  | .shell stored on =>
    {e with shell := BashGrants.menu e.shell c.owner.root.record e.route.route.identity true true stored (some on)}
  | .switch a =>
    let r := Connection.step e.route a
    {e with route := r, shell := if r.route.identity = e.route.route.identity then e.shell else {e.shell with active := false}}

@[coder_level 3] def refresh (c : Context) (s : Joint) (e : Environment) : Joint :=
  ⟨e,change s.writer (policy c e)⟩

-- Even a redundant authenticated resample retires the old epoch. This is a
-- conservative monitor, not a claim that Rust advances a generation on a no-op.
@[coder_level 3] def consent (c : Context) (s : Joint) (o : Origin) (a : Choice) : Joint :=
  if o = .terminal ∧ held c s.env = true then refresh c s (decideAt c s.env a) else s

@[coder_level 3] theorem data_only (c : Context) (s : Joint) (o : Origin) (a : Choice)
    (untrusted : o ≠ .terminal) : consent c s o a = s := by simp [consent,untrusted]

@[coder_level 3] theorem refreshed (ok : Valid c s) {e : Environment}
    (lock : LockIdentity.Valid c.owner.descriptor c.config e.lock) :
    Valid c (refresh c s e) ∧ (refresh c s e).writer.outstanding = s.writer.outstanding ∧
    (refresh c s e).writer.journal = s.writer.journal ∧
    ∀ x, launch (refresh c s e).writer x = none :=
  ⟨⟨(renew ok.1 _).1,lock,ok.2.2.1,rfl⟩,rfl,rfl,revoked ok.1 _⟩

@[coder_level 3] theorem maintained (ok : Valid c s) (o : Origin) (a : Choice) :
    Valid c (consent c s o a) := by
  unfold consent
  split
  · apply (refreshed ok _).1
    cases a <;> exact ok.2.1
  · exact ok

end Coder.System.Authority
