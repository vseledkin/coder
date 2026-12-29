import Coder.System.Fork
import Coder.System.LockIdentity
import Coder.System.VisitTrail

/-! Owner coordinates for one serialized foreground selection. Names of
objects and epochs are logical witnesses; a checkpoint number, path, trace
label, provider call ID or process number alone is never a capability. -/
namespace Coder.System.Ownership

@[coder_level 0] structure Workspace where
  host : Nat
  cwd : Nat
  directory : LockIdentity.Identity
  deriving DecidableEq

@[coder_level 0] structure Root where
  store : Nat
  record : Nat
  directory : LockIdentity.Identity
  deriving DecidableEq

-- A goal metadata edit need not change the transcript checkpoint. A new
-- selection can use the same record, lock descriptor and loaded contents.
@[coder_level 1] structure Binding where
  workspace : Workspace
  root : Root
  lease : Lease.Key
  descriptor : LockIdentity.Identity
  load : Nat
  conversation : Nat
  deriving DecidableEq

@[coder_level 1] structure Grant where
  binding : Binding
  epoch : Nat
  route : Nat
  tools : Bool
  deriving DecidableEq

-- The logical question freezes its turn and optional VM producer. On the
-- single-call profile the lifecycle issue names the goal turn. It does not
-- name a meter turn, graph visit, HTTP exchange or controller iteration.
@[coder_level 1] structure Question where
  grant : Grant
  turn : Lifecycle.Key
  invocation : Nat
  visit : Option VisitTrail.Visit
  occurrence : Nat
  deriving DecidableEq

@[coder_level 0] structure Exchange where
  request : Question
  ordinal : Nat
  channel : Nat
  deriving DecidableEq

@[coder_level 1] structure Answer where
  source : Exchange
  basis : Nat
  stamp : Nat
  timestamp : Nat
  payload : Session.Receipt
  tools : List Nat

-- Indices distinguish even repeated external call IDs. This is a slot
-- address, not evidence of consent or of execution of the named tool.
@[coder_level 0] structure Slot where
  source : Exchange
  stamp : Nat
  index : Nat
  deriving DecidableEq

@[coder_level 0] def slot (r : Answer) (i : Fin r.tools.length) : Slot := ⟨r.source,r.stamp,i.val⟩

@[coder_level 1] theorem separate (r : Answer) (i j : Fin r.tools.length) :
    slot r i = slot r j ↔ i = j := by simp [slot,Fin.ext_iff]

-- A new physical try is legal only after explicit refusal. Unknown
-- outcomes and completed returns are distinct retained obligations.
@[coder_level 1] inductive Channel where
  | ready
  | waiting (x : Exchange)
  | uncertain (x : Exchange)
  | due (r : Answer)

@[coder_level 1] structure Open where
  question : Question
  refused : List Exchange := []
  channel : Channel := .ready

@[coder_level 1] structure Selection where
  binding : Binding
  checkpoint : Nat
  epoch : Nat
  policy : Option (Nat × Bool)

@[coder_level 1] def authority (a : Selection) : Option Grant :=
  a.policy.map fun (route,tools) => ⟨a.binding,a.epoch,route,tools⟩

-- Every authority change, including regrant of equal flags, rotates the
-- effect epoch. This is not the rule for settling an existing obligation.
@[coder_level 1] def rotate (a : Selection) (policy : Option (Nat × Bool)) : Selection :=
  {a with epoch := a.epoch + 1, policy}

@[coder_level 1] def bills (xs : List Answer) : Accounting.Ledger :=
  xs.foldl (fun b r => Accounting.record b r.payload.call) {}

end Coder.System.Ownership

namespace Coder.System

-- One selected writer and its durable prefix. Branches are distinct
-- values; the store and selection scheduler are not atomic fields here.
@[coder_level 3] structure State where
  selection : Ownership.Selection
  goal : AccountedGoal.Joint
  journal : List Ownership.Answer
  outstanding : Option Ownership.Open

namespace Ownership

@[coder_level 2] def Bound (s : State) (q : Question) : Prop :=
  q.grant.binding = s.selection.binding ∧ q.grant.epoch ≤ s.selection.epoch ∧
  q.turn = Lifecycle.key s.goal.localState ∧
  (∀ v, q.visit = some v → v.key = ⟨s.selection.binding.root.record,q.invocation⟩) ∧
  (q.grant.epoch = s.selection.epoch → authority s.selection = some q.grant)

-- This is the next ordinal, not a channel match. Responses use the full waiting exchange.
@[coder_level 1] def Current (p : Open) (x : Exchange) : Prop :=
  x.request = p.question ∧ x.ordinal = p.refused.length

@[coder_level 2] def Linked (s : State) (p : Open) : Prop :=
  Bound s p.question ∧ s.goal.localState.pending = true ∧
  p.question.occurrence = s.journal.length ∧
  p.refused.map Exchange.ordinal = List.range p.refused.length ∧
  (∀ x ∈ p.refused, x.request = p.question) ∧
  match p.channel with
  | .ready => True
  | .waiting x | .uncertain x => Current p x
  | .due r => Current p r.source ∧ r.stamp ∉ s.journal.map Answer.stamp

@[coder_invariant, coder_level 3] def Coherent (s : State) : Prop :=
  AccountedGoal.Valid s.selection.binding.root.record s.goal ∧
  s.goal.meter.bill = bills s.journal ∧ (s.journal.map Answer.stamp).Nodup ∧
  match s.outstanding with
  | none => s.goal.localState.pending = false
  | some p => Linked s p

@[coder_level 3] def initial (a : Selection) : State :=
  ⟨a,AccountedGoal.start a.binding.root.record,[],none⟩

@[coder_level 3] theorem start (a : Selection) : Coherent (initial a) :=
  ⟨AccountedGoal.initial _,rfl,.nil,rfl⟩

@[coder_level 2] def change (s : State) (policy : Option (Nat × Bool)) : State :=
  {s with selection := rotate s.selection policy}

@[coder_level 3] theorem renew {s : State} (h : Coherent s) (policy : Option (Nat × Bool)) :
    let t := change s policy
    Coherent t ∧ t.outstanding = s.outstanding ∧ t.journal = s.journal ∧
    ∀ p, s.outstanding = some p → authority t.selection ≠ some p.question.grant := by
  intro t
  rcases s with ⟨a,g,j,_|p⟩
  · exact ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,rfl,rfl,by simp⟩
  have l : Linked ⟨a,g,j,some p⟩ p := h.2.2.2
  obtain ⟨eq,le,key,visit,_⟩ := l.1
  refine ⟨⟨h.1,h.2.1,h.2.2.1,⟨⟨eq,Nat.le.step le,key,visit,fun h => False.elim ((Nat.ne_of_lt (Nat.lt_succ_of_le le)) h)⟩,l.2⟩⟩,rfl,rfl,?_⟩
  rintro q e; cases e
  intro yes
  have epoch := congrArg (Option.map Grant.epoch) yes
  change p.question.grant.epoch ≤ a.epoch at le
  cases policy <;> simp [authority,t,change,rotate] at epoch <;> omega

end Ownership
end Coder.System
