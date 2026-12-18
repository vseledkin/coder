import Coder.Journal
import Coder.Manual

/- Separate terminal consent from editable session state. The storage boundary
   supplies a local session key and the identity of its folder and connection.
   Missing grants and mismatching identities cannot authorize an implicit open. -/
namespace Coder.BashGrants

abbrev Grants := Nat → Option Nat
inductive Choice | inheritGrant | allow | revoke
  deriving DecidableEq

structure Selection where
  key : Nat
  identity : Nat
  eligible : Bool := true
  choice : Choice := .inheritGrant

def write (g : Grants) (s : Selection) : Grants := fun k =>
  if s.eligible && k == s.key then match s.choice with
    | .allow => some s.identity
    | .revoke => none
    | .inheritGrant => g k
  else g k

def enabled (g : Grants) (s : Selection) : Bool :=
  match s.choice with
  | .allow => true
  | .revoke => false
  | .inheritGrant => s.eligible && g s.key == some s.identity

theorem restore_iff (g : Grants) (k id : Nat) (eligible : Bool) :
    enabled g ⟨k,id,eligible,.inheritGrant⟩ = true ↔ eligible = true ∧ g k = some id := by
  simp [enabled]

theorem remember (g : Grants) (k id : Nat) :
    enabled (write g ⟨k,id,true,.allow⟩) ⟨k,id,true,.inheritGrant⟩ = true := by
  simp [enabled, write]

theorem revoked (g : Grants) (k oldId id : Nat) :
    enabled g ⟨k,oldId,true,.revoke⟩ = false ∧
    enabled (write g ⟨k,oldId,true,.revoke⟩) ⟨k,id,true,.inheritGrant⟩ = false := by
  simp [enabled, write]

theorem headless (g : Grants) (k id : Nat) (c : Choice) :
    enabled g ⟨k,id,false,c⟩ = decide (c = .allow) ∧ write g ⟨k,id,false,c⟩ = g := by
  constructor
  · cases c <;> rfl
  · funext other
    simp [write]

theorem isolation (g : Grants) (k : Nat) (events : List Selection)
    (others : ∀ s ∈ events, s.key ≠ k) : events.foldl write g k = g k := by
  induction events generalizing g with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.forall_mem_cons] at others
    rw [List.foldl_cons, ih _ others.2]
    simp [write, Ne.symm others.1]

-- The journal and manual shell receive the same effective permission, not
-- historical agent flags. Recovering a pending tool never executes it.
theorem shell_agrees (g : Grants) (s : Selection) (j : Journal.State) :
    let grant := enabled g s
    let env : Manual.Field → Bool := fun f => match f with
      | .granted => grant
      | .available => true
      | _ => false
    Manual.allows env Manual.runGuard = (Journal.step j (.resume grant)).permission := by
  simp [Manual.allows, Manual.runGuard, Journal.permission_on_resume]

theorem no_replay (g : Grants) (s : Selection) (j : Journal.State)
    (pending : j.slot = .pending ∨ j.slot = .launched) (events : List Journal.Event) :
    (events.foldl Journal.step (Journal.step j (.resume (enabled g s)))).executions = j.executions :=
  Journal.no_replay j pending _ events

-- Observe both the model's tool list and the terminal indicator. Headless
-- cases have no indicator. The fork and new session have distinct keys.
def trace (g : Grants) : List Selection → List (List Nat)
  | [] => []
  | s :: rest =>
    let permission := enabled g s
    [permission.toNat, (permission && s.eligible).toNat] :: trace (write g s) rest

def runs := trace (fun _ => none) [
  ⟨0,0,true,.allow⟩, ⟨0,0,true,.inheritGrant⟩, ⟨0,0,true,.inheritGrant⟩,
  ⟨0,0,false,.inheritGrant⟩, ⟨0,0,false,.inheritGrant⟩,
  ⟨1,1,true,.inheritGrant⟩, ⟨2,2,true,.inheritGrant⟩, ⟨0,0,true,.inheritGrant⟩,
  ⟨0,0,true,.revoke⟩, ⟨0,0,true,.inheritGrant⟩, ⟨0,0,true,.allow⟩, ⟨0,0,true,.inheritGrant⟩]

end Coder.BashGrants
