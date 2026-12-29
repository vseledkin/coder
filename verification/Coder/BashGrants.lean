import Coder.System.Levels
import Coder.Journal
import Coder.Manual

/- Separate terminal consent from editable session state. The storage boundary
   supplies a local session key and the identity of its folder and connection.
   Missing grants and mismatching identities cannot authorize an implicit open. -/
namespace Coder.BashGrants

@[coder_level 0] abbrev Grants := Nat → Option Nat
@[coder_level 0] inductive Choice | inheritGrant | allow | revoke
  deriving DecidableEq

@[coder_level 1] structure Selection where
  key : Nat
  identity : Nat
  eligible : Bool := true
  choice : Choice := .inheritGrant

@[coder_level 1] def write (g : Grants) (s : Selection) : Grants := fun k =>
  if s.eligible && k == s.key then match s.choice with
    | .allow => some s.identity
    | .revoke => none
    | .inheritGrant => g k
  else g k

@[coder_level 1] def enabled (g : Grants) (s : Selection) : Bool :=
  match s.choice with
  | .allow => true
  | .revoke => false
  | .inheritGrant => s.eligible && g s.key == some s.identity

@[coder_level 1] theorem restore_iff (g : Grants) (k id : Nat) (eligible : Bool) :
    enabled g ⟨k,id,eligible,.inheritGrant⟩ = true ↔ eligible = true ∧ g k = some id := by
  simp [enabled]

theorem remember (g : Grants) (k id : Nat) :
    enabled (write g ⟨k,id,true,.allow⟩) ⟨k,id,true,.inheritGrant⟩ = true := by
  simp [enabled, write]

theorem revoked (g : Grants) (k oldId id : Nat) :
    enabled g ⟨k,oldId,true,.revoke⟩ = false ∧
    enabled (write g ⟨k,oldId,true,.revoke⟩) ⟨k,id,true,.inheritGrant⟩ = false := by
  simp [enabled, write]

@[coder_level 1] theorem headless (g : Grants) (k id : Nat) (c : Choice) :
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
@[coder_level 3] theorem shell_agrees (g : Grants) (s : Selection) (j : Journal.State) :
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

-- The live permission is separate from the durable grant. A dialog is only
-- reachable in an idle full-screen terminal without the --no-bash lock.
@[coder_level 1] structure Chat where
  grants : Grants
  active : Bool

@[coder_level 1] def menu (c : Chat) (k id : Nat) (eligible unlocked stored : Bool) (pick : Option Bool) : Chat :=
  match pick with
  | none => c
  | some on =>
    if !unlocked || (on && c.active) then c
    else if eligible && !stored then ⟨c.grants, false⟩
    else ⟨write c.grants ⟨k,id,eligible,if on then .allow else .revoke⟩, on⟩

@[coder_level 1] theorem no_consent (c : Chat) (k id : Nat) (eligible unlocked stored : Bool) (pick : Option Bool)
    (blocked : unlocked = false ∨ pick = none ∨ (pick = some true ∧ c.active = true)) :
    menu c k id eligible unlocked stored pick = c := by
  rcases blocked with h|h|h
  · cases pick <;> simp [menu, h]
  · rw [h]; rfl
  · simp [menu, h.1, h.2]

-- Explicit Disable is a revocation even if a failed removal has already
-- turned off the live session. It must not depend on the old identity.
theorem repair (c : Chat) (k id nextId : Nat) :
    let failed := menu c k id true true false (some false)
    let off := menu failed k id true true true (some false)
    failed.active = false ∧ failed.grants = c.grants ∧ off.active = false ∧
      enabled off.grants ⟨k,nextId,true,.inheritGrant⟩ = false ∧
      menu off k id true true true (some false) = off := by
  simp [menu, enabled, write]
  funext other
  by_cases h : other = k <;> simp [write,h]

@[coder_level 1] theorem failed_change (c : Chat) (k id : Nat) (on : Bool) (changed : on ≠ c.active) :
    menu c k id true true false (some on) = ⟨c.grants,false⟩ := by
  cases on <;> simp [menu, Ne.symm changed]

theorem change_persists (c : Chat) (k id : Nat) (on : Bool) (changed : on ≠ c.active) :
    let next := menu c k id true true true (some on)
    next.active = on ∧ enabled next.grants ⟨k,id,true,.inheritGrant⟩ = on := by
  cases on <;> simp [menu, Ne.symm changed, enabled, write]

@[coder_level 1] theorem other_chats (c : Chat) (k id other : Nat) (eligible unlocked stored : Bool)
    (pick : Option Bool) (different : other ≠ k) :
    (menu c k id eligible unlocked stored pick).grants other = c.grants other := by
  cases pick with
  | none => rfl
  | some on =>
    simp only [menu]
    split
    · rfl
    · split <;> simp [write, different]

@[coder_level 3] private def observeMenu (c : Chat) :=
  let env : Manual.Field → Bool := fun f => match f with
    | .granted => c.active
    | .available => true
    | _ => false
  [c.active.toNat, c.active.toNat, (Manual.allows env Manual.runGuard).toNat,
    (c.grants 0).isSome.toNat]

@[coder_level 3] def menuRuns :=
  let resume (c : Chat) : Chat := ⟨c.grants,enabled c.grants ⟨0,0,true,.inheritGrant⟩⟩
  let start := menu ⟨fun _ => none,false⟩ 0 0 true true true none
  let granted := menu start 0 0 true true true (some true)
  let kept := menu granted 0 0 true true true none
  let restored := resume kept
  let off := menu restored 0 0 true true true (some false)
  let locked := menu (resume off) 0 0 true false true (some true)
  [start,granted,kept,restored,off,resume off,locked].map observeMenu

def repairRuns :=
  let start := menu ⟨fun _ => none,false⟩ 0 0 true true true (some true)
  let disable (c : Chat) (stored : Bool) := menu c 0 0 true true stored (some false)
  let failed := disable start false
  let removed := disable failed true
  let again := disable removed true
  let resumed := {again with active := enabled again.grants ⟨0,0,true,.inheritGrant⟩}
  [failed,removed,again,resumed].map fun c => [c.active.toNat,(c.grants 0).isSome.toNat]

end Coder.BashGrants
