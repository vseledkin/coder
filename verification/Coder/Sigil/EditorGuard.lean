import Coder.System.Levels
import Coder.Sigil.Editor
import Coder.Sigil.Authority
import Coder.Hooks

/-! Admission and loss of authority for an editor-owned session. The host
observes identities at discrete boundaries; this does not model OS confinement
or changes after the last check. A consent flag covers one connection. -/
namespace Coder.SigilEditorGuard
open SigilWorkspace

@[coder_level 1] structure Request extends SigilSession.Request where
  agent : Bool := true
  mcp : Bool := false
  validNames : Bool := true
  declared : Bool := true
  denyBash : Bool := false

@[coder_level 1] def select (r : Request) : Grant :=
  attenuate (if r.agent && r.reviewed && r.oneHost && r.full && r.responses &&
    (0 < r.limit && r.limit ≤ 65536) && r.bash && !r.denyBash &&
    (!r.editorTools || (r.mcp && r.validNames)) then .workspace else .none) r.declared

@[coder_level 1] theorem consent (r : Request) : select r = .workspace ↔
    r.declared ∧ r.agent ∧ r.reviewed ∧ r.oneHost ∧ r.full ∧ r.responses ∧
    0 < r.limit ∧ r.limit ≤ 65536 ∧ r.bash ∧ ¬r.denyBash ∧
    (¬r.editorTools ∨ (r.mcp ∧ r.validNames)) := by
  unfold select attenuate
  cases h : r.editorTools <;> split <;> simp_all [and_assoc]

@[coder_level 0] def agent : Request := {bash := true}
@[coder_level 0] def registered : Request := {agent with mcp := true, editorTools := true}

@[coder_level 0] def denied : List Request := [
  {}, {mcp := true}, {agent with agent := false, mcp := true}, {agent := false, mcp := true},
  {agent with reviewed := false}, {agent with oneHost := false}, {agent with denyBash := true},
  {agent with full := false}, {agent with limit := 65537}, {agent with editorTools := true},
  {registered with validNames := false}]

@[coder_level 1] theorem denied_all : ∀ r ∈ denied, select r = .none := by decide

-- The marker represents the published names, removed names and live socket,
-- not merely the spelling of a server. Absent/corrupt observations cannot match.
@[coder_level 0] structure Identity where
  sid : Nat
  project : Nat
  directory : Nat
  marker : Nat
  deriving DecidableEq

@[coder_level 1] def current (r : Request) (held : Identity) (seen : Option Identity) :=
  dispatch (select r) (if seen = some held then select r else .none)

@[coder_level 1] theorem same_owner (r : Request) (held : Identity) (seen : Option Identity) :
    current r held seen = .workspace ↔ select r = .workspace ∧ seen = some held := by
  rw [current, recheck]
  split <;> simp_all

theorem no_launch (r : Request) (held : Identity) (seen : Option Identity)
    (lost : seen ≠ some held) (c : Call) (file : Bool) :
    perform (current r held seen) file c = .skipped := by
  have h : current r held seen ≠ .workspace := by simp [same_owner, lost]
  cases e : current r held seen <;> simp_all [perform]

-- Losing identity after the reply but before reservation fails this prompt
-- and blocks the next. The original completed reply is still billable.
def changed (swapped : Bool) :=
  let held : Identity := ⟨1,1,1,1⟩
  let seen := if swapped then {held with marker := 2} else {held with project := 2}
  let g := current registered held (some seen)
  let allowed := g == .workspace
  let sent := (select registered == .workspace).toNat
  [swapped.toNat, (!allowed).toNat, (!allowed).toNat, allowed.toNat,
   (perform g false .write == .wrote).toNat, (ledger sent).calls, sent]

-- A hook is evaluated after the tool start. Refusal is a failed result, not
-- loss of the grant. The following direct answer still consumes a request.
def hook (xs : List Hooks.Entry) :=
  let g := select agent
  let started := g == .workspace
  let allowed := (Hooks.execute .gate xs).1
  let out := perform (attenuate g allowed) false .write
  let logged := Journal.record {} out.exitCode
  let turn := SigilEditor.engine .graph [.bash,.answer]
  [started.toNat, logged.tools, (!out.exitCode).toNat, (out == .wrote).toNat,
   (turn.status == .done).toNat, (ledger turn.calls).calls, (SigilHosts.logExit .graph .endTurn).length]

theorem refused (xs : List Hooks.Entry) (h : ¬ ∀ x ∈ xs, x.2 = some true) :
    hook xs = [1,1,1,0,1,2,1] := by
  have stopped : (Hooks.execute .gate xs).1 = false := by
    rw [← Hooks.permitted_iff] at h
    exact Bool.eq_false_iff.mpr h
  unfold hook
  rw [stopped]
  rfl

-- A failed open gets neither replay nor a lease. A clean tool-free open
-- remembers ownership of removed names without reviving any server or grant.
def loadAgent (r : Request) (marker : Binding.Marker) (s : SigilEditor.Chat) :=
  if select r = .workspace ∧ Binding.resolve s.binding marker ≠ .reconnect then
    SigilEditor.acquire s 2 (some 2)
  else s

theorem no_replay (s : SigilEditor.Chat) (r : Request) (m : Binding.Marker)
    (denial : select r ≠ .workspace ∨ m = .invalid) : loadAgent r m s = s := by
  rcases denial with h | rfl
  · simp [loadAgent, h]
  · simp [loadAgent, Binding.invalid_needs_reconnect]

@[coder_level 4] def reopen :=
  let first := SigilEditor.run .graph 1 [⟨1,1,.connect (some 1)⟩, ⟨1,1,.direct 1 2⟩,
    ⟨1,1,.disconnect⟩]
  let bad := loadAgent {agent with editorTools := true} .active first.chat
  let damaged := loadAgent registered .invalid bad
  let chat := SigilEditor.acquire damaged 3 none
  let target := chat.live.map (SigilEditor.target chat)
  [(select registered == .workspace).toNat, bad.live.isNone.toNat, damaged.live.isNone.toNat,
   bad.replay.length + damaged.replay.length, chat.replay.length,
   (grant .session == .workspace).toNat, (target == some .removed).toNat,
   (ledger (first.wire.length + chat.live.isSome.toNat)).calls]

@[coder_level 4] theorem predictions : reopen = [1,1,1,0,2,0,1,2] ∧
    changed false = [0,1,1,0,0,1,1] ∧ changed true = [1,1,1,0,0,1,1] := ⟨rfl,rfl,rfl⟩

end Coder.SigilEditorGuard

open Coder.SigilEditorGuard in
@[coder_level 1] def Coder.sigilEditorSelection := denied.zipIdx.map fun (r,i) =>
  [i, (SigilEditorGuard.select r == SigilWorkspace.Grant.none).toNat,
   (SigilEditorGuard.select r == SigilWorkspace.Grant.workspace).toNat]
@[coder_level 4] def Coder.sigilEditorReopen := [SigilEditorGuard.reopen]
def Coder.sigilEditorChanged := [false,true].map SigilEditorGuard.changed
def Coder.sigilEditorHook := [SigilEditorGuard.hook [(1,some false)]]
