import Coder.System.Levels
import Coder.Sigil.TerminalAgent

/-! A full-screen launch is not a general interactive grant. Identities are
observations at the host checks, not a claim that a path cannot race a spawn. -/
namespace Coder.SigilTerminalGuard
open SigilWorkspace BashGrants

@[coder_level 1] structure Request extends SigilSession.Request where
  tty : Bool := true
  plain : Bool := false
  fresh : Bool := true
  locked : Bool := false
  declared : Bool := true

@[coder_level 1] def admit (r : Request) :=
  r.tty && !r.plain && r.fresh && !r.locked && r.oneHost && !r.editorTools &&
    r.reviewed && r.declared && r.bash && r.full && r.responses && (0 < r.limit && r.limit ≤ 65536)

@[coder_level 1] theorem explicit (r : Request) (ok : admit r) :
    r.tty ∧ ¬r.plain ∧ r.fresh ∧ ¬r.locked ∧ r.oneHost ∧ ¬r.editorTools ∧
    r.reviewed ∧ r.declared ∧ r.bash ∧ r.full ∧ r.responses ∧ 0 < r.limit ∧ r.limit ≤ 65536 := by
  simpa [admit, and_assoc] using ok

@[coder_level 0] def valid : Request := {bash := true}

-- Non-TTY, plain, print, continue, resume, fork, provider switch, worktree,
-- three competing selectors, locked, ACP, policy, limit, provider, consent, bytes.
@[coder_level 0] def invalid : List Request := [
  {valid with tty := false}, {valid with plain := true}, {valid with oneHost := false},
  {valid with fresh := false}, {valid with fresh := false}, {valid with fresh := false},
  {valid with fresh := false}, {valid with fresh := false},
  {valid with oneHost := false}, {valid with oneHost := false}, {valid with oneHost := false},
  {valid with locked := true}, {valid with oneHost := false}, {valid with full := false},
  {valid with limit := 65537}, {valid with responses := false}, {}, {valid with reviewed := false}]

@[coder_level 1] theorem denied : ∀ r ∈ invalid, admit r = false := by decide

-- After any selection change, the host offers only the original tool-free
-- graph. Even selecting the initial identity again cannot revive the launch.
@[coder_level 1] def switch (c : Chat) (key : Nat) : Chat := SigilTerminalAgent.reload .graph key c.grants

@[coder_level 2] theorem attenuated (c : Chat) (key : Nat) (more : List Nat) :
    (key :: more).foldl switch c = ⟨c.grants,false⟩ := by
  induction more generalizing key c with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, ih]; rfl

theorem no_transfer (g : Grants) (old agent key : Nat) (more : List Nat) (picks : List Bool) :
    let prior := SigilTerminalAgent.fresh .native old g
    let start := SigilTerminalAgent.fresh .graph agent prior.grants
    let chosen := picks.foldl (SigilTerminalAgent.tools .graph agent) start
    let next := (key :: more).foldl switch chosen
    ¬next.active ∧ next.grants = prior.grants ∧ enabled next.grants ⟨old,old,true,.inheritGrant⟩ := by
  dsimp only
  rw [attenuated, (SigilTerminalAgent.grant_isolation agent _ picks).2.1]
  exact ⟨Bool.false_ne_true,rfl,remember _ _ _⟩

@[coder_level 1] def manual (on : Bool) := Manual.allows (fun f => match f with
  | .granted => on | .available => true | _ => false) Manual.runGuard

def change (i : Nat) :=
  let prior := SigilTerminalAgent.fresh .native 1 (fun _ => none)
  let start := SigilTerminalAgent.fresh .graph 2 prior.grants
  let next := switch start (if i = 2 then 1 else i + 3)
  let restored := enabled next.grants ⟨1,1,true,.inheritGrant⟩
  [i, prior.active.toNat, start.active.toNat, next.active.toNat, (manual next.active).toNat,
    (next.grants 1 == prior.grants 1 && next.grants 2 == prior.grants 2).toNat, restored.toNat]

@[coder_level 0] structure Identity where
  session : Nat
  directory : Nat
  workspace : Nat
  connection : Nat
  deriving DecidableEq

@[coder_level 1] def live (active : Bool) (held observed : Identity) :=
  if active && held == observed then Grant.workspace else .none

theorem stale (held observed : Identity) (changed : held ≠ observed) (active : Bool)
    (offered : Grant) (file : Bool) (call : Call) :
    let current := live active held observed
    perform (dispatch offered current) file call = .skipped ∧ ¬manual (current == .workspace) := by
  cases offered <;> simp [live, changed, dispatch, perform, manual, Manual.allows, Manual.runGuard]

def moved (connection : Bool) :=
  let original : Identity := ⟨1,1,1,1⟩
  let offered := live (admit valid) original original
  let seen := if connection then {original with connection := 2} else {original with workspace := 2}
  let now := live (admit valid) original seen
  let reserve := dispatch offered now
  let sent := (offered == .workspace).toNat
  [connection.toNat, sent, (reserve == .workspace).toNat, (perform reserve false .write == .wrote).toNat,
   (manual (now == .workspace)).toNat, (ledger sent).calls, sent]

theorem observed : moved false = [0,1,0,0,0,1,1] ∧ moved true = [1,1,0,0,0,1,1] ∧
    (List.range 3).map change = [[0,1,1,0,0,1,1],[1,1,1,0,0,1,1],[2,1,1,0,0,1,1]] := ⟨rfl,rfl,rfl⟩

-- An uncapped manual command with two summary sections. Preserve the
-- parent's offer for the next main turn, never in a child request.
def compact (g : Grant) (sections : Nat) :=
  let main := (g == .workspace).toNat
  let child := (attenuate g false == .workspace).toNat
  let summaries := List.replicate sections child
  let commands := [SigilManualSession.command true none]
  let users := [1,2,3]
  let markers := users.length + commands.length
  [main,main] ++ summaries ++ [main, users.length, (ledger (users.length + sections)).calls,
    commands.count .replaced, markers, commands.length]

@[coder_level 1] theorem summary_denied (g : Grant) (sections : Nat) :
    ((compact g sections).drop 2).take sections = List.replicate sections 0 := by
  simp [compact, attenuate]

theorem compacted : compact .workspace 2 = [1,1,0,0,1,3,5,1,4,1] := rfl

end Coder.SigilTerminalGuard

open Coder.SigilTerminalGuard in
@[coder_level 1] def Coder.sigilTtyAdmission := invalid.zipIdx.map fun (r,i) =>
  let accepted := admit r
  [i, (!accepted).toNat, accepted.toNat, accepted.toNat]
def Coder.sigilTtySwitch := (List.range 3).map SigilTerminalGuard.change
def Coder.sigilTtyMoved := [false,true].map SigilTerminalGuard.moved
def Coder.sigilTtyCompact := [SigilTerminalGuard.compact .workspace 2]
