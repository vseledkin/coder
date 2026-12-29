import Coder.System.Levels
import Coder.Sigil.Workspace
import Coder.Sigil.Authority
import Coder.Sigil.Lease
import Coder.Sigil.Tools

/-! Admission, changed workspace, print interruption and clipping. Directory
identity is a host observation, not an assumption about filesystem isolation. -/
namespace Coder.SigilWorkspaceGuard
open SigilWorkspace

@[coder_level 0] def valid : Print := {bash := true}

@[coder_level 0] def invalid : List Print := [
  {valid with bash := false}, {valid with printTask := false}, {valid with reviewed := false},
  {valid with continueChat := true}, {valid with resume := true}, {valid with fork := true},
  {valid with worktree := true}, {valid with oneHost := false}, {valid with oneHost := false},
  {valid with subcommand := true}, {valid with full := false}, {valid with limit := 65537},
  {valid with responses := false}]

@[coder_level 1] theorem denied : ∀ r ∈ invalid, grant (.agent r) = .none := by decide

@[coder_level 1] def admission (i : Nat) (r : Print) :=
  let ok := grant (.agent r) == .workspace
  [i, (!ok).toNat, ok.toNat, ok.toNat]

@[coder_level 1] def offered := attenuate (grant (.agent valid)) true

@[coder_level 1] def live (session directory : Bool) :=
  dispatch offered (if session && directory then offered else .none)

@[coder_level 1] theorem changed (s d : Bool) (loss : ¬(s ∧ d)) (file : Bool) (c : Call) :
    live s d = .none ∧ perform (live s d) file c = .skipped := by
  cases s <;> cases d <;> cases c <;> simp_all [live, dispatch, perform, offered, attenuate, grant, valid]

-- One completed inference even if the reply is denied before reservation.
def moved :=
  let g := live true false
  let reply := ledger 1
  [(offered == .workspace).toNat, (g == .workspace).toNat,
   (perform g false .write == .wrote).toNat, reply.calls, 1]

def cut (point : Nat) :=
  let resumed := grant .session
  SigilToolCut.observe point (resumed == .workspace) ++
    [(offered == .workspace).toNat, (resumed == .workspace).toNat,
     (SigilHosts.logExit .graph .endTurn).length]

theorem reopen (point : Nat) : cut point = SigilToolCut.row point ++ [1,0,1] := by
  unfold cut
  dsimp only
  rw [SigilToolCut.recovery_independent]
  rfl

-- This character limit is applied to a complete UTF-8 log below the byte cap.
@[coder_level 0] def clip (length limit : Nat) :=
  let n := min length limit
  let left := n / 2
  [length, left, length - n, n - left]

@[coder_level 0] theorem clip_conserves (length limit : Nat) (h : limit < length) :
    let left := limit / 2
    clip length limit = [length, left, length - limit, limit - left] ∧
    left + (length - limit) + (limit - left) = length := by
  simp [clip, Nat.min_eq_right (Nat.le_of_lt h)]
  omega

-- SIGINT occurs during the first shell command. A queued suffix has a
-- durable slot but no launch. A busy print contender fails with exit 1,
-- unlike run-session's task-specific busy exit 2.
def cancelled (suffix : Nat) :=
  let owner := (SigilLease.start {} 1).2
  let contender := (SigilLease.start owner 2).1
  let completed := Journal.record {} false
  let slots := (SigilTools.cancelled suffix).drop 7
  let published := [SigilHosts.Stop.cancelled, .endTurn]
  [130, (if contender = .busy then 1 else 0), completed.tools, completed.tools,
   (ledger published.length).calls, published.length, slots.length]

theorem cancel_no_launch (suffix : Nat) :
    cancelled suffix = [130,1,1,1,2,2,suffix+1] := by
  change [130,1,1,1,2,2,(9 :: List.replicate suffix 7).length] = _
  simp

-- Duplicate IDs reject the entire reply, not just the second command.
-- The completed inference still owns a posting.
def duplicate (id : Nat) :=
  let released := SigilTools.release (offered == .workspace) [] [id,id] [.alpha,.alpha]
  [1, released.length, released.length, (ledger 1).calls, 1]

theorem duplicate_denied (id : Nat) : duplicate id = [1,0,0,1,1] := by
  dsimp only [duplicate]
  rw [show (offered == Grant.workspace) = true from rfl]
  rw [SigilTools.duplicate_blocks _ _ _ (by simp)]
  rfl

end Coder.SigilWorkspaceGuard

open Coder.SigilWorkspaceGuard in
@[coder_level 1] def Coder.sigilAgentAdmission := invalid.zipIdx.map fun (r,i) => admission i r

def Coder.sigilMoved := [SigilWorkspaceGuard.moved]
def Coder.sigilAgentCut := (List.range 7).map fun i => SigilWorkspaceGuard.cut (i+1)
@[coder_level 0] def Coder.sigilAgentClip := [SigilWorkspaceGuard.clip 10 5]
def Coder.sigilAgentCancel := [SigilWorkspaceGuard.cancelled 1]

def Coder.sigilAgentDuplicate := [SigilWorkspaceGuard.duplicate 1]
