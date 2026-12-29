import Coder.System.Levels
import Coder.BashGrants
import Coder.Sigil.Full

/-! Admission of an explicit session controller. A checked revision is a
host decision, not a permission the program can grant itself. The print
projection uses direct text replies with no transport retries or tools. -/
namespace Coder.SigilSession

@[coder_level 1] structure Request where
  reviewed : Bool := true
  bash : Bool := false
  editorTools : Bool := false
  full : Bool := true
  limit : Nat := 65536
  oneHost : Bool := true
  responses : Bool := true

@[coder_level 1] def admit (r : Request) : Bool :=
  r.reviewed && !r.bash && !r.editorTools && r.full && (0 < r.limit && r.limit ≤ 65536) && r.oneHost && r.responses

@[coder_level 1] theorem restricted (r : Request) (h : admit r = true) :
    r.reviewed = true ∧ r.bash = false ∧ r.editorTools = false ∧ r.full = true ∧ 0 < r.limit ∧ r.limit ≤ 65536 ∧
    r.oneHost = true ∧ r.responses = true := by
  simp [admit] at h
  grind

-- Matches turn_script in sigil-runtime: 128 visits per turn, 8,388,608 per run.
@[coder_level 0] def allowance (turns : Nat) := min (turns * 128) 8388608

-- No admitted turn shares another's allowance.
@[coder_level 1] theorem full_allowance (r : Request) (h : admit r = true) : allowance r.limit = r.limit * 128 := by
  have := restricted r h
  unfold allowance
  omega

@[coder_level 0] theorem allowance_tight : allowance 65537 < 65537 * 128 := by decide

@[coder_level 1] def select (r : Request) := SigilFull.select true (admit r)

@[coder_level 1] theorem no_fallback (r : Request) : select r ≠ .legacy := by
  simp [select, SigilFull.legacy_iff]

@[coder_level 1] def admission (r : Request) : List Nat :=
  match select r with
  | .rejected => [1, 0, 0]
  | _ => [0, 1, 1]

-- Console then ACP, both placements of a shell grant, mixed selectors.
@[coder_level 0] def invalid : List Request := [
  {reviewed := false}, {bash := true}, {full := false}, {limit := 65537},
  {reviewed := false}, {bash := true}, {bash := true}, {oneHost := false}, {oneHost := false},
  -- Configured non-Full and non-Responses (console and editor), then editor MCP.
  {full := false}, {full := false}, {responses := false}, {responses := false}, {editorTools := true}]

@[coder_level 1] theorem denied : ∀ r ∈ invalid, select r = .rejected := by decide

@[coder_level 2] def printRow (limit : Nat) (rs : List Agent.Reply) : List Nat :=
  let result := rs.foldl (SigilCoder.advance limit false) ({} : Agent.Turn)
  [SigilReplay.status result.status, result.calls, result.calls, 1]

@[coder_level 3] theorem print_agrees (limit : Nat) (rs : List Agent.Reply) :
    let t := Agent.run limit false rs
    printRow limit rs = [SigilReplay.status t.status, t.calls, t.calls, 1] ∧ t.runs = 0 := by
  exact ⟨by simp [printRow, SigilCoder.history_agrees], (Agent.valid_history limit false rs).2.2.2.1 rfl⟩

open BashGrants

-- A graph launch cannot inherit a shell grant. Only an explicit --no-bash
-- revokes the original permission for the next native terminal launch.
@[coder_level 1] def graphSelection (key identity : Nat) (revoke : Bool) : Selection :=
  ⟨key, identity, revoke, if revoke then .revoke else .inheritGrant⟩

@[coder_level 3] theorem grant_isolation (g : Grants) (key identity : Nat) (revoke : Bool) :
    let s := graphSelection key identity revoke
    let resume : Selection := ⟨key, identity, true, .inheritGrant⟩
    enabled g s = false ∧ enabled (write g s) resume = (!revoke && enabled g resume) := by
  cases revoke <;> simp [graphSelection, enabled, write]

end Coder.SigilSession

@[coder_level 3] def Coder.sigilGrants := BashGrants.trace (fun _ => none) [
  ⟨0,0,true,.allow⟩, SigilSession.graphSelection 0 0 false, ⟨0,0,true,.inheritGrant⟩,
  SigilSession.graphSelection 0 0 true, ⟨0,0,true,.inheritGrant⟩]

@[coder_level 1] def Coder.sigilAdmission := SigilSession.invalid.map SigilSession.admission

@[coder_level 2] def Coder.sigilPrint := [SigilSession.printRow 1 [.answer],
  SigilSession.printRow 3 [.empty,.empty,.answer], SigilSession.printRow 2 [.empty,.empty],
  SigilSession.printRow 3 [.empty,.empty,.empty]]
