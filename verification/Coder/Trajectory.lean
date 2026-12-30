import Coder.System.Levels
/-! Admission of private, sealed benchmark attempts. Integrity, trace completeness,
accounting evidence and independent task success are distinct. The adapter verifies
file digests and blob references before setting `intact`. -/
namespace Coder.Trajectory

@[coder_level 1] structure Attempt where
  intact : Bool
  requests : List Nat
  responses : List Nat
  successful : List Nat
  charged : List Nat
  tools : List Nat
  results : List Nat
  terminal : Bool
  measured : Bool
  passed : Bool

@[coder_level 1] def recorded (a : Attempt) :=
  a.intact && !a.requests.isEmpty && a.requests == (List.range a.requests.length).map Nat.succ &&
    a.responses == a.requests && a.tools == a.results && a.terminal

@[coder_level 1] def accounted (a : Attempt) := recorded a && a.successful == a.charged && a.measured && !a.charged.isEmpty

@[coder_level 1] def row (a : Attempt) := [a.intact.toNat,(recorded a).toNat,(accounted a).toNat,
    (recorded a && a.passed).toNat]

@[coder_level 1] theorem replayable (a : Attempt) (h : recorded a) :
    a.intact ∧ a.requests ≠ [] ∧ a.responses = a.requests ∧ a.tools = a.results ∧ a.terminal := by
  simp [recorded] at h
  grind

@[coder_level 1] theorem unknown (a : Attempt) (h : !a.measured) : accounted a = false := by
  simp [accounted] at *; grind

@[coder_level 1] theorem paired (a : Attempt) (h : accounted a) : a.successful = a.charged ∧ a.charged ≠ [] := by
  simp [accounted] at h; grind

@[coder_level 1] theorem failures_retained (a : Attempt) :
    recorded {a with passed := false} = recorded a ∧
    accounted {a with passed := false} = accounted a := by exact ⟨rfl,rfl⟩

@[coder_level 1] def casesObserved :=
  let a : Attempt := ⟨true,[1,2],[1,2],[1,2],[1,2],[1],[1],true,true,true⟩
  [a, {a with passed := false}, {a with measured := false}, {a with responses := [1]},
   {a with results := []}, {a with terminal := false}, {a with intact := false},
   {a with charged := [2]}, {a with requests := [1,3], responses := [1,3]}].map row
end Coder.Trajectory

@[coder_level 1] def Coder.trajectoryEvidence := Coder.Trajectory.casesObserved

namespace Coder.Trajectory

/-! An ACP end_turn permits grading but is not evidence of task success.
A stopped or interrupted writer must still be sealed after registration. -/
@[coder_level 1] structure Completion where
  registered : Bool
  ended : Bool
  publicTests : Bool
  probes : Bool
  scored : Bool

-- Receipt columns: send prompt, seal, pass, fail, interrupted, unscored.
@[coder_level 1] def disposition (c : Completion) :=
  let assess := c.registered && c.ended && c.scored
  let passes := c.publicTests && c.probes
  [c.registered, c.registered, assess && passes, assess && !passes,
    c.registered && !c.ended, c.registered && c.ended && !c.scored].map Bool.toNat

@[coder_level 1] theorem no_unregistered (c : Completion) (h : c.registered = false) :
    disposition c = [0,0,0,0,0,0] := by simp [disposition,h]

@[coder_level 1] theorem pass_requires_grading (c : Completion) (h : (disposition c)[2]? = some 1) :
    c.registered ∧ c.ended ∧ c.scored ∧ c.publicTests ∧ c.probes := by
  simp [disposition, Bool.toNat, and_assoc] at h; grind

end Coder.Trajectory

@[coder_level 1] def Coder.coordinatorDecisions :=
  let flags := [false,true]
  flags.flatMap fun r => flags.flatMap fun e => flags.flatMap fun p =>
    flags.flatMap fun q => flags.map fun s => Trajectory.disposition ⟨r,e,p,q,s⟩

namespace Coder.Trajectory

/-! Delete only owned scratch space, after independently verifying the archive,
matching the originals, and persisting results and the laboratory journal. -/
@[coder_level 1] structure Retention where
  owned : Bool
  verified : Bool
  identical : Bool
  saved : Bool
  journaled : Bool

@[coder_level 1] def cleanup (r : Retention) :=
  r.owned && r.verified && r.identical && r.saved && r.journaled

@[coder_level 1] theorem cleanup_safe (r : Retention) (h : cleanup r) :
    r.owned ∧ r.verified ∧ r.identical ∧ r.saved ∧ r.journaled := by
  simpa [cleanup, and_assoc] using h

end Coder.Trajectory

@[coder_level 1] def Coder.cleanupDecisions :=
  let flags := [false,true]
  flags.flatMap fun a => flags.flatMap fun b => flags.flatMap fun c =>
    flags.flatMap fun d => flags.map fun e => [a.toNat,b.toNat,c.toNat,d.toNat,e.toNat,
      (Trajectory.cleanup ⟨a,b,c,d,e⟩).toNat]

namespace Coder.Trajectory

/-! The selected live route must independently qualify. An API key cannot
rescue a missing Codex link or an unavailable model. The shared login is
checked by Coder's existing account and workspace authentication policy. -/
@[coder_level 1] def liveReady (codex guard key shared model : Bool) :=
  guard && (if codex then shared && model else key)

@[coder_level 1] theorem codex_requires_link (guard key shared model : Bool)
    (h : liveReady true guard key shared model) : guard ∧ shared ∧ model := by
  simpa [liveReady] using h

@[coder_level 1] theorem guard_required (codex key shared model : Bool) :
    liveReady codex false key shared model = false := by simp [liveReady]

end Coder.Trajectory

@[coder_level 1] def Coder.liveRoutes :=
  let flags := [false,true]
  flags.flatMap fun c => flags.flatMap fun g => flags.flatMap fun k =>
    flags.flatMap fun s => flags.map fun m =>
      [c,g,k,s,m,Trajectory.liveReady c g k s m].map Bool.toNat
