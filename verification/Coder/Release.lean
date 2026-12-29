import Coder.System.Levels
/- A release gate accepts evidence, not promises. The remote platform, signing
   tools and protected local signer list are trust assumptions. -/
namespace Coder.Release

@[coder_level 0] structure Snapshot where
  commit : String
  tag : String
  draft : Nat
  notes : String
  assets : List (String × String)
  deriving DecidableEq

@[coder_level 1] structure Evidence where
  protectedSource : Bool
  successfulCI : Bool
  immutable : Bool
  draftOnly : Bool
  complete : Bool
  trustedPlatforms : Bool
  current : Snapshot
  approval : Option Snapshot

@[coder_level 1] def ready (e : Evidence) : Bool :=
  e.protectedSource && e.successfulCI && e.immutable && e.draftOnly && e.complete &&
    e.trustedPlatforms && decide (e.approval = some e.current)

@[coder_level 1] theorem failClosed (e : Evidence) (h : ready e = true) :
    e.protectedSource ∧ e.successfulCI ∧ e.immutable ∧ e.draftOnly ∧ e.complete ∧
    e.trustedPlatforms ∧ e.approval = some e.current := by
  simpa [ready, and_assoc] using h

@[coder_level 1] theorem stale (e : Evidence) (next : Snapshot) (old : ready e)
    (changed : next ≠ e.current) : ready {e with current := next} = false := by
  have approved := (failClosed e old).2.2.2.2.2.2
  simp [ready, approved, Ne.symm changed]

/-- The owner may merge alone only with evidence of sole administration.
    This rule never authorizes publication or waives the signed manifest. -/
@[coder_level 1] def master (solo : Bool) (approvals : Nat) (pr resolved strict actions : Bool) : Bool :=
  pr && resolved && strict && actions && (solo || decide (0 < approvals))

@[coder_level 1] theorem soloOnly (solo pr resolved strict actions : Bool)
    (h : master solo 0 pr resolved strict actions = true) :
    solo ∧ pr ∧ resolved ∧ strict ∧ actions := by
  simp [master] at h
  exact ⟨h.2, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- Independent single-fault probes in verification/release_evidence.py. -/
@[coder_level 1] def probes : List Evidence :=
  let s : Snapshot := ⟨"commit", "tag", 1, "notes", [("archive", "digest")]⟩
  let branch := fun solo approvals pr resolved strict actions =>
    { protectedSource := master solo approvals pr resolved strict actions,
      successfulCI := true, immutable := true, draftOnly := true, complete := true,
      trustedPlatforms := true, current := s, approval := some s : Evidence }
  let e := branch true 0 true true true true
  [e, {e with immutable := false}, {e with protectedSource := false},
   {e with successfulCI := false}, {e with draftOnly := false},
   {e with complete := false}, {e with complete := false},
   {e with complete := false}, {e with complete := false},
   {e with trustedPlatforms := false}, {e with trustedPlatforms := false},
   {e with approval := none}, {e with current := {s with notes := "changed"}},
   {e with current := {s with assets := [("archive", "changed")]}},
   branch false 1 true true true true, branch false 0 true true true true,
   branch false 0 true true true true, branch true 0 false true true true,
   branch true 0 true false true true, branch true 0 true true false true,
   branch true 0 true true true false]

end Coder.Release

@[coder_level 1] def Coder.releaseGate : List Nat := Coder.Release.probes.map (fun e => (Coder.Release.ready e).toNat)
