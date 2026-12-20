/- A release gate accepts evidence, not promises. The remote platform, signing
   tools and protected local signer list are trust assumptions. -/
namespace Coder.Release

structure Snapshot where
  commit : String
  tag : String
  draft : Nat
  notes : String
  assets : List (String × String)
  deriving DecidableEq

structure Evidence where
  protectedSource : Bool
  successfulCI : Bool
  immutable : Bool
  draftOnly : Bool
  complete : Bool
  trustedPlatforms : Bool
  current : Snapshot
  approval : Option Snapshot

def ready (e : Evidence) : Bool :=
  e.protectedSource && e.successfulCI && e.immutable && e.draftOnly && e.complete &&
    e.trustedPlatforms && decide (e.approval = some e.current)

theorem failClosed (e : Evidence) (h : ready e = true) :
    e.protectedSource ∧ e.successfulCI ∧ e.immutable ∧ e.draftOnly ∧ e.complete ∧
    e.trustedPlatforms ∧ e.approval = some e.current := by
  simpa [ready, and_assoc] using h

theorem stale (e : Evidence) (next : Snapshot) (old : ready e)
    (changed : next ≠ e.current) : ready {e with current := next} = false := by
  have approved := (failClosed e old).2.2.2.2.2.2
  simp [ready, approved, Ne.symm changed]

/-- The owner may merge alone only with evidence of sole administration.
    This rule never authorizes publication or waives the signed manifest. -/
def master (solo : Bool) (approvals : Nat) (pr resolved strict actions : Bool) : Bool :=
  pr && resolved && strict && actions && (solo || decide (0 < approvals))

theorem soloOnly (solo pr resolved strict actions : Bool)
    (h : master solo 0 pr resolved strict actions = true) :
    solo ∧ pr ∧ resolved ∧ strict ∧ actions := by
  simp [master] at h
  exact ⟨h.2, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- The binary distribution is narrower than the set of audited source builds. -/
def requiredFiles (version : String) : List String :=
  let archives := ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu", "aarch64-apple-darwin"].map
    fun target => "coder-" ++ version ++ "-" ++ target ++ ".tar.gz"
  archives ++ archives.map (· ++ ".sha256")

def exactInventory (version : String) (files : List String) : Bool :=
  decide (files.Perm (requiredFiles version))

theorem sixFiles (version : String) (files : List String) (ok : exactInventory version files) :
    files.length = 6 ∧ ∀ name, name ∈ files ↔ name ∈ requiredFiles version := by
  have h : files.Perm (requiredFiles version) := of_decide_eq_true ok
  exact ⟨h.length_eq, fun _ => h.mem_iff⟩

/-- Reordering is harmless. No required file may be dropped or replaced. -/
def inventoryProbes : List Nat :=
  let v := "0.1.2"
  let files := requiredFiles v
  let intel := "coder-" ++ v ++ "-x86_64-apple-darwin.tar.gz"
  let missing := (List.range files.length).map fun i => files.eraseIdx i
  let replaced := (files.set 2 intel).set 5 (intel ++ ".sha256")
  let cases := [files.reverse] ++ missing ++ [files ++ [intel, intel ++ ".sha256"], replaced]
  cases.map fun names => (exactInventory v names).toNat

/-- Independent single-fault probes in verification/release_evidence.py. -/
def probes : List Evidence :=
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

/-- A separate host is not required. The operator supplies a trusted session and
    the independent build record. No success here constitutes approval to publish. -/
structure LocalMac where
  localOnly : Bool := true
  privateRecord : Bool := true
  clean : Bool := true
  trustedTag : Bool := true
  sourceMatches : Bool := true
  regular : Bool := true
  native : Bool := true
  digest : Bool := true
  authorized : Bool := true

-- Before signing we need one selected identity; before submission we need
-- a verified signature. The two authorizations are independent.
def LocalMac.permit (m : LocalMac) (prerequisite : Bool) : Bool :=
  m.localOnly && m.privateRecord && m.clean && m.trustedTag && m.sourceMatches && m.regular && m.native && m.digest &&
    prerequisite && m.authorized

theorem LocalMac.guarded (m : LocalMac) (pre : Bool) (h : m.permit pre) :
    m.localOnly ∧ m.privateRecord ∧ m.clean ∧ m.trustedTag ∧ m.sourceMatches ∧ m.regular ∧ m.native ∧ m.digest ∧
      pre ∧ m.authorized := by
  simpa [LocalMac.permit, and_assoc] using h

structure Notarization where
  accepted : Bool := true
  matchingReceipt : Bool := true
  online : Bool := true
  unchanged : Bool := true

def Notarization.complete (n : Notarization) : Bool :=
  n.accepted && n.matchingReceipt && n.online && n.unchanged

theorem Notarization.verified (n : Notarization) (h : n.complete) :
    n.accepted ∧ n.matchingReceipt ∧ n.online ∧ n.unchanged := by
  simpa [Notarization.complete, and_assoc] using h

/-- Resume only a recorded submission. An uncertain upload never permits another one. -/
inductive Upload where
  | fresh | uncertain | waiting | accepted
  deriving DecidableEq

def Upload.maySubmit (state : Upload) : Bool := decide (state = .fresh)

theorem Upload.noDuplicate (state : Upload) (started : state ≠ .fresh) :
    state.maySubmit = false := by simp [maySubmit, started]

/-- Counts for the combined operation: signs, submissions, waits, online checks, success.
    Only an interrupted wait is repeated; a completed retry rechecks trust online. -/
def automatic (m : LocalMac) (signedOK : Bool) (retry : Upload) : List Nat :=
  let attempt := m.permit true
  let proceed := attempt && signedOK
  let again := proceed && decide (retry ≠ .fresh)
  [attempt.toNat, proceed.toNat + (again && retry.maySubmit).toNat,
   proceed.toNat + (again && decide (retry = .waiting)).toNat,
   proceed.toNat + (again && decide (retry = .accepted)).toNat, proceed.toNat]

/-- Signing requires the trusted notices. Packaging additionally requires online
    acceptance of the same bytes and an independent archive check. -/
def nativePackage (notices signedOK : Bool) (n : Notarization) (archiveOK : Bool) : Bool :=
  notices && signedOK && n.complete && archiveOK

theorem packageVerified (notices signedOK : Bool) (n : Notarization) (archiveOK : Bool)
    (h : nativePackage notices signedOK n archiveOK) :
    notices ∧ signedOK ∧ n.accepted ∧ n.matchingReceipt ∧ n.online ∧ n.unchanged ∧ archiveOK := by
  simpa [nativePackage, Notarization.complete, and_assoc] using h

/-- [attempted, succeeded] in the same scenario order as macos_evidence.py. -/
def macProbes : List (List Nat) :=
  let ok : LocalMac := {}
  let accepted : Notarization := {}
  let outcome := fun (attempt verified : Bool) => [attempt.toNat, (attempt && verified).toNat]
  let sign := fun (m : LocalMac) identity signature timestamp =>
    outcome (m.permit identity) (signature && timestamp)
  let submit := fun (m : LocalMac) signature (n : Notarization) =>
    outcome (m.permit signature) n.complete
  let package := fun (notices signedOK : Bool) (n : Notarization) (archiveOK : Bool) =>
    [notices.toNat, (notices && signedOK).toNat, (nativePackage notices signedOK n archiveOK).toNat]
  let invalid := {accepted with accepted := false}
  [sign ok true true true,
   sign {ok with localOnly := false} true true true,
   sign {ok with clean := false} true true true,
   sign {ok with trustedTag := false} true true true,
   sign {ok with sourceMatches := false} true true true,
   sign {ok with regular := false} true true true,
   sign {ok with native := false} true true true,
   sign {ok with digest := false} true true true,
   sign ok false true true,
   sign {ok with privateRecord := false} true true true,
   sign ok true false true, sign ok true true false,
   submit ok true accepted,
   submit {ok with localOnly := false} true accepted,
   submit {ok with regular := false} true accepted,
   submit {ok with digest := false} true accepted,
   submit ok false accepted,
   submit ok false accepted,
   submit ok true invalid, submit ok true invalid,
   submit ok true {accepted with matchingReceipt := false},
   submit ok true {accepted with online := false},
   submit ok true {accepted with unchanged := false},
   submit ok Upload.uncertain.maySubmit accepted,
   -- A successful read-only preflight is not permission to sign or submit.
   [0, 0, 0, 0, 1],
   automatic ok true .fresh,
   automatic {ok with privateRecord := false} true .fresh,
   automatic {ok with trustedTag := false} true .fresh,
   automatic ok false .fresh,
   automatic ok true .waiting,
   automatic ok true .accepted,
   package true true accepted true,
   package false true accepted true,
   package true false accepted true,
   package true true invalid true,
   package true true {accepted with online := false} true,
   package true true {accepted with unchanged := false} true,
   package true true accepted true, package true true accepted false]

end Coder.Release

def Coder.releaseGate : List Nat :=
  Coder.Release.probes.map (fun e => (Coder.Release.ready e).toNat) ++ Coder.Release.inventoryProbes

def Coder.macRelease : List (List Nat) := Coder.Release.macProbes
