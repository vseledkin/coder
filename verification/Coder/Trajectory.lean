/-! Admission of private, sealed benchmark attempts. Integrity, trace completeness,
accounting evidence and independent task success are distinct. The adapter verifies
file digests and blob references before setting `intact`. -/
namespace Coder.Trajectory

structure Attempt where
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

def recorded (a : Attempt) :=
  a.intact && !a.requests.isEmpty && a.requests == (List.range a.requests.length).map Nat.succ &&
    a.responses == a.requests && a.tools == a.results && a.terminal

def accounted (a : Attempt) := recorded a && a.successful == a.charged && a.measured && !a.charged.isEmpty

def row (a : Attempt) := [a.intact.toNat,(recorded a).toNat,(accounted a).toNat,
    (recorded a && a.passed).toNat]

theorem replayable (a : Attempt) (h : recorded a) :
    a.intact ∧ a.requests ≠ [] ∧ a.responses = a.requests ∧ a.tools = a.results ∧ a.terminal := by
  simp [recorded] at h
  grind

theorem unknown (a : Attempt) (h : !a.measured) : accounted a = false := by
  simp [accounted] at *; grind

theorem paired (a : Attempt) (h : accounted a) : a.successful = a.charged ∧ a.charged ≠ [] := by
  simp [accounted] at h; grind

theorem failures_retained (a : Attempt) :
    recorded {a with passed := false} = recorded a ∧
    accounted {a with passed := false} = accounted a := by exact ⟨rfl,rfl⟩

def casesObserved :=
  let a : Attempt := ⟨true,[1,2],[1,2],[1,2],[1,2],[1],[1],true,true,true⟩
  [a, {a with passed := false}, {a with measured := false}, {a with responses := [1]},
   {a with results := []}, {a with terminal := false}, {a with intact := false},
   {a with charged := [2]}, {a with requests := [1,3], responses := [1,3]}].map row
end Coder.Trajectory

def Coder.trajectoryEvidence := Coder.Trajectory.casesObserved
