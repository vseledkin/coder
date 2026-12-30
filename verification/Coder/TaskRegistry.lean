import Coder.System.Levels
/-! Only validated tasks with executable, matching fixtures and bounded
requests may enter a benchmark. A suite cannot silently skip a member. -/
namespace Coder.TaskRegistry

@[coder_level 0] inductive Status | planned | implemented | validated | retired deriving DecidableEq

structure Entry where
  status : Status
  driver : Bool
  pinned : Bool
  withinLimits : Bool

def allowed (e : Entry) : Bool :=
  e.status == .validated && e.driver && e.pinned && e.withinLimits

def suite (entries : List Entry) := !entries.isEmpty && entries.all allowed

theorem validated_only (e : Entry) (h : allowed e) :
    e.status = .validated ∧ e.driver ∧ e.pinned ∧ e.withinLimits := by
  simpa [allowed, and_assoc] using h

theorem all_members (entries : List Entry) (h : suite entries) :
    entries ≠ [] ∧ ∀ e ∈ entries, allowed e = true := by
  simpa [suite, List.all_eq_true] using h

-- Status order is the registry wire order, not a ranking.
def observations :=
  let flags := [false, true]
  [Status.planned,.implemented,.validated,.retired].zipIdx.flatMap fun (status,i) =>
    flags.flatMap fun driver => flags.flatMap fun pinned => flags.map fun limits =>
      [i,driver.toNat,pinned.toNat,limits.toNat,(allowed ⟨status,driver,pinned,limits⟩).toNat]
end Coder.TaskRegistry

def Coder.taskAdmission := Coder.TaskRegistry.observations
