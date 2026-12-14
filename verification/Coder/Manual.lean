/- Pure Rust predicates over immutable booleans. A literal is a variable
   or its negation. A nonempty conjunction is the entire function body. -/
namespace Coder.Manual

inductive Field | granted | available | privateMode | killed | cancelled

def Field.name : Field → String
  | .granted => "granted"
  | .available => "available"
  | .privateMode => "private"
  | .killed => "killed"
  | .cancelled => "cancelled"

abbrev Literal := Field × Bool

def allows (env : Field → Bool) (guard : List Literal) : Bool :=
  guard.all fun (field, polarity) => env field == polarity

def runGuard : List Literal := [(.granted, true), (.available, true)]
def shareGuard : List Literal :=
  [(.privateMode, false), (.killed, false), (.cancelled, false)]

def rust (name : String) (guard : List Literal) : String :=
  let params := guard.map fun (f, _) => f.name ++ ": bool"
  let terms := guard.map fun (f, value) => (if value then "" else "!") ++ f.name
  "pub(super) fn " ++ name ++ "(" ++ String.intercalate ", " params ++ ") -> bool {\n    " ++
    String.intercalate " && " terms ++ "\n}\n"

def source : String :=
  "//! Pure manual shell gates checked against Coder.Manual in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  rust "may_run" runGuard ++ "\n" ++ rust "may_share" shareGuard

theorem authorization (env : Field → Bool) :
    allows env runGuard = true ↔ env .granted = true ∧ env .available = true := by
  simp [allows, runGuard]

theorem sharing (env : Field → Bool) :
    allows env shareGuard = true ↔
    env .privateMode = false ∧ env .killed = false ∧ env .cancelled = false := by
  simp [allows, shareGuard]

structure Attempt where
  env : Field → Bool
  exited : Bool
  busy : Bool

inductive Destination | queue | context
  deriving DecidableEq

def deliver (a : Attempt) : Option Destination :=
  if allows a.env runGuard && a.exited && allows a.env shareGuard then
    some (if a.busy then .queue else .context)
  else none

theorem delivered_only_if (a : Attempt) (d : Destination) (h : deliver a = some d) :
    a.env .granted = true ∧ a.env .available = true ∧ a.exited = true ∧
    a.env .privateMode = false ∧ a.env .killed = false ∧ a.env .cancelled = false ∧
    d = (if a.busy then .queue else .context) := by
  unfold deliver at h
  split at h
  · rename_i allowed
    simp only [Bool.and_eq_true, authorization, sharing] at allowed
    exact ⟨allowed.1.1.1, allowed.1.1.2, allowed.1.2, allowed.2.1,
      allowed.2.2.1, allowed.2.2.2, (Option.some.inj h).symm⟩
  · contradiction

theorem private_history (history : List Attempt)
    (h : ∀ a ∈ history, a.env .privateMode = true) :
    history.filterMap deliver = [] := by
  induction history with
  | nil => rfl
  | cons a tail ih =>
    have p := h a (by simp)
    have none : deliver a = Option.none := by
      cases eq : deliver a with
      | none => rfl
      | some d =>
        have hidden := (delivered_only_if a d eq).2.2.2.1
        rw [p] at hidden
        contradiction
    simp [none, ih (fun x hx => h x (by simp [hx]))]

end Coder.Manual
