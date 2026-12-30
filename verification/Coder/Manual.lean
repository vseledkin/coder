import Coder.System.Levels
/- Pure Rust predicates over immutable booleans. A literal is a variable
   or its negation. A nonempty conjunction is the entire function body. -/
namespace Coder.Manual

@[coder_level 0] inductive Field | granted | available | privateMode | killed | cancelled

@[coder_level 0] def Field.name : Field → String
  | .granted => "granted"
  | .available => "available"
  | .privateMode => "private"
  | .killed => "killed"
  | .cancelled => "cancelled"

@[coder_level 0] abbrev Literal := Field × Bool

@[coder_level 0] def allows (env : Field → Bool) (guard : List Literal) : Bool :=
  guard.all fun (field, polarity) => env field == polarity

def runGuard : List Literal := [(.granted, true), (.available, true)]
def shareGuard : List Literal :=
  [(.privateMode, false), (.killed, false), (.cancelled, false)]

@[coder_level 0] def rust (name : String) (guard : List Literal) : String :=
  let params := guard.map fun (f, _) => f.name ++ ": bool"
  let terms := guard.map fun (f, value) => (if value then "" else "!") ++ f.name
  "pub(super) fn " ++ name ++ "(" ++ String.intercalate ", " params ++ ") -> bool {\n    " ++
    String.intercalate " && " terms ++ "\n}\n"

@[coder_level 0] def source : String :=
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

-- In an empty, ordinary chat draft the foreground shell owns input until
-- its worker exits, independently of whether the provider has replied.
@[coder_level 0] inductive InputMode | shell | queue | draft
  deriving DecidableEq

def inputMode (turn shell : Bool) : InputMode :=
  if shell then .shell else if turn then .queue else .draft

theorem draft_ready (turn shell : Bool) :
    inputMode turn shell = .draft ↔ turn = false ∧ shell = false := by
  cases turn <;> cases shell <;> decide

theorem shell_owns_input (turn : Bool) : inputMode turn true = .shell := rfl

def readiness :=
  [(true,false), (true,true), (false,true), (false,false)].map fun (turn,shell) =>
    let mode := inputMode turn shell
    [(mode == InputMode.shell).toNat, (mode == InputMode.queue).toNat,
     (mode == InputMode.draft).toNat, (mode == InputMode.draft).toNat]

@[coder_level 0] structure Attempt where
  env : Field → Bool
  exited : Bool
  busy : Bool

@[coder_level 0] inductive Destination | queue | context
  deriving DecidableEq

@[coder_level 2] def deliver (a : Attempt) : Option Destination :=
  if allows a.env runGuard && a.exited && allows a.env shareGuard then
    some (if a.busy then .queue else .context)
  else none

@[coder_level 2] theorem delivered_only_if (a : Attempt) (d : Destination) (h : deliver a = some d) :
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

/-- The tool remains named bash when the only interpreter is sh. -/
@[coder_level 0] inductive Interpreter | bash | sh
  deriving DecidableEq

def select (bash sh : Bool) : Option Interpreter :=
  if bash then some .bash else if sh then some .sh else none

def login (shell : Option Interpreter) (filtered : Bool) : Bool :=
  match shell with
  | none => false
  | some .bash => true  -- filtered Bash also receives --noprofile
  | some .sh => !filtered

theorem doctor_agrees (bash sh : Bool) :
    (select bash sh).isSome = (bash || sh) := by
  cases bash <;> cases sh <;> rfl

theorem prefer_bash (sh : Bool) : select true sh = some .bash := by rfl

theorem fallback_iff (bash sh : Bool) :
    select bash sh = some .sh ↔ bash = false ∧ sh = true := by
  cases bash <;> cases sh <;> simp [select]

theorem filtered_login (bash sh : Bool) :
    login (select bash sh) true = true ↔ select bash sh = some .bash := by
  cases bash <;> cases sh <;> simp [select, login]

end Coder.Manual
