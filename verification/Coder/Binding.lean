import Coder.System.Levels
/- Resolution of one MCP server name. A global server of the same name
   exists. Only a successful ACP reconnect can replace the active binding. -/
namespace Coder.Binding

@[coder_level 0] inductive History | ordinary | unrelated | owned
  deriving DecidableEq
@[coder_level 0] inductive Marker | missing | invalid | unrelated | removed | active
  deriving DecidableEq
@[coder_level 0] inductive Target | globalServer | editor | removed | reconnect
  deriving DecidableEq

def resolve (h : History) : Marker → Target
  | .missing => if h = .ordinary then .globalServer else .reconnect
  | .invalid => .reconnect
  | .unrelated => if h = .owned then .removed else .globalServer
  | .removed => .removed
  | .active => .editor

def remember (h : History) (m : Marker) : History :=
  if h = .owned ∨ m = .active ∨ m = .removed then .owned else .unrelated

theorem private_name (h : History) (m : Marker)
    (reserved : h = .owned ∨ m = .active ∨ m = .removed) :
    resolve h m ≠ .globalServer := by
  cases h <;> cases m <;> simp_all [resolve]

theorem invalid_needs_reconnect (h : History) :
    resolve h .invalid = .reconnect := rfl

@[coder_level 2] theorem ownership_survives (h : History) (m : Marker)
    (reserved : h = .owned ∨ m = .active ∨ m = .removed)
    (later : List Marker) (current : Marker) :
    resolve (later.foldl remember (remember h m)) current ≠ .globalServer := by
  have keep : later.foldl remember .owned = .owned := by
    induction later with
    | nil => rfl
    | cons x xs ih => simpa [remember] using ih
  have first : remember h m = .owned := by simp [remember, reserved]
  rw [first, keep]
  exact private_name _ _ (Or.inl rfl)

end Coder.Binding
