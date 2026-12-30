import Coder.System.Levels
/- Implicit continuation. Records arrive newest user message first.
   Local includes linked worktrees. Explicit IDs bypass this policy. -/
namespace Coder.Launch

@[coder_level 0] inductive Mode | terminal | printContinue | printResume
  deriving DecidableEq

@[coder_level 0] structure Session where
  id : Nat
  localProject : Bool
  active : Bool
  interactive : Bool

def eligible (mode : Mode) (s : Session) : Bool :=
  s.localProject && s.active && (mode != .terminal || s.interactive)

def latest (mode : Mode) : List Session → Option Session
  | [] => none
  | s :: rest => if eligible mode s then some s else latest mode rest

theorem newest (mode : Mode) (xs : List Session) (s : Session)
    (h : latest mode xs = some s) :
    eligible mode s = true ∧ ∃ before after, xs = before ++ s :: after ∧
      ∀ t ∈ before, eligible mode t = false := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases hx : eligible mode x with
    | true =>
      simp [latest, hx] at h
      subst x
      exact ⟨hx, [], xs, rfl, by simp⟩
    | false =>
      obtain ⟨ok, before, after, eq, skip⟩ := ih (by simpa [latest, hx] using h)
      refine ⟨ok, x :: before, after, by simp [eq], ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hx
      · exact skip t ht

theorem fresh_iff (mode : Mode) (xs : List Session) :
    latest mode xs = none ↔ ∀ t ∈ xs, eligible mode t = false := by
  induction xs with
  | nil => simp [latest]
  | cons x xs ih => cases hx : eligible mode x <;> simp [latest, hx, ih]

theorem terminal_scope (xs : List Session) (s : Session)
    (h : latest .terminal xs = some s) :
    s.localProject = true ∧ s.active = true ∧ s.interactive = true := by
  simpa [eligible, and_assoc] using (newest _ _ _ h).1

-- The default picker view has the same first choice as terminal -c.
def picker (xs : List Session) := xs.filter (eligible .terminal)

theorem picker_first (xs : List Session) :
    (picker xs).head? = latest .terminal xs := by
  unfold picker
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : eligible .terminal x <;> simp [latest, hx, ih]

theorem print_equivalent (xs : List Session) :
    latest .printContinue xs = latest .printResume xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [latest, eligible, ih]

end Coder.Launch
