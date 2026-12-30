import Coder.System.Levels
import Coder.Preferences
import Coder.Agent

/- Interactive session changes. The message count witnesses whether there
   are transcript items to branch from. A rejected fork leaves the caller
   in the same session, including any temporary launch options. -/
namespace Coder.Switch
open Preferences

@[coder_level 0] inductive Command | fork | fresh

@[coder_level 1] structure Destination where
  created : Bool
  current : State

def move (parent : State) (defaults : Settings) (launch : Flags) : Command → Destination
  | .fork =>
    if parent.messages = 0 then ⟨false, parent⟩
    else ⟨true, {parent with flags := {}}⟩
  | .fresh => ⟨true, {saved := active {saved := defaults, flags := launch}}⟩

@[coder_level 1] theorem empty_stays (s : State) (d : Settings) (f : Flags) (empty : s.messages = 0) :
    move s d f .fork = ⟨false, s⟩ := by
  simp [move, empty]

theorem fork_inherits (s : State) (d : Settings) (f : Flags) (used : s.messages ≠ 0) :
    let dest := move s d f .fork
    dest.created = true ∧ dest.current.messages = s.messages ∧
    active dest.current = s.saved := by
  simp [move, used, active]

-- A later resume of the branch cannot resurrect the parent's temporary flags.
@[coder_level 3] theorem branch_history (s : State) (d : Settings) (f : Flags) (used : s.messages ≠ 0)
    (events : List Event) :
    let branch := (move s d f .fork).current
    active (step (events.foldl step branch) (.resume {})) = events.foldl persist s.saved := by
  simp [move, used, reopen]

@[coder_level 1] theorem clean_start (s : State) (d : Settings) (f : Flags) :
    let dest := move s d f .fresh
    dest.created = true ∧ dest.current.messages = 0 ∧
    dest.current.saved = active {saved := d, flags := f} := by
  exact ⟨rfl, rfl, rfl⟩

-- The old cap is replaced on a session switch. An explicit command-line
-- limit applies to every prompt in this process.
@[coder_level 0] structure Budget where
  cli : Option Nat
  saved : Option Nat

@[coder_level 0] def select (b : Budget) (target : Option Nat) : Budget := {b with saved := target}

@[coder_level 1] def limit (b : Budget) := b.cli.getD (b.saved.getD 4294967295)

@[coder_level 3] theorem selected_bound (b : Budget) (target : Option Nat) (allow : Bool)
    (replies : List Agent.Reply) :
    (Agent.run (limit (select b target)) allow replies).calls ≤
      b.cli.getD (target.getD 4294967295) :=
  (Agent.valid_history _ _ _).1

end Coder.Switch
