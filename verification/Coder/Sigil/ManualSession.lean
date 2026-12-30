import Coder.System.Levels
import Coder.Sigil.Manual
import Coder.Spending

/-! The explicit `/compact` command is a caller operation. It receives a
single child binding, not a fresh user prompt or permission to run tools.
The first automatic submission is ambiguous, so the session total is unknown.
The later admitted summary is assumed valid and smaller than its source. -/
namespace Coder.SigilManualSession

@[coder_level 0] inductive Outcome | unchanged | denied | replaced deriving DecidableEq

def command (work : Bool) (cap : Option Nat) : Outcome :=
  if !work then .unchanged
  else if SigilManual.allowed true (Spending.policy cap none == .allow) 1 1 then .replaced
  else .denied

@[coder_level 1] theorem no_work (cap : Option Nat) : command false cap = .unchanged := rfl

theorem admission (cap : Option Nat) :
    command true cap = .replaced ↔ cap = none := by
  cases cap <;> simp [command, Spending.policy, Spending.rules, Spending.Pattern.test,
    SigilManual.only_caller] <;> rfl

theorem capped (limit : Nat) : command true (some limit) = .denied := rfl

-- Empty manual command, main answer, lost automatic summary, refused main
-- response, explicit manual command. A retry never erases the lost posting.
def row (cap : Option Nat) :=
  let commands := [command false none, command true cap]
  let main := 2
  let lost := 1
  let successful := commands.count .replaced
  let summaries := lost + successful
  [commands.length, commands.count .unchanged, summaries, main + summaries,
   successful, lost + commands.count .denied, main]

@[coder_level 1] theorem no_extra_prompt (cap : Option Nat) :
    (row cap)[6]? = some 2 ∧ (row cap)[3]? = some (3 + (command true cap == .replaced).toNat) := by
  cases cap <;> exact ⟨rfl, rfl⟩

end Coder.SigilManualSession

def Coder.sigilManualSession := [SigilManualSession.row none, SigilManualSession.row (some 1)]
