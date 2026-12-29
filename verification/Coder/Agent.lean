import Coder.System.Levels
/- One prompt with a fixed Bash permission, one tool at most per reply,
   no steering, compaction or queued prompts. Count replies, not HTTP retries. -/
namespace Coder.Agent

@[coder_level 0] inductive Reply | answer | empty | cutoff | bash | incomplete
  deriving DecidableEq

@[coder_level 0] inductive Status | running | done | exhausted | error
  deriving DecidableEq

@[coder_level 1] structure Turn where
  status : Status := .running
  calls : Nat := 0
  tools : Nat := 0
  runs : Nat := 0
  blanks : Nat := 0

@[coder_level 1] def nextStatus (r : Reply) (blanks calls limit : Nat) : Status :=
  if r = .answer then .done
  else if blanks ≥ 3 then .error
  else if calls ≥ limit then .exhausted
  else .running

@[coder_level 1] def step (limit : Nat) (allow : Bool) (t : Turn) (r : Reply) : Turn :=
  if t.status ≠ .running ∨ t.calls ≥ limit then t else
    let blanks := if r = .empty then t.blanks + 1 else 0
    { status := nextStatus r blanks (t.calls + 1) limit
      calls := t.calls + 1
      tools := if r = .bash ∨ r = .incomplete then t.tools + 1 else t.tools
      runs := if allow ∧ r = .bash then t.runs + 1 else t.runs
      blanks }

@[coder_invariant] def Valid (limit : Nat) (allow : Bool) (t : Turn) : Prop :=
  t.calls ≤ limit ∧ t.tools ≤ t.calls ∧ t.runs ≤ t.tools ∧
  (allow = false → t.runs = 0) ∧ (t.status = .running → t.blanks < 3)

theorem preserves (limit : Nat) (allow : Bool) (t : Turn) (r : Reply)
    (h : Valid limit allow t) : Valid limit allow (step limit allow t r) := by
  unfold step
  split
  · exact h
  · cases r <;> cases allow <;> simp_all [Valid, nextStatus] <;> grind

def run (limit : Nat) (allow : Bool) (rs : List Reply) : Turn :=
  rs.foldl (step limit allow) {}

theorem valid_history (limit : Nat) (allow : Bool) (rs : List Reply) :
    Valid limit allow (run limit allow rs) := by
  have init : Valid limit allow {} := by simp [Valid]
  unfold run
  generalize ({} : Turn) = t at *
  induction rs generalizing t with
  | nil => exact init
  | cons r rs ih => exact ih _ (preserves limit allow t r init)

@[coder_level 1] theorem incomplete_never_executes (limit : Nat) (allow : Bool) (t : Turn) :
    (step limit allow t .incomplete).runs = t.runs := by simp [step]; split <;> rfl

theorem terminal_stable (limit : Nat) (allow : Bool) (t : Turn)
    (h : t.status ≠ .running) (rs : List Reply) : rs.foldl (step limit allow) t = t := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa [step, h] using ih

end Coder.Agent
