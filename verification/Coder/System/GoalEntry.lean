import Coder.System.BorrowRun

/-! Console::goal checks before saving an active goal. Console::turn
checks again before recording its prompt. These are separate from the raw
check in run_session and the goal-augmented Local::permissions. Assume the
intervening non-permission operations succeed, a fresh /goal submission,
no compaction, no update_goal call and a single complete Bash response. -/
namespace Coder.System.Authority.BoundRequest
open TerminalRecheck (Check Samples validate)

@[coder_level 1] structure Probe where
  goal : Check
  prompt : Check
  host : Reads
  reply : Samples

@[coder_level 1] def augment (x : Check) := {x with action := .workspaceGoal}
@[coder_level 1] def checks (p : Probe) := augment p.goal :: augment p.prompt :: phases p.host

variable (j : Job)
@[coder_level 2] def workspace (x : Check) := x.action == .workspace && validate (origin j) (augment x)

@[coder_level 0] inductive Outcome where
  | beforeSave | beforePrompt | host (whereAt : Stop) | response (outcome : TerminalRecheck.Result)
  deriving DecidableEq

@[coder_level 3] def observe (p : Probe) : Outcome :=
  if !workspace j p.goal then .beforeSave
  else if !workspace j p.prompt then .beforePrompt
  else match result j p.host p.reply with
    | none => .host (issue j p.host)
    | some r => .response r

@[coder_level 3] theorem response (p : Probe) (r : TerminalRecheck.Result) :
    observe j p = .response r ↔ workspace j p.goal ∧ workspace j p.prompt ∧
      issue j p.host = .sent ∧ TerminalRecheck.run (origin j) (turn j) p.reply = r := by
  by_cases h : issue j p.host = .sent <;> simp [observe,result,h] <;> grind

@[coder_level 3] theorem through {p : Probe} {r : TerminalRecheck.Result}
    (h : observe j p = .response r) :
    p.goal.action = .workspace ∧ p.prompt.action = .workspace ∧ p.host.raw.action = .workspace ∧
    (∀ x ∈ checks p, Aligned j x) ∧ TerminalRecheck.accepted (origin j) (turn j) := by
  obtain ⟨a,b,c,_⟩ := (response j p r).mp h
  simp only [workspace,Bool.and_eq_true,beq_iff_eq] at a b
  obtain ⟨raw,ok,all⟩ := (sent j p.host).mp c
  refine ⟨a.1,b.1,raw,?_,ok⟩
  intro x hx
  apply aligned j
  simp only [checks,List.mem_cons] at hx
  rcases hx with rfl|rfl|inside
  · exact a.2
  · exact b.2
  · exact all _ inside

-- The same active goal seen by the Bash preview must settle. Supplying a
-- completed-goal update along with the singleton Bash call is not allowed.
@[coder_level 3] theorem preview :
    GoalBatch.preview (turn j).state.goal (turn j).receipt.amount {} = (posted j).goal := by
  unfold GoalBatch.preview posted Session.posted
  rw [j.single]; rfl

end Coder.System.Authority.BoundRequest
