import Coder.System.Levels
import Coder.Sigil.Standalone
import Coder.Sigil.Spending

/-! The CLI rejects conflicting selectors before task startup. Configuration
checks see the effective policy and provider under the task lease. The cost
projection takes quoted or unknown amounts, never inferred token prices. -/
namespace Coder.SigilStandaloneGuard
open SigilStandalone SigilWorkspace

@[coder_level 1] structure Selection where
  cli : SigilSession.Request := {}
  responses : Bool := true
  full : Bool := true
  taskLimit : Nat := 1000

-- A CLI limit is validated, not truncated. In the absence of an override,
-- task defaults, unlimited settings and larger saved limits share a ceiling.
@[coder_level 0] def effective (s : Selection) := min 65536 s.taskLimit

@[coder_level 0] inductive Stage | arguments | configuration | run deriving DecidableEq

@[coder_level 1] def stage (s : Selection) :=
  if SigilSession.admit s.cli then
    if s.responses && s.full && effective s > 0 then Stage.run else .configuration
  else .arguments

@[coder_level 1] theorem valid (s : Selection) (h : stage s = .run) :
    s.cli.reviewed ∧ ¬s.cli.bash ∧ s.cli.oneHost ∧ s.responses ∧ s.full ∧
    0 < effective s ∧ effective s ≤ 65536 := by
  simp [stage] at h
  have := SigilSession.restricted s.cli (by grind)
  have := Nat.min_le_left 65536 s.taskLimit
  unfold effective at *
  grind

-- The order corresponds to CLI-only failures followed by errors under the lease.
@[coder_level 0] def bad : List Selection := [
  {cli := {reviewed := false}}, {cli := {bash := true}}, {cli := {bash := true}},
  {cli := {oneHost := false}}, {cli := {oneHost := false}}, {cli := {full := false}},
  {cli := {limit := 65537}}, {responses := false}, {full := false}, {taskLimit := 0}]

@[coder_level 1] theorem denied : ∀ s ∈ bad, stage s ≠ .run := by decide

@[coder_level 1] def selection (s : Selection) (i : Nat) :=
  let step := stage s
  let sent := (step == .run).toNat
  [i, match step with | .arguments => 2 | .configuration => 1 | .run => 0,
   (step == .configuration).toNat, sent, sent]

-- Only the invocation chooses the host. Neither the saved agent bit nor
-- a local fixture marker can grant a dispatcher to a borrowed task.
@[coder_level 2] theorem no_dispatch (frames : List Bool) (live : Grant) (file : Bool) (call : Call) :
    perform (dispatch (frames.foldl attenuate (grant .session)) live) file call = .skipped := by
  cases live <;> simp [no_escalation, grant, dispatch, perform]

-- One outer turn. Native reserves a skipped slot for an unsolicited call;
-- a reviewed tool-free controller rejects the reply before reservation.
def stop (graph unsolicited : Bool) : List Nat :=
  let invalid := graph && unsolicited
  let reply := if unsolicited then Agent.Reply.bash else .empty
  let turn := SigilHosts.engine (if graph then .graph else .native) [reply]
  let exhausted := !invalid && turn.status == .exhausted
  [unsolicited.toNat, graph.toNat, invalid.toNat, exhausted.toNat,
   if invalid then 0 else turn.tools, turn.runs, turn.calls]

theorem denied_once (graph unsolicited : Bool) :
    (stop graph unsolicited).drop 5 = [0,1] := by cases graph <;> cases unsolicited <;> rfl

-- Admission precedes input submission even though the task host publishes
-- a terminal JSON result for a rejected follow-up. This projection ignores
-- that status, but includes the saved prompts, sends and headless result.
def followup (s : State) (cap spent : Option Nat) (pid prompt answer : Nat) :=
  if Spending.policy cap spent = .allow then invoke s ⟨pid,true,some prompt⟩ answer else s

@[coder_level 1] theorem no_input (s : State) (cap spent : Option Nat) (pid prompt answer : Nat)
    (blocked : Spending.policy cap spent ≠ .allow) :
    followup s cap spent pid prompt answer = s := by simp [followup, blocked]

theorem headless_preserved (s : State) (free : s.live = none) (cap spent : Option Nat)
    (pid prompt answer : Nat) :
    (followup s cap spent pid prompt answer).result = s.result := by
  unfold followup
  split
  · exact (result_persistence s free pid prompt answer true).1
  · rfl

end Coder.SigilStandaloneGuard

open Coder.SigilStandaloneGuard in
@[coder_level 1] def Coder.sigilTaskAdmission := bad.zipIdx.map fun (s,i) => selection s i

open Coder.SigilStandaloneGuard in
def Coder.sigilTaskStops := [false,true].flatMap fun call => [stop false call, stop true call]

-- The same cumulative cap policy predicts both clients. The task observations
-- come from separate processes and are not copied from the print receipts.
@[coder_level 2] def Coder.sigilTaskSpending := Coder.sigilSpending
