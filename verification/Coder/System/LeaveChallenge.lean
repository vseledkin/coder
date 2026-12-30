import Coder.System.LeaveLease

/-! Reachable delegated prompt, followed by an idle terminal selection.
Exercise distinct refusal cuts without fabricating a disconnected picker. -/
namespace Coder.System.LeaveChallenge
open LeaveGuard HandoffReturn LeaveLease
open HandoffOpen.Controls (choice)
open HandoffPrompt.Controls (edit replies)

@[coder_level 1] def good : Sample := ⟨(1,9),true,true⟩
@[coder_level 1] def replaced : Sample := ⟨(1,10),true,true⟩
@[coder_level 2] def choose : Request :=
  ⟨⟨((1,9),5),true⟩,good,true,good,true,true,true,5,good⟩

@[coder_level 3] def test (i : Idle) (x : Request) (events := replies) :=
  (HandoffPrompt.run choice [20,21] edit (.typed 30) events).bind fun z => replay z i x

@[coder_level 3] theorem cuts :
    let i : Idle := ⟨false,{},[20,21]⟩
    let declined := some (Replay.mk [20,21] none)
    test i choose = some ⟨[20,21],some ((1,9),5)⟩ ∧
    test i choose [] = none ∧ test i choose [.report true] = none ∧
    test i {choose with leave := false} = none ∧
    test i {choose with first := replaced} = none ∧
    test i {choose with second := replaced} = none ∧
    test i {choose with second := {good with compatible := false}} = none ∧
    test i {choose with configure := false} = none ∧
    test i {choose with last := replaced} = declined ∧
    test i {choose with last := {good with observed := (2,9)}} = declined ∧
    test i {choose with last := {good with credentials := false}} = declined ∧
    test i {choose with argument := 3} = declined := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- A second writer can change native history while the terminal is idle.
-- A stale metadata hit is a counterexample without text coherence.
@[coder_level 3] theorem changed :
    let current : Idle := ⟨false,{},[20,21,44]⟩
    let reload := {current with checks := {revision := some false}}
    let foreign := {reload with checks := {reload.checks with sameId := false}}
    ¬Coherent current [20,21] ∧
    test current choose = some ⟨[20,21],some choose.pick.row⟩ ∧
    test reload choose = some ⟨[20,21,44],some choose.pick.row⟩ ∧
    test foreign choose = none ∧
    test {current with force := true} choose = test reload choose := by
  refine ⟨fun h => ?_,rfl,rfl,rfl,rfl⟩
  have bad : [20,21] = [20,21,44] := h rfl
  contradiction

@[coder_level 3] theorem witness (fd : LockIdentity.Identity) (c : Session.Config)
    (seed : GoalResume.Saved) (ok : GoalResume.Consistent c seed) :
    let k : Lease.Key := ⟨6,1⟩
    let s := Refresh.claimed fd (Refresh.initial seed) k
    ∃ z, HandoffPrompt.run choice [20,21] edit (.typed 30) replies = some z ∧
      z.state.phase = .offline ∧ z.state.picker.prompts = [30] ∧
      exitAt s ⟨6,0⟩ {} [20,21] choose z = none ∧
      exitAt s k {} [20,21] choose z = some ⟨[20,21],some choose.pick.row⟩ ∧
      Reachable (Refresh.system fd c seed) (Refresh.updated s k .current) := by
  intro k s
  have start : Reachable (Refresh.system fd c seed) (Refresh.initial seed) := .start ⟨rfl,ok⟩
  have reclaim : Reachable (Refresh.system fd c seed) s :=
    .next (e := Refresh.Event.reclaim 6 (.path fd) (.lease (.acquired k))) start
      (Refresh.Step.take (fd := fd) (c := c) 6 rfl)
  let result := HandoffPrompt.run choice [20,21] edit (.typed 30) replies
  let z := result.get (by rfl)
  have path : HandoffPrompt.run choice [20,21] edit (.typed 30) replies = some z := rfl
  have success : exitAt s k {} [20,21] choose z = some ⟨[20,21],some choose.pick.row⟩ := rfl
  refine ⟨z,path,rfl,rfl,rfl,success,?_⟩
  exact (owned (HandoffPrompt.framed path) reclaim (fun _ => rfl) (fun _ => rfl) success).1

end Coder.System.LeaveChallenge
