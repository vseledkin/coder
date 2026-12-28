import Coder.System.AccountedGoal
import Coder.System.GoalResume

/-! Fresh processes reopen one local session and issue explicit commands.
The reply supply is not a send permission. Only sent requests expose room,
and only settled replies add journal entries. Prices are supplied in cents. -/
namespace Coder.System.LifeReplay
open Lifecycle AccountedGoal

@[coder_level 1] structure Step where
  command : Command
  supply : List (Goal.Update × Nat) := []
  cents : Nat := 100

@[coder_level 1] def script : List Step := [
  {command := .replace ⟨1,13⟩ (some 135) .plain, supply := [(.pause,1)]},
  {command := .replace ⟨5,24⟩ (some 54) .plain},
  {command := .edit (some ⟨2,11⟩)},
  {command := .resume, supply := [(.progress,2),(.complete,3)]},
  {command := .edit (some ⟨3,11⟩), supply := [(.complete,4)]},
  {command := .replace ⟨4,12⟩ (some 54) .plain, supply := [(.progress,5),(.complete,6)]},
  {command := .resume}, {command := .clear},
  {command := .replace ⟨6,19⟩ (some 90) .plain, cents := 21}]

@[coder_level 0] def status : Goal.Status → Nat
  | .active => 1 | .paused => 2 | .complete => 3 | .budgetLimited => 4
  | .usageLimited => 5 | .blocked => 6

@[coder_level 0] def denial : Verdict → Nat
  | .confirmationRequired => 1 | .ended => 2 | .preflight => 3
  | .started | .saved => 0 | _ => 4

@[coder_level 1] structure Sample where
  joint : Joint
  journal : Nat := 0
  rooms : List Nat := []
  first : Option Joint := none

@[coder_level 3] def turn (cap : Option Nat) (s : Sample) (p : Goal.Update × Nat) : Sample :=
  let ask : Proposal := ⟨cap,.dispatch true⟩
  if result s.joint ask ≠ .sent then s else
  let held := advance s.joint ask
  let reply : Proposal := ⟨cap,.reply ⟨key held.localState,GoalResume.billed p.1 p.2⟩⟩
  let room := (held.localState.goal.bind Goal.State.budget).getD 0 - used held.localState
  {joint := advance held reply, first := some (s.first.getD held), rooms := s.rooms ++ [room],
   journal := s.journal + (decide (result held reply = .settled)).toNat}

@[coder_level 0] def bill (s : Joint) := [s.meter.bill.calls,s.meter.bill.cost / 10000000]

@[coder_level 4] def rows (graph : Bool) (n : Nat) (s : Joint) (log : Nat) : List Step → List (List Nat)
  | [] => []
  | x :: xs =>
    let cap := some (x.cents * 10000000)
    let reopened := advance s ⟨cap,.reopen⟩
    let req : Proposal := ⟨cap,.command x.command {}⟩
    let v := result reopened req
    let seed : Sample := {joint := advance reopened req, journal := log}
    let t := if v = .started then x.supply.foldl (turn cap) seed else seed
    let final := advance t.joint ⟨cap,.stop false⟩
    let goal := match final.localState.goal with
      | none => [0,0,0,0]
      | some g => [g.objective,status g.status,g.used,g.budget.getD 0]
    let before := match t.first with
      | none => [0,0,0]
      | some first => used first.localState :: bill first
    let row := [graph.toNat,n,t.rooms.length,denial v] ++ goal ++ bill final ++
      [t.rooms[0]?.getD 0,t.rooms[1]?.getD 0,t.journal,(graph && t.first.isSome).toNat] ++ before
    row :: rows graph (n+1) final t.journal xs

@[coder_level 4] def attempts : List Proposal :=
  [⟨none,.command (.replace ⟨1,13⟩ (some 135) .plain) {}⟩,⟨none,.dispatch true⟩,
   ⟨none,.reply ⟨⟨17,1,1,1⟩,GoalResume.billed .pause 1⟩⟩,⟨none,.command .clear {}⟩]

@[coder_level 4] theorem witnesses :
    let t := attempts.foldl advance (start 17)
    let cmd := Command.replace ⟨2,11⟩ (some 90) .plain
    Reachable (AccountedGoal.system 17) t ∧ t.localState.goal = none ∧
    t.meter.retired = 27 ∧ t.meter.bill.calls = 1 ∧
    result t ⟨some 10000000,.command cmd {}⟩ = .preflight ∧
    result t ⟨none,.command cmd {}⟩ = .started := by
  exact ⟨AccountedGoal.reachable 17 attempts,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.LifeReplay

@[coder_level 4] def Coder.goalLifecycle := [false,true].flatMap fun graph =>
  System.LifeReplay.rows graph 1 (System.AccountedGoal.start 17) 0 System.LifeReplay.script
