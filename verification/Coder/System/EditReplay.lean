import Coder.System.EditReview

/-! Two serialized writers of one logical session. The terminal's status
is not advanced by peer work, a lock miss, or a draft restoration. Only a
fresh inspection in case 1 shows the completion before the final Enter. -/
namespace Coder.System.IdleEdit.Replay
open Lifecycle AccountedGoal

@[coder_level 2] def prior (paused : Bool) : List Proposal :=
  [⟨none,.command (.replace ⟨1,13⟩ (some 100) .plain) {}⟩,⟨none,.dispatch true⟩,
   ⟨none,.reply ⟨⟨17,1,1,1⟩,GoalResume.billed .pause 1⟩⟩,⟨none,.stop false⟩,
   ⟨none,.reopen⟩,⟨none,.command .resume {}⟩,⟨none,.dispatch true⟩,
   ⟨none,.reply ⟨⟨17,1,2,1⟩,GoalResume.billed (if paused then .pause else .complete) 2⟩⟩,
   ⟨none,.stop false⟩,⟨none,.reopen⟩]

@[coder_level 2] def state (paused : Bool) := (prior paused).foldl advance (start 17)

@[coder_level 1] def snapshot (s : Joint) : List Nat :=
  let fields := match s.localState.goal with
    | none => [0,0,0,0]
    | some g => [g.objective,LifeReplay.status g.status,g.used,g.budget.getD 0]
  fields ++ LifeReplay.bill s

@[coder_level 2] def inspect (s : Joint) : Bool :=
  match result s ⟨none,.command .inspect {}⟩ with
  | .shown (some g) => g.status == .complete
  | _ => false

@[coder_level 2] def display (n : Nat) (s : Joint) : Bool :=
  let old := ((prior (n == 0)).take 4).foldl advance (start 17)
  let before := if n == 1 then s else old
  -- Only this finite fixture uses the run number for the allocation:
  -- each of its two launches is distinct and any reload denies permission.
  Review.approved s.localState.run before (n != 1)
    (some [.composer 96 (inspect before) before.localState.run])

-- Case 3: the first Enter misses the lock after the peer has sent,
-- before it posts its reply. The second submission sees the refreshed
-- writer but does not retroactively display its status to the first Enter.
@[coder_level 3] def restored : Pending :=
  let ps := prior false
  let old := (ps.take 4).foldl advance (start 17)
  let s : Pending := ⟨old,inspect old,some ⟨2,11⟩⟩
  peer (submit (peer s ((ps.drop 4).take 3)) false {} none) (ps.drop 7)

@[coder_level 3] theorem restored_unseen :
    restored.writer = state false ∧ restored.shown = false ∧
    restored.draft = some ⟨2,11⟩ ∧ reclaim restored true {} none = none ∧
    submit restored true {} none = restored := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] def attempt (guarded : Bool) (n : Nat) (s : Joint) : LifeReplay.Sample :=
  let seen := display n s
  let q : Pending := if n == 3 then {restored with shown := restored.shown && seen} else ⟨s,seen,some ⟨2,11⟩⟩
  match reclaim {q with shown := !guarded || q.shown} true {} none with
  | none => {joint := q.writer}
  | some p =>
    let t : LifeReplay.Sample := {joint := advance q.writer p}
    if result q.writer p == .started then LifeReplay.turn none t (.complete,3) else t

@[coder_level 4] def row (graph : Bool) (n : Nat) : List Nat :=
  let s := state (n == 0)
  let t := attempt true n s
  let final := advance t.joint ⟨none,.stop false⟩
  [graph.toNat,n] ++ snapshot s ++ [t.rooms.length,t.rooms.headD 0,
    (6 + graph.toNat) * t.journal,(s.meter.bill.calls == final.meter.bill.calls).toNat] ++ snapshot final

@[coder_level 3] theorem contrast :
    let s := state false
    let p := state true
    Reachable (AccountedGoal.system 17) s ∧ Reachable (AccountedGoal.system 17) p ∧
    snapshot s = [1,3,54,100,2,3] ∧ snapshot p = [1,2,54,100,2,3] ∧
    (attempt true 2 s).joint = s ∧ (attempt true 3 s).joint = s ∧
    (attempt false 2 s).rooms = [46] ∧ (attempt true 1 s).rooms = [46] ∧
    snapshot (attempt true 1 s).joint = [2,3,81,100,3,6] ∧
    snapshot (attempt true 0 p).joint = [2,2,54,100,2,3] := by
  exact ⟨AccountedGoal.reachable 17 (prior false),AccountedGoal.reachable 17 (prior true),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.IdleEdit.Replay

@[coder_level 4] def Coder.idleGoalEdit := [false,true].flatMap fun graph =>
  (List.range 4).map (System.IdleEdit.Replay.row graph)
