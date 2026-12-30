import Coder.System.Levels
import Coder.Sigil.Consistency

/-! Offline observation contract for the first Sigil CLI. Node IDs here
encode fixture sites, not the runtime's representation. Compare observable
visits, not just the final model answer or a claimed validation result. -/
namespace Coder.SigilReplay
open Agent

@[coder_level 0] def status : Status → Nat
  | .done => 0
  | .error => 1
  | .exhausted => 2
  | .running => 3

-- Open once; BeginTurn, Prepare, Ask, ClassifyText and FinishTurn for
-- each delivered reply. A final exhausted BeginTurn doesn't issue a call.
@[coder_level 2] def retry (limit : Nat) (rs : List Reply) : List Nat :=
  let t := rs.foldl (SigilCoder.advance limit false) ({} : Turn)
  [status t.status, t.calls, 1] ++ (List.replicate t.calls [2,3,4,5,6]).flatten ++
    (if t.status = .exhausted then [2] else [])

theorem retry_projection (limit : Nat) (rs : List Reply) :
    (retry limit rs).take 2 = [status (Agent.run limit false rs).status,
                             (Agent.run limit false rs).calls] := by
  simp [retry, SigilCoder.history_agrees]

@[coder_level 1] def pureLoop (x fuel : Nat) : List Nat :=
  if fuel = 0 then [4,0] else
  if fuel = 1 ∨ x < 3 then [4,0,7] ++ List.replicate (fuel - 1) 8 else [0,0,7,8]

@[coder_level 1] theorem pure_terminates (x fuel : Nat) :
    (pureLoop x fuel).head? = some 0 ↔ 2 ≤ fuel ∧ 3 ≤ x := by
  unfold pureLoop
  split <;> simp <;> grind

@[coder_level 0] def scripts : List (Nat × List Reply) := [
  (4, [.empty,.empty,.empty,.answer]), (3, [.empty,.empty,.answer]),
  (2, [.empty,.empty,.answer]), (3, [.empty,.empty,.empty]),
  (6, [.empty,.empty,.cutoff,.empty,.empty,.answer])]

@[coder_level 2] def executions := [[0,0,7], pureLoop 3 2, pureLoop 2 3, [301,0]] ++
  scripts.map (fun (limit,rs) => retry limit rs)

@[coder_level 1] def guards (arms : List (Sigil.Arm Bool)) : List Nat :=
  let table := Sigil.table arms none
  let bad := (0 :: Sigil.cuts arms).filter (fun x => (Sigil.route table x).isNone)
  match bad.min? with
  | none => [0]
  | some x => [if (table.enabled x).isEmpty then 202 else 201, x]

-- Missing input, bypassed producer, overlap, gap, closed component, recursion.
@[coder_level 1] def invalid := [[101], [103], guards [⟨0,some 3,true⟩,⟨2,none,false⟩],
  guards [⟨0,some 2,true⟩,⟨3,none,false⟩], [203], [204]]

@[coder_level 1] theorem witnesses : invalid = [[101],[103],[201,2],[202,2],[203],[204]] := by decide

end Coder.SigilReplay

@[coder_level 2] def Coder.sigilReplay := SigilReplay.executions ++ SigilReplay.invalid

-- Sorted (source, outcome, target, guard) rows from the independent Retry
-- diagram. Sites 1..6 are open, turn, context, ask, classify, finish;
-- destinations 0/10/11 denote success, TurnLimit and EmptyReply.
@[coder_level 0] def Coder.sigilGraph : List (List Nat) :=
  [[0,0,1,0], [1,1,2,0], [2,1,3,0], [2,2,10,0], [3,1,4,0], [4,3,5,0],
   [5,4,6,0], [5,5,6,0], [5,6,6,0], [6,5,2,Coder.SigilCoder.threshold],
   [6,5,11,1], [6,6,0,0], [6,7,2,0]]
