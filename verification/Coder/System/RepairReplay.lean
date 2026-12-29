import Coder.System.PickReplace
import Coder.System.PickReplay

/-! Isolated native chat with a parked ASCII draft. Codes for the three
model IDs on one fixed route: base 1, pick 2, next 3. Successful validation,
publication, draft insertion at the parked cursor and simple user/answer
pairs are scenario assumptions checked by independent observations. -/
namespace Coder.System.RepairReplay
open PickReclaim PickLock PickReplace
open PickReplay (cfg fd empty)

@[coder_level 0] inductive Cut where
  | normal | broken | gone
  deriving DecidableEq

@[coder_level 1] def check (k : Cut) : Refresh.Checks := {config := k != .broken}
@[coder_level 1] def path (k : Cut) : LockIdentity.Sample := if k == .gone then .missing else .path fd
@[coder_level 1] def site (k : Cut) : Replacement := ⟨true,k == .gone,some []⟩
@[coder_level 1] def screen : Screen := ⟨.native,"redblue",["old question"]⟩
@[coder_level 1] def rowChoice (m : Nat) := Choice.native 1 ((1,8),m)
@[coder_level 1] def input (m : Nat) : Input := ⟨command (rowChoice m),some (rowChoice m)⟩

@[coder_level 2] def attempt (k : Cut) :=
  recover fd cfg empty 4 (path k) (check k) (site k) screen (input 2) {unfinished := some screen.text}

@[coder_level 2] def replaced (k : Cut) :=
  (replacement (LockIdentity.apply fd cfg empty.lock (.reclaim 4 (path k))).1 (site k)).isSome

@[coder_level 2] def next (k : Cut) :=
  if replaced k then empty else PickRepair.idle (claim fd cfg empty 4 (path k) (check k)).2

@[coder_level 2] def revised (k : Cut) :=
  let t := (attempt k).1.text
  (t.take 3).toString ++ " " ++ (t.drop 3).toString

@[coder_level 2] def ready (k : Cut) := claim fd cfg (next k) 4 (.path fd) {}

@[coder_level 2] def deliver (k : Cut) :=
  let t := {(attempt k).1 with text := revised k}
  (enter t none {}).2.bind fun (_,i) => (handle t i {} (ready k).1).2

@[coder_level 2] def again (k : Cut) :=
  let s := PickRepair.idle (ready k).2
  (handle {side := .native} (input 3) {} (claim fd cfg s 4 (.path fd) {}).1).2

@[coder_level 3] theorem contrast :
    (attempt .normal).2 = some (.native,input 2) ∧ attempt .broken = (screen,none) ∧
    attempt .gone = ({screen with history := []},none) ∧
    ((next .broken).localView 4).force = true := by
  exact ⟨rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem restored (k : Cut) :
    deliver k = some (.native,⟨"red blue",none⟩) ∧ again k = some (.native,input 3) := by
  cases k <;> exact ⟨rfl,rfl⟩

@[coder_level 3] def row (k : Cut) : List Nat :=
  let a := attempt k
  let accepted := a.2 == some (.native,input 2)
  let invalid := (claim fd cfg empty 4 (path k) (check k)).1 == .invalid
  let moved := replaced k
  let same := (!moved).toNat
  let parked := a.1.text == screen.text
  -- Search every suffix: String.contains does not reduce under kernel decide.
  let draftChars := a.1.text.toList
  let leaked := (List.range (draftChars.length + 1)).any fun n =>
    (command (rowChoice 2)).toList.isPrefixOf (draftChars.drop n)
  let m := if accepted then 2 else 1
  let old := if moved then [] else [10,11]
  let sent := deliver k == some (Side.native,⟨"red blue",none⟩)
  let picked := again k == some (Side.native,input 3)
  let draft := old ++ (if sent then [20,21] else [])
  let live := draft ++ (if picked then [30,31] else [])
  let calls := live.length / 2
  [k.ctorIdx,1,1,1,(k == .broken).toNat,(k == .gone).toNat,accepted.toNat,
    invalid.toNat,invalid.toNat,moved.toNat,1,parked.toNat,leaked.toNat,
    (next k).lock.core.held.isNone.toNat,same,same,same,invalid.toNat,m,m,1,(revised k == "red blue").toNat,
    if sent then m else 0,old.count 11,draft.count 20,sent.toNat,picked.toNat,if picked then 3 else 0,
    (sent && picked).toNat,live.length,1,calls,calls,picked.toNat,moved.toNat,1]

end Coder.System.RepairReplay
namespace Coder
open System.RepairReplay
@[coder_level 3] def repairPick := [Cut.normal,.broken,.gone].map row
end Coder
