import Coder.System.Refresh
import Coder.System.LifeReplay

/-! One idle terminal with an old session record, with an optional peer
edit on the same stable lock. Model only successful directory, route,
meter, read and lock checks. Both the fast path and reload must validate the
record. A session.json-only edit need not cause a reload. -/
namespace Coder.System.Stale
open Lifecycle AccountedGoal

@[coder_level 1] structure Identity where
  id : Nat
  cwd : Nat
  deriving DecidableEq

-- The stamp here is an observed file revision, not an objective version.
@[coder_level 1] structure Record where
  identity : Identity
  stamp : Nat

@[coder_level 1] def sample (old disk : Record) : Refresh.Checks :=
  {revision := some (decide (disk.stamp = old.stamp)),
   sameId := decide (disk.identity.id = old.identity.id),
   sameCwd := decide (disk.identity.cwd = old.identity.cwd)}

@[coder_level 2] theorem outcome (old disk : Record) (force : Bool) :
    Refresh.check force (sample old disk) =
      if disk.identity = old.identity then
        if force ∨ disk.stamp ≠ old.stamp then .reloaded else .current
      else .incompatible := by
  rcases old with ⟨⟨a,b⟩,x⟩
  rcases disk with ⟨⟨i,j⟩,y⟩
  by_cases same : y = x <;> cases force <;> simp [Refresh.check,Refresh.reload,sample,same] <;> grind

-- The old fast path accepted this sample on the title read alone.
@[coder_level 2] theorem fast_path (old disk : Record) (unchanged : disk.stamp = old.stamp) :
    let x := sample old disk
    x.titleRead = true ∧ x.revision = some true ∧
    (Refresh.check false x = .current ↔ disk.identity = old.identity) := by
  simp [sample,unchanged,Refresh.current_iff]
  cases disk.identity; cases old.identity; simp

@[coder_level 1] def request (cap : Option Nat) : Proposal := ⟨cap,.command .resume {}⟩

-- None is a fatal refresh, not an accepted CLI command with a denial.
-- The supplied joint state is the last durable state; `current` assumes
-- a coherent cache just as Refresh.Step.refresh does.
@[coder_level 3] def enter (old disk : Record) (force : Bool) (s : Joint) (cap : Option Nat) :
    Option (Verdict × Joint) :=
  let check := Refresh.check force (sample old disk)
  if check = .reloaded ∨ check = .current then
    some (result s (request cap),advance s (request cap))
  else none

@[coder_level 3] theorem guard (old disk : Record) (force : Bool) (s : Joint) (cap : Option Nat) :
    (enter old disk force s cap = none ↔ disk.identity ≠ old.identity) ∧
    (disk.identity = old.identity → enter old disk force s cap =
      some (result s (request cap),advance s (request cap))) := by
  by_cases h : disk.identity = old.identity <;> simp [enter,outcome,h] <;> grind

@[coder_level 3] theorem resume (old disk : Record) (force : Bool) (s : Joint) (cap : Option Nat)
    (valid : AccountedGoal.Valid old.identity.id s)
    (idle : s.localState.pending = false) {g : Goal.State} (goal : s.localState.goal = some g) :
    ((∃ t, enter old disk force s cap = some (.started,t)) ↔
      disk.identity = old.identity ∧ allowed s.meter cap ∧ g.status ≠ .complete ∧
      g.status ≠ .budgetLimited ∧ room g) ∧
    ∀ t, enter old disk force s cap = some (.started,t) →
      AccountedGoal.Valid old.identity.id t ∧ t.meter = s.meter ∧
      t.localState = {s.localState with
        run := s.localState.run + 1,issued := 0,
        goal := some {g with status := .active, turn := 1}} := by
  let a := request cap
  have launch := restart idle goal {admission := allowed s.meter cap}
  have eq : result s a = (command s.localState .resume {admission := allowed s.meter cap}).1 := by
    simp [result,a,request,authorize,Lifecycle.apply]
  have endState : (advance s a).localState = (command s.localState .resume
      {admission := allowed s.meter cap}).2 := by
    simp [advance,a,request,authorize,next,Lifecycle.apply]
  by_cases same : disk.identity = old.identity
  · rw [(guard old disk force s cap).2 same]
    constructor
    · simp [same,← show a = request cap from rfl,eq,launch.1,Checks.pass]
    · intro t hit
      obtain ⟨started,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨AccountedGoal.preserve valid a,rfl,endState.trans (launch.2 (eq.symm.trans started))⟩
  · rw [(guard old disk force s cap).1.mpr same]; simp [same]

-- After a successful peer edit, even an arbitrarily late callback with
-- the previous objective version cannot rewrite the refreshed ledger.
@[coder_level 3] theorem obsolete {owner : Nat} {s : Joint} (valid : AccountedGoal.Valid owner s)
    (idle : s.localState.pending = false) {g : Goal.State} (goal : s.localState.goal = some g)
    (text : Text) (r : Reply Session.Receipt) (before : r.key.revision = s.localState.revision)
    (xs : List Proposal) (cap : Option Nat) :
    let edit : Proposal := ⟨none,.command (.edit (some text)) {}⟩
    let u := advance s edit
    let t := xs.foldl advance u
    let a : Proposal := ⟨cap,.reply r⟩
    result s edit = .saved → u.localState.goal = some {g with objective := text.label} ∧
      u.meter = s.meter ∧ result t a = .stale ∧ advance t a = t := by
  intro edit u t a saved
  let x : Checks := {admission := allowed s.meter none}
  have hit : (command s.localState (.edit (some text)) x).1 = .saved := by
    simpa [result,edit,authorize,Lifecycle.apply,x] using saved
  have eq : u.localState = (command s.localState (.edit (some text)) x).2 := by
    simp [u,advance,edit,authorize,next,Lifecycle.apply,x]
  have proof := edits idle goal text x
  have dead : Retired u.localState r.key := by
    right; left
    rw [eq,proof.2.2.2 (.inr hit),before]; omega
  exact ⟨eq ▸ (proof.2.2.1 hit).2,rfl,AccountedGoal.stale (AccountedGoal.preserve valid edit) r dead xs cap⟩

@[coder_level 0] def cap : Option Nat := some 1000000000

@[coder_level 3] def seed : List Proposal :=
  [⟨cap,.command (.replace ⟨1,13⟩ (some 100) .plain) {}⟩,⟨cap,.dispatch true⟩,
   ⟨cap,.reply ⟨⟨17,1,1,1⟩,GoalResume.billed .pause 1⟩⟩,⟨cap,.stop false⟩]

@[coder_level 3] def prior (peer : Bool) :=
  let edit : Proposal := ⟨cap,.command (.edit (some ⟨2,11⟩)) {}⟩
  (seed ++ if peer then [⟨cap,.reopen⟩,edit] else []).foldl advance (start 17)

@[coder_level 0] def snapshot (s : Joint) : List Nat :=
  let goal := match s.localState.goal with
    | none => [0,0,0,0]
    | some g => [g.objective,LifeReplay.status g.status,g.used,g.budget.getD 0]
  goal ++ LifeReplay.bill s

@[coder_level 0] def old : Record := ⟨⟨17,31⟩,9⟩

@[coder_level 0] def record (peer : Bool) (k : Nat) : Record :=
  ⟨⟨if k = 1 then 18 else 17,if k = 2 then 32 else 31⟩,if peer then 10 else 9⟩

@[coder_level 3] def play (peer : Bool) (k : Nat) : LifeReplay.Sample :=
  let s := prior peer
  match enter old (record peer k) false s cap with
  | some (.started,t) => [(.progress,2),(.complete,3)].foldl (LifeReplay.turn cap) {joint := t}
  | _ => {joint := s}

@[coder_level 4] def row (graph peer : Bool) (k : Nat) : List Nat :=
  let disk := record peer k
  let s := prior peer
  let denied := (enter old disk false s cap).isNone
  let t := play peer k
  let n := t.rooms.length
  let explicit := (decide (0 < n)).toNat
  let reminders := n - explicit
  let offers := (SigilGoal.offer true false).length
  let x := sample old disk
  -- Record identity and provider remain constant through the resumed
  -- suffix. No unsolicited post; one billing stamp per local settlement.
  [graph.toNat,k + (if peer then 0 else 3),(decide (x.revision = some false)).toNat,
   (!x.sameId).toNat,(!x.sameCwd).toNat,0,denied.toNat,denied.toNat,0,denied.toNat,1,
   n,explicit,reminders,t.rooms[0]?.getD 0,t.rooms[1]?.getD 0,
   explicit,n,reminders,t.journal,graph.toNat * explicit,1,1,(decide (t.journal = 0)).toNat,n * offers]
   ++ snapshot s ++ snapshot t.joint

end Coder.System.Stale

open Coder.System.Stale in
@[coder_level 4] def Coder.staleGoalSession := [false,true].flatMap fun graph =>
  [true,false].flatMap fun peer => [0,1,2].map (row graph peer)

namespace Coder.System.Stale
open AccountedGoal

@[coder_level 4] theorem witnesses (peer : Bool) :
    let s := prior peer
    let objective := if peer then 2 else 1
    Reachable (system 17) s ∧ snapshot s = [objective,2,27,100,1,1] ∧
    (∃ t, enter old (record peer 0) false s cap = some (.started,t)) ∧
    (play peer 0).rooms = [73,46] ∧ snapshot (play peer 0).joint = [objective,3,81,100,3,6] ∧
    ∀ k, k = 1 ∨ k = 2 → enter old (record peer k) false s cap = none ∧
      (play peer k).joint = s ∧ (play peer k).rooms = [] := by
  intro s objective
  refine ⟨reachable 17 _,?_,⟨advance s (request cap),?_⟩,?_,?_,?_⟩
  · cases peer <;> unfold s objective <;> decide
  · cases peer <;> rfl
  · cases peer <;> rfl
  · cases peer <;> rfl
  · rintro k (rfl | rfl) <;> cases peer <;> exact ⟨rfl,rfl,rfl⟩

end Coder.System.Stale
