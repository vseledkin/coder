import Coder.System.Replay

/-! One reserved batch of decoded calls for a live foreground goal. The host
supplies the Bash grant and one normalized reply, never a charge per tool.
Journal attempts and rejected results are not successful tool effects. -/
namespace Coder.System.GoalBatch

@[coder_level 1] inductive Call where
  | read
  | update (u : Goal.Update)
  | shell (id : Nat)
  | invalid

-- Progress means no accepted stop request yet. Keep the request separate
-- from the status that will be committed (budget limits take precedence).
@[coder_level 1] structure Batch where
  request : Goal.Update := .progress
  launches : List Nat := []
  reads : Nat := 0
  rejected : Nat := 0

@[coder_level 1] def accepts (turn : Nat) : Goal.Update → Bool
  | .progress => false
  | .blocked => 3 ≤ turn
  | .complete | .pause => true

variable (g : Goal.State) (amount : Option Nat) (grant : Bool)

@[coder_level 1] def preview (b : Batch) := Goal.settle g amount b.request

def perform (b : Batch) : Call → Batch
  | .shell id => if SigilGoal.mayRun (preview g amount b) grant then
        {b with launches := id :: b.launches} else b
  | .read => if b.request = .progress then {b with reads := b.reads + 1}
      else {b with rejected := b.rejected + 1}
  | .update u => if b.request = .progress ∧ accepts g.turn u then {b with request := u}
      else {b with rejected := b.rejected + 1}
  | .invalid => b

@[coder_level 2] def run (b : Batch) (calls : List Call) := calls.foldl (perform g amount grant) b

@[coder_level 1] theorem dispatch_iff (b : Batch) (id : Nat) :
    (perform g amount grant b (.shell id)).launches = id :: b.launches ↔
      grant = true ∧ (preview g amount b).status = .active := by
  simp [perform, SigilGoal.mayRun, and_comm]
  split <;> simp_all

-- A stop can be accepted even when the reply exhausts its allowance.
-- In that case the host still commits a limit, not the requested status.
@[coder_invariant] def Closed (b : Batch) : Prop :=
  b.request ≠ .progress ∧ (preview g amount b).status ≠ .active

theorem stop_closes (b : Batch) (u : Goal.Update) (fresh : b.request = .progress)
    (ok : accepts g.turn u = true) : Closed g amount (perform g amount grant b (.update u)) := by
  simp only [Closed,perform,fresh,ok,and_self,↓reduceIte,preview]
  cases u <;> simp [accepts] at ok ⊢ <;> unfold Goal.settle <;> grind

-- Induct over an arbitrary suffix, including further status changes, reads,
-- incomplete calls and independently authorized shell commands.
@[coder_level 2] theorem closed_suffix (calls : List Call) (b : Batch) (stop : Closed g amount b) :
    let last := run g amount grant b calls
    last.request = b.request ∧ last.launches = b.launches ∧ last.reads = b.reads := by
  induction calls generalizing b with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons call rest ih =>
    obtain ⟨pending,halt⟩ := stop
    cases call <;> simp only [run,List.foldl_cons,perform,SigilGoal.mayRun,
      halt,pending,decide_false,Bool.false_and,false_and,↓reduceIte] <;>
      apply ih <;> exact ⟨pending,halt⟩

theorem ordered_cut (before after : List Call) (u : Goal.Update)
    (fresh : (run g amount grant {} before).request = .progress)
    (ok : accepts g.turn u = true) :
    let prior := run g amount grant {} before
    let last := run g amount grant {} (before ++ .update u :: after)
    last.request = u ∧ last.launches = prior.launches ∧ last.reads = prior.reads ∧
      (preview g amount last).status ≠ .active := by
  let prior := run g amount grant {} before
  have stop := stop_closes g amount grant prior u fresh ok
  obtain ⟨req,shell,reads⟩ := closed_suffix g amount grant after _ stop
  have accepted : perform g amount grant prior (.update u) = {prior with request := u} := by
    simp [perform,show prior.request = .progress from fresh,ok]
  rw [accepted] at req shell reads stop
  have join : run g amount grant {} (before ++ .update u :: after) =
      run g amount grant (perform g amount grant prior (.update u)) after := by
    simp [prior,run]
  rw [join,accepted]
  refine ⟨req,shell,reads,?_⟩
  unfold preview
  rw [req]
  exact stop.2

-- Limits can block even the very first Bash call, before any update.
@[coder_level 2] theorem no_launch (calls : List Call) (b : Batch)
    (deny : grant = false ∨ ∀ u, (Goal.settle g amount u).status ≠ .active) :
    (run g amount grant b calls).launches = b.launches := by
  induction calls generalizing b with
  | nil => rfl
  | cons call rest ih =>
    change (run g amount grant (perform g amount grant b call) rest).launches = _
    rw [ih]
    have blocked : SigilGoal.mayRun (preview g amount b) grant = false := by
      rcases deny with h | h
      · simp [SigilGoal.mayRun,h]
      · simp [SigilGoal.mayRun,preview,h]
    cases call <;> simp [perform,blocked] <;> split <;> rfl

theorem limit_cut (calls : List Call) (cap : Nat) (active : g.status = .active)
    (budget : g.budget = some cap) (limit : amount = none ∨ cap ≤ g.used + amount.getD 0) :
    (run g amount grant {} calls).launches = [] := by
  apply no_launch
  right
  intro u
  cases amount with
  | none => exact Goal.missing_stops g cap u active budget
  | some n =>
    simp at limit
    rw [Goal.budget_first g n cap u active budget limit]
    decide

-- Project only the terminal receipt into the logical session. No tool
-- attempt creates another ticket, bill or continuation entitlement.
theorem post_cut (c : Session.Config) (s : Session.State) (r : Session.Receipt)
    (reach : Reachable (Session.machine c) s) (pending : s.pending = true)
    (before after : List Call) (u : Goal.Update)
    (fresh : (run s.goal r.amount grant {} before).request = .progress)
    (ok : accepts s.goal.turn u = true) :
    let b := run s.goal r.amount grant {} (before ++ .update u :: after)
    let receipt := {r with update := b.request}
    let done := Session.posted c s receipt
    b.launches = (run s.goal r.amount grant {} before).launches ∧
      Reachable (Session.machine c) done ∧ done.bill.calls = s.bill.calls + 1 ∧
      done.goal = preview s.goal r.amount b ∧ Session.ticket c done = none ∧
      Session.nativeTicket c done = none := by
  let b := run s.goal r.amount grant {} (before ++ .update u :: after)
  obtain ⟨_,shell,_,stop⟩ := ordered_cut s.goal r.amount grant before after u fresh ok
  let receipt := {r with update := b.request}
  let done := Session.posted c s receipt
  have live : Reachable (Session.machine c) done := by
    refine .next (e := .post (Session.fresh c s) receipt) reach ?_
    change Session.step c s _ = some done
    simp [Session.step,pending,done]
  have denied : Session.ticket c done = none :=
    Session.blocked c done (.inr (.inr (.inr (.inl stop))))
  exact ⟨shell,live,rfl,rfl,denied,(Session.native_agrees c live).symm.trans denied⟩

-- A reachable pending call really can run the first shell but not the
-- second. Removing the grant must drop even the first launch.
open Session in
@[coder_level 4] theorem witnesses :
    let c := fixture 100
    let calls := [Call.shell 0,.update .complete,.shell 1]
    ∃ s, Reachable (machine c) s ∧ s.pending = true ∧
      (run s.goal SigilGoal.sample true {} calls).launches = [0] ∧
      (run s.goal SigilGoal.sample false {} calls).launches = [] := by
  let c := fixture 100
  let id := fresh c (initial c)
  have start : Reachable (machine c) (initial c) :=
    .start ⟨rfl,by simp [Admissible,c,fixture,Option.mem_def]⟩
  let sent := dispatched (initial c) ⟨63,[id]⟩
  have send : (machine c).step (initial c) (.send id) sent := by
    simp [machine,step,id]
    exact ⟨⟨63,[id]⟩,rfl,rfl⟩
  exact ⟨sent,.next start send,rfl,rfl,rfl⟩

-- The prior progress turns and final tool reply share one call ledger.
-- Ignore tool offers in the tool-free projection; use the terminal grant.
open Session in
@[coder_level 4] def row (graph : Bool) (u : Goal.Update) (budget prior : Nat)
    (r : Receipt) : List Nat := Id.run do
  let c := fixture budget
  let t := (List.replicate prior (measured .progress)).foldl (advance c graph) {state := initial c}
  let some l := (if graph then ticket c t.state else nativeTicket c t.state) | return []
  let s := dispatched t.state l
  let chat := SigilTerminalAgent.fresh (if graph then .graph else .native) c.owner (fun _ => none)
  let other := if u = .complete then Goal.Update.pause else .complete
  let calls := [Call.shell 0,.update u,.shell 1,.read,.update other,.shell 2]
  let b := run s.goal r.amount chat.active {} calls
  let some done := step c s (.post (fresh c s) {r with update := b.request}) | return []
  let status := match done.goal.status with
    | .complete => 0 | .paused => 1 | .blocked => 2
    | .budgetLimited => 3 | .usageLimited => 4 | .active => 5
  return [graph.toNat,status,done.bill.calls,done.goal.used,calls.length,b.launches.length,b.rejected] ++
    [0,1,2].map fun id => (b.launches.contains id).toNat

end Coder.System.GoalBatch

open Coder.System in
@[coder_level 4] def Coder.goalBatch := [false,true].flatMap fun graph =>
  let r := Session.measured .progress
  [GoalBatch.row graph .complete 100 0 r, GoalBatch.row graph .pause 100 0 r,
   GoalBatch.row graph .blocked 100 2 r, GoalBatch.row graph .complete 27 0 r,
   GoalBatch.row graph .complete 100 0 {r with counts := none, output := none}]
