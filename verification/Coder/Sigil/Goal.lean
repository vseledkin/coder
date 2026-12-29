import Coder.System.Levels
import Coder.Goal
import Coder.Sigil.Activation
import Coder.Sigil.Queue
import Coder.Sigil.Session
import Coder.Sigil.TerminalAgent
import Coder.Sigil.ToolCut

/-! Host-driven goals in the reviewed Coder graph. The objective and tool
arguments remain opaque to Sigil. DeliverNext consumes the finalized view;
its signal is not an unrestricted jump to the provider or a shell grant. -/
namespace Coder.SigilGoal
open Goal Sigil

@[coder_level 0] inductive Target | turn | done deriving DecidableEq

@[coder_level 1] def edges : Edges Bool Target :=
  ⟨[fun delivered => if delivered then some .turn else none], some .done⟩

@[coder_level 0] def source : String :=
  "    finish.final      -> final\n    final.ready       -> queue\n" ++
  "    queue.delivered   -> turn\n    queue.done        -> success(answer = finish.answer)\n"

@[coder_level 1] structure Gate where
  owner : Nat
  finalized : Option Nat
  calls : Nat
  limit : Nat
  queued : Bool := false
  cancelled : Bool := false
  cap : Option Nat := none
  spent : Option Nat := none

def allowed (g : State) (k : Gate) : Bool :=
  g.status == .active && k.calls < k.limit && !k.queued && !k.cancelled &&
    decide (Spending.policy k.cap k.spent = .allow)

def signal (g : State) (k : Gate) : Bool :=
  let delivery := SigilQueue.delivery (k.finalized, 0) (.deliver k.owner)
  delivery.2 == 1 && allowed g k

theorem routes (g : State) (k : Gate) :
    route edges (signal g k) = some .turn ↔
    k.finalized = some k.owner ∧ g.status = .active ∧ k.calls < k.limit ∧
    k.queued = false ∧ k.cancelled = false ∧ Spending.policy k.cap k.spent = .allow := by
  have r (b : Bool) : route edges b = some .turn ↔ b = true := by cases b <;> decide
  rw [r]; simp [signal, SigilQueue.delivery, allowed, Bool.toNat, and_assoc]

theorem no_budget_reset (g : State) (k : Gate) (cap : Nat) (limit : k.cap = some cap)
    (go : route edges (signal g k) = some .turn) : ∃ n ∈ k.spent, n < cap := by
  have h := ((routes g k).mp go).2.2.2.2.2
  rw [limit] at h
  exact (Spending.allowed_iff ..).mp h cap rfl

-- A goal request consumes a fresh activation just like the empty-reply retry.
def ask (g : State) (k : Gate) (l : Ledger) (data : Store) (a : Activation) :=
  claim l ⟨if signal g k then [a.visit] else [], data⟩ a

theorem fresh_visit (g : State) (k : Gate) (l next : Ledger) (data : Store) (a : Activation)
    (sent : ask g k l data a = some next) :
    route edges (signal g k) = some .turn ∧ a.visit ∉ l.used ∧ next.left + 1 = l.left ∧
    ∀ b ∈ a.inputs, data b.port = some b.schema := by
  obtain ⟨⟨hit, matched⟩, new, used, _⟩ := (claim_iff ..).mp sent
  cases h : signal g k with
  | false => simp [h] at hit
  | true => exact ⟨rfl,new,used,matched⟩

theorem native_agreement (g : State) (k : Gate) (owner : k.finalized = some k.owner) :
    route edges (signal g k) = some .turn ↔ allowed g k = true := by
  rw [routes]; simp [allowed, owner, and_assoc]

@[coder_level 0] inductive Tool | read | update | shell deriving DecidableEq

@[coder_level 1] def offer (active shell : Bool) : List Tool :=
  (if shell then [.shell] else []) ++ (if active then [.read,.update] else [])

@[coder_level 1] def accepts (tools batch : List Tool) := batch.all (tools.contains ·)

@[coder_level 1] theorem no_shell_escalation (active shell : Bool) :
    Tool.shell ∈ offer active shell ↔ shell = true := by
  cases active <;> cases shell <;> decide

theorem denied_batch (grants : BashGrants.Grants) (key id : Nat) (active : Bool)
    (batch : List Tool) (mixed : Tool.shell ∈ batch) :
    accepts (offer active (BashGrants.enabled grants (SigilSession.graphSelection key id false))) batch = false := by
  rw [(SigilSession.grant_isolation grants key id false).1]
  apply Bool.eq_false_iff.mpr
  intro ok
  have offered := (List.all_eq_true.mp ok) Tool.shell mixed
  simp [no_shell_escalation] at offered

@[coder_level 0] def sample := units ⟨100,80,5,0⟩ 7

@[coder_level 1] def deniedRow : List Nat :=
  let tools := offer true false
  let batch := [Tool.update, .shell]
  let permitted := accepts tools batch
  [tools.length, (tools.contains .shell).toNat, if permitted then batch.length else 0,
    permitted.toNat, sample.getD 0, (!permitted).toNat]

-- Same ordered schedule for native and reviewed Full: one progress reply,
-- followed by a completion call only if all continuation gates allow it.
@[coder_level 4] def row (graph : Bool) (i cap limit : Nat) (amount : Option Nat) : List Nat :=
  let first := settle {objective := 1, budget := some cap} amount .progress
  let gate : Gate := ⟨1,some 1,1,limit,false,false,none,none⟩
  let next := if graph then decide (route edges (signal first gate) = some .turn) else allowed first gate
  let g := if next then settle {first with turn := 2} sample .complete else reopen first
  [graph.toNat,i,1 + next.toNat,g.used,(g.status == .complete).toNat,
   (g.status == .budgetLimited).toNat,(g.status == .usageLimited).toNat,
   (g.status == .paused).toNat,1,((offer true false).contains .shell).toNat]

-- Shell effects are gated at each ordered call, not just at advertisement.
@[coder_level 1] def mayRun (g : State) (shell : Bool) := decide (g.status = .active) && shell

@[coder_level 1] theorem terminal_batch_cut (g : State) (n : Option Nat) (shell : Bool) :
    mayRun (settle g n .complete) shell = false := by
  unfold mayRun settle
  split <;> grind

-- Reopening a reservation can settle a pending charge, never a second charge
-- or an execution. The recovered objective is parked before the next input.
theorem recovery (snapshot : SigilToolCut.Snapshot) (valid : snapshot.merged → snapshot.posted)
    (g : State) (n : Nat) (shell : Bool) :
    let posted := snapshot.posted.toNat * n
    let owed := SigilToolCut.recoveredCharge snapshot * n
    posted + owed = n ∧ mayRun (reopen g) shell = false ∧
    (SigilToolCut.reopen snapshot shell).tool.executions = snapshot.tool.executions := by
  refine ⟨?_, by simp [mayRun, no_unattended_restart], SigilToolCut.never_relaunch ..⟩
  rw [← Nat.add_mul, (SigilToolCut.exactly_once snapshot valid shell).1, Nat.one_mul]

def workspace (graph : Bool) : List Nat :=
  let grant := SigilTerminalAgent.fresh (if graph then .graph else .native) 1 (fun _ => none)
  let start : State := {objective := 1, budget := some 100}
  let first := settle start sample .progress
  let done := settle first sample .complete
  let written := mayRun first grant.active
  let late := mayRun done grant.active
  [graph.toNat,(offer true grant.active).length,100 - first.used,done.used,
    written.toNat + late.toNat, late.toNat, (grant.grants 1).isSome.toNat]

-- Cents here are already settled provider quotes, not estimated prices.
def spending (graph : Bool) : List Nat :=
  let g := settle {objective := 1} sample .progress
  let ledger := Spending.submit (some 2) ⟨some 0, []⟩ ⟨1, some 2⟩
  let gate : Gate := {owner := 1, finalized := some 1, calls := 1, limit := 65536, cap := some 2, spent := ledger.spent}
  let allowedNow := if graph then signal g gate else allowed g gate
  let restart := Spending.submit (some 2) ledger ⟨2, some 1⟩
  [graph.toNat, restart.prompts.length + allowedNow.toNat, g.used, (!allowedNow).toNat]

end Coder.SigilGoal

open Coder.SigilGoal in
@[coder_level 4] def Coder.goalRuns := [false,true].flatMap fun graph =>
  [row graph 0 100 65536 sample, row graph 1 27 65536 sample, row graph 2 100 65536 none,
   row graph 3 54 65536 sample, row graph 4 100 1 sample]

@[coder_level 1] def Coder.sigilGoalDenied := [SigilGoal.deniedRow]


def Coder.goalWorkspace := [false,true].map SigilGoal.workspace
def Coder.goalSpending := [false,true].map SigilGoal.spending
