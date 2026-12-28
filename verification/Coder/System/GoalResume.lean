import Coder.System.Recovery

/-! A user resumes a saved, settled goal under a fresh run key. One model
change on the same provider, no unrelated charges, successful persistence.
Run-local counters and finalized views are not durable spending authority. -/
namespace Coder.System.GoalResume
open Session

-- The call count in Session is the run-local visit serial. Retain the
-- lifetime count separately and project it back at the disk boundary.
@[coder_level 1] structure Saved where
  state : State
  base : Nat := 0
  models : List Nat := []

@[coder_level 0] def calls (s : Saved) := s.base + s.state.bill.calls

def reset (c : Config) (s : Saved) : State :=
  {s.state with
    goal := {Goal.resume s.state.goal with turn := 0},
    bill := {s.state.bill with calls := 0}, tickets := ⟨c.limit,[]⟩, view := none}

theorem retained (c : Config) (s : Saved) :
    let t := reset c s
    t.goal.objective = s.state.goal.objective ∧ t.goal.budget = s.state.goal.budget ∧
    t.goal.used = s.state.goal.used ∧ t.estimated = s.state.estimated ∧
    spent t = spent s.state ∧ t.bill.extra = s.state.bill.extra ∧
    t.queued = s.state.queued ∧ t.cancelled = s.state.cancelled := by
  simp [reset,Goal.resume,spent]; split <;> simp

theorem valid (c : Config) (s : Saved) (idle : s.state.pending = false)
    (prior : GoalValid c s.state.goal) (tokens : Balanced s.state) :
    (machine c).valid (reset c s) ∧ Balanced (reset c s) := by
  have kept := retained c s
  refine ⟨⟨⟨kept.1.trans prior.1,kept.2.1.trans prior.2.1,?_⟩,?_,?_⟩,?_⟩
  · simp only [reset,Goal.resume]
    split
    · exact prior.2.2
    · rename_i ok
      intro _ n h
      have eq : s.state.goal.budget = some n := h
      simp [eq] at ok ⊢
      omega
  · simp [Sigil.Valid,reset]
  · simp [Joined,reset,idle]
  · refine ⟨by simp [reset,idle],tokens.2.1,?_,tokens.2.2.2⟩
    rw [show (reset c s).goal.used = s.state.goal.used from kept.2.2.1]
    exact tokens.2.2.1

-- Failed admission leaves the saved goal unchanged, not newly active.
def submit (c : Config) (graph : Bool) (s : Saved) (model : Nat) (r : Receipt) : Saved :=
  let t := advance c graph {state := reset c s} r
  if t.offers.isEmpty then s else ⟨t.state,calls s,s.models ++ [model]⟩

theorem denied (c : Config) (graph : Bool) (s : Saved) (model : Nat) (r : Receipt)
    (deny : Spending.policy c.cap (spent s.state) ≠ .allow) : submit c graph s model r = s := by
  have price : Spending.policy c.cap (spent (reset c s)) ≠ .allow := deny
  have graphStop := blocked c (reset c s) (.inr (.inr (.inr (.inr (.inr price)))))
  have nativeStop : nativeTicket c (reset c s) = none := by
    simp [nativeTicket,SigilGoal.allowed,gate,price]
  simp [submit,advance,graphStop,nativeStop]

-- The new call is actually pending. An old response cannot take its
-- place even if the two runs use the same session and visit serial.
@[coder_level 2] theorem stale (c : Config) (s : Saved) (old : Sigil.Visit) (r : Receipt)
    (freshRun : old.run ≠ c.run) (l : Sigil.Ledger)
    (grant : ticket c (reset c s) = some l) :
    let start := reset c s
    let waiting := dispatched start l
    let done := posted c waiting r
    step c start (.send (fresh c start)) = some waiting ∧
    step c waiting (.post old r) = none ∧
    step c waiting (.post (fresh c start) r) = some done ∧
    ∀ id extra, step c done (.post id extra) = none := by
  have hit : step c (dispatched (reset c s) l) (.post (fresh c (reset c s)) r) =
      some (posted c (dispatched (reset c s) l) r) := by simp [step,dispatched,fresh]
  exact ⟨by simp [step,grant],foreign_post c _ _ _ (.inl freshRun),hit,no_duplicate_post c hit⟩

-- A change of model cannot change the retained ledger or the acceptance
-- test. The receipt itself may of course differ with the chosen model.
@[coder_level 1] theorem model_independent (c : Config) (graph : Bool) (s : Saved) (a b : Nat) (r : Receipt) :
    (submit c graph s a r).state = (submit c graph s b r).state := by
  unfold submit; dsimp only; split <;> rfl

@[coder_invariant] def Consistent (c : Config) (s : Saved) : Prop :=
  s.state.pending = false ∧ GoalValid c s.state.goal ∧ Balanced s.state ∧
  s.models.length = calls s

-- First send of a new run has serial 1 even if prior calls exist.
theorem submit_eq (c : Config) (graph : Bool) (s : Saved) (model : Nat) (r : Receipt) :
    submit c graph s model r =
    match ticket c (reset c s) with
    | none => s
    | some l => ⟨posted c (dispatched (reset c s) l) r,calls s,s.models ++ [model]⟩ := by
  have agree : nativeTicket c (reset c s) = ticket c (reset c s) := by
    have zero : (reset c s).bill.calls = 0 := rfl
    simp only [ticket,nativeTicket,zero,↓reduceIte]
    <;> rfl
  simp only [submit,advance,agree,ite_self]
  cases ticket c (reset c s) <;> simp [step,dispatched,fresh]

theorem preserve (c : Config) (graph : Bool) (s : Saved) (model : Nat) (r : Receipt)
    (ok : Consistent c s) :
    let t := submit c graph s model r
    Consistent c t ∧
    (t = s ∨ (Permit c (reset c s) (.send (fresh c (reset c s))) ∧
      t.models = s.models ++ [model] ∧ calls t = calls s + 1 ∧
      t.state.goal.used = s.state.goal.used + r.amount.getD 0 ∧
      s.state.bill.cost + s.state.bill.extra + max (r.charge.getD 0) (r.quote.getD 0) ≤
        t.state.bill.cost + t.state.bill.extra)) := by
  rw [submit_eq]
  cases h : ticket c (reset c s) with
  | none => exact ⟨ok,.inl rfl⟩
  | some l =>
    let a := reset c s
    let b := dispatched a l
    have start := valid c s ok.1 ok.2.1 ok.2.2.1
    have send : (machine c).step a (.send (fresh c a)) b := by simp [machine,step,a,b,h]
    have post : (machine c).step b (.post (fresh c b) r) (posted c b r) := by
      simp [machine,step,b,dispatched]
    obtain ⟨permit,waiting⟩ := (safe c).transition _ _ _ start.1 send
    have done := ((safe c).transition _ _ _ waiting post).2
    have live : b.goal.status = .active := permit.2.2.2.2.1
    have metered : Balanced b := ⟨fun _ => live,start.2.2⟩
    have debit : (posted c b r).goal.used = s.state.goal.used + r.amount.getD 0 := by
      have kept : b.goal.used = s.state.goal.used := (retained c s).2.2.1
      simp [posted,Goal.settle,live,kept]
    refine ⟨⟨rfl,done.1,balanced_post c b r metered rfl,?_⟩,
      .inr ⟨permit,rfl,rfl,debit,protected_floor c b r⟩⟩
    change (s.models ++ [model]).length = calls s + 1
    simp [ok.2.2.2]

@[coder_level 1] structure Restart where
  graph : Bool
  model : Nat
  run : Nat
  cap : Option Nat
  reply : Receipt

@[coder_level 1] def restart (c : Config) (s : Saved) (e : Restart) :=
  submit {c with run := e.run, cap := e.cap} e.graph s e.model e.reply

theorem history (c : Config) (s : Saved) (events : List Restart) (ok : Consistent c s) :
    let t := events.foldl (restart c) s
    Consistent c t ∧ s.models <+: t.models ∧ s.state.goal.used ≤ t.state.goal.used ∧
      s.state.bill.cost + s.state.bill.extra ≤ t.state.bill.cost + t.state.bill.extra := by
  induction events generalizing s with
  | nil => simp [ok]
  | cons e es ih =>
    obtain ⟨next,change⟩ := preserve {c with run := e.run, cap := e.cap} e.graph s e.model e.reply ok
    have step : restart c s e = s ∨ (s.models <+: (restart c s e).models ∧
        s.state.goal.used ≤ (restart c s e).state.goal.used ∧
        s.state.bill.cost + s.state.bill.extra ≤
          (restart c s e).state.bill.cost + (restart c s e).state.bill.extra) := by
      rcases change with same | ⟨_,models,_,used,bound⟩
      · exact .inl same
      · exact .inr ⟨⟨[e.model],models.symm⟩,used ▸ by simp,Nat.le_trans (Nat.le_add_right ..) bound⟩
    rw [List.foldl_cons]
    rcases step with same | ⟨models,used,cost⟩
    · rw [same]; exact ih s ok
    obtain ⟨final,more,units,price⟩ := ih (restart c s e) next
    exact ⟨final,models.trans more,Nat.le_trans used units,Nat.le_trans cost price⟩

-- Supplied provider amounts in cents, with no local price computation.
@[coder_level 0] def billed (u : Goal.Update) (cents : Nat) : Receipt :=
  {measured u with charge := some (cents * 10000000), quote := some (cents * 10000000)}

@[coder_level 2] def paused (graph : Bool) (budget : Nat) : Saved :=
  let c := fixture budget
  let t := advance c graph {state := initial c} (billed .pause 1)
  {state := t.state, models := [0]}

@[coder_level 2] theorem reachable (graph : Bool) (budget : Nat) (pos : 0 < budget) :
    Reachable (machine (fixture budget)) (paused graph budget).state := by
  apply advance_reachable
  exact .start ⟨rfl,by simp [Admissible,fixture,Option.mem_def,pos]⟩

@[coder_level 3] theorem paused_consistent (graph : Bool) (budget : Nat) (pos : 0 < budget) :
    Consistent (fixture budget) (paused graph budget) := by
  have reach := reachable graph budget pos
  refine ⟨?_, ((safe _).reachable reach).1, balanced _ reach, ?_⟩ <;>
    cases graph <;> rfl

@[coder_level 4] def again (graph : Bool) (budget cents : Nat) :=
  submit {fixture budget with run := 43, cap := some (cents * 10000000)} graph
    (paused graph budget) 1 (billed .complete 2)

@[coder_level 4] theorem witnesses :
    (again false 55 2).state.goal.status = .complete ∧
    (again true 54 2).state.goal.status = .budgetLimited ∧
    (again true 55 1).state.goal.status = .paused ∧
    (again true 55 1).models = [0] ∧ (again false 55 2).models = [0,1] := by decide

@[coder_level 4] def row (graph : Bool) (budget cents : Nat) :=
  let s := again graph budget cents
  let status := match s.state.goal.status with
    | .paused => 0 | .complete => 1 | .budgetLimited => 2 | _ => 3
  [graph.toNat,budget,cents,(paused graph budget).state.goal.used,s.state.goal.used,calls s,
    s.state.bill.cost / 10000000,status] ++ s.models

end Coder.System.GoalResume

open Coder.System.GoalResume in
@[coder_level 4] def Coder.goalResumeModel := [false,true].flatMap fun graph =>
  [row graph 55 2,row graph 54 2,row graph 55 1]
