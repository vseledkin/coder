import Coder.System.Admission
import Coder.System.Sample

/-! One Checked boundary with a live pursuit on a Full route. A final
text reply or a batch ending the goal, no transport or persistence fault.
An active non-final tool batch takes a different path, not modeled here.
The decision observes queue and cancellation once; dispatch still requires
an actual host execution. The spending sample is the post-reply total. -/
namespace Coder.System.Decision
open Session Sample

@[coder_level 0] inductive Outcome where
  | bypass | queued | inactive | cancelled | denied (why : Spending.Decision) | saved
  deriving DecidableEq

@[coder_level 2] def choose (c : Config) (graph : Bool) (s : State) (q : Inbox) : Outcome :=
  if c.limit ≤ s.bill.calls ∨ (graph = false ∧ s.goal.status ≠ .active) then .bypass
  else if (check q).1 then .queued
  else if s.goal.status ≠ .active then .inactive
  else if s.cancelled then .cancelled
  else let d := Spending.policy c.cap (spent s)
       if d = .allow then .saved else .denied d

@[coder_level 1] def checked : Outcome → Bool
  | .saved | .denied _ => true
  | _ => false

@[coder_level 1] def remaining (q : Inbox) (r : Outcome) :=
  if r = .bypass then q else (check q).2

@[coder_level 2] theorem intact (q : Inbox) (r : Outcome) :
    contents (remaining q r) = contents q := by
  unfold remaining; split; rfl;exact (stable q).1

@[coder_level 2] theorem sampled_cost (c : Config) (graph : Bool) (s : State) (q : Inbox) :
    let r := choose c graph s q
    (checked r = true ↔ s.bill.calls < c.limit ∧ contents q = [] ∧
      s.goal.status = .active ∧ s.cancelled = false) ∧
    (∀ d, r = .denied d → d = Spending.policy c.cap (spent s) ∧ d ≠ .allow) := by
  simp only [choose,(stable q).2.1,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  grind [checked]

@[coder_level 3] theorem grants (c : Config) (graph : Bool) {s : State} {v : Nat}
    (h : Delivery.Settled c ⟨s,v⟩) (q : Inbox) (coherent : contents q = [] → s.queued = false) :
    choose c graph s q = .saved ↔ (Admission.grant c graph (sampled q s)).isSome = true := by
  rw [Admission.common_grant _ (settled c h q).1.1,(decision c h q).2]
  have fuel := (VisitFuel.conserved h).1
  simp only [choose,(stable q).2.1,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  grind

@[coder_level 3] theorem exact_callback (c : Config) (graph : Bool) {s : State} {v : Nat}
    (h : Delivery.Settled c ⟨s,v⟩) (q : Inbox) (coherent : contents q = [] → s.queued = false) :
    let t := sampled q s
    choose c graph s q = .saved ↔
      ∃ xs p, Execution (Delivery.host c ⟨t,v⟩) Delivery.records .pending xs p ∧ (.ask,.sent) ∈ xs := by
  intro t
  rw [grants c graph h q coherent,Admission.common_grant _ (settled c h q).1.1,(callback c h q).1]

-- Fixed empty plain channel at every sample, successful reminder persistence.
@[coder_level 0] def status : Goal.Status → Nat
  | .active => 1 | .budgetLimited => 2 | .complete => 3 | .paused => 4
  | .usageLimited => 5 | .blocked => 6

@[coder_level 1] def edge (graph : Bool) : Outcome → Nat
  | .saved => 1 | .denied _ => 5 | .bypass => if graph then 4 else 2
  | _ => if graph then 3 else 2

@[coder_level 1] def codes (c : Config) (s : State) (r : Outcome) :=
  let enter := r != .bypass
  let cost := checked r
  let cap := if cost then c.cap else none
  let total := if cost then spent s else none
  [enter.toNat,if enter then 2 else 0,0,0,0,enter.toNat,
   if enter then 1 + (s.goal.status == .active).toNat else 0,cost.toNat,
   if cost then Admission.decision (Spending.policy cap total) else 0,
   cap.isSome.toNat,cap.getD 0 / 10000000,total.isSome.toNat,total.getD 0 / 10000000]

@[coder_level 3] def boundary (c : Config) (graph : Bool) (i : Nat) (s : VisitReplay.Sample) :=
  let r := choose c graph s.state (.plain [] [])
  let bump := (r == .saved).toNat
  [graph.toNat,i,s.state.bill.calls,s.attempts,status s.state.goal.status,s.state.goal.used] ++
    codes c s.state r ++ [bump,s.reminders,s.reminders + bump,bump,edge graph r]

@[coder_level 4] def run (c : Config) (graph : Bool) (i : Nat) (plan : VisitReplay.Schedule)
    (s : VisitReplay.Sample) : Nat → List (List Nat) × List Nat
  | 0 => ([],[status (Goal.reopen s.state.goal).status,1])
  | fuel+1 =>
    match Admission.grant c graph s.state with
    | none => ([],[status (Goal.reopen s.state.goal).status,1])
    | some _ =>
      let tool := plan.completeAt == some (s.starts + 1)
      let retry := plan.retry && s.starts == 0
      let charge := if c.cap.isSome then some (if s.starts == 0 then 30000000 else 10000000) else none
      let reply := {measured (if tool then .complete else .progress) with charge}
      let t := Admission.settle c graph s retry.toNat tool reply
      let rest := match choose c graph t.state (.plain [] []) with
        | .saved => run c graph i plan (Admission.reminder t) fuel
        | .denied _ => ([],[status .usageLimited,2])
        | _ => ([],[status (Goal.reopen t.state.goal).status,1])
      (boundary c graph i t :: rest.1,rest.2)

@[coder_level 4] def histories (g : Bool) :=
  let plans := VisitReplay.schedules ++ [{budget:=100,completeAt:=some 2},{budget:=100}]
  plans.zipIdx.flatMap fun (plan,i) =>
    let cap := if i = 6 then some 40000000 else if i = 7 then some 30000000 else none
    let c := {fixture plan.budget with limit := plan.limit,cap}
    let (rows,ending) := run c g i plan {state := initial c} 2
    rows.map (· ++ ending)

@[coder_level 3] theorem controls (g : Bool) :
    let c := {fixture 100 with cap := some 30000000}
    let s := (advance c g {state := initial c} {measured .progress with charge := some 30000000}).state
    Reachable (machine c) s ∧ s.goal.used = 27 ∧
    choose c g s (.plain [] []) = .denied .reached ∧
    choose c g s (.plain [] [1]) = .queued ∧
    choose {c with cap := some 40000000} g s (.plain [] []) = .saved := by
  intro c s
  refine ⟨advance_reachable c g _ _ (.start ⟨rfl,by simp [Admissible,c,fixture,Option.mem_def]⟩),?_⟩
  cases g <;> decide +kernel

end Coder.System.Decision

@[coder_level 4] def Coder.foregroundDecision := [false,true].flatMap System.Decision.histories
