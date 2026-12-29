import Coder.System.AccountedGoal
import Coder.System.GoalBatch

/-! Several provider exchanges can belong to a single goal turn. Each
exchange has a distinct debit. An intermediate nonterminal tool response
is not a completed turn. We project only the goal into Lifecycle, never
replace several ledger calls by one synthetic price. -/
namespace Coder.System.Exchanges
open Lifecycle

@[coder_level 1] structure Packet where
  receipt : Session.Receipt
  tools : List GoalBatch.Call := []

@[coder_level 2] def batch (g : Goal.State) (p : Packet) :=
  GoalBatch.run g p.receipt.amount false {} p.tools

@[coder_level 2] def update (g : Goal.State) (p : Packet) := (batch g p).request
@[coder_level 2] def finish (g : Goal.State) (p : Packet) := Goal.settle g p.receipt.amount (update g p)

@[coder_level 1] structure Window where
  goal : Goal.State
  meter : Lifetime.Meter

@[coder_level 3] def pay (s : Window) (p : Packet) : Window :=
  ⟨finish s.goal p,Lifetime.step s.meter s.goal.used (.goal p.receipt)⟩

-- Every physical dispatch requires a positive cost decision, even if
-- it follows a rejected tool call in the same logical turn.
@[coder_level 3] def Open (cap : Option Nat) (s : Window) :=
  s.goal.status = .active ∧ AccountedGoal.allowed s.meter cap = true

@[coder_level 3] def Legal (cap : Option Nat) (s : Window) : List Packet → Prop
  | [] => True
  | p :: ps => Open cap s ∧ (ps ≠ [] → p.tools ≠ []) ∧ Legal cap (pay s p) ps

@[coder_level 2] def charge (p : Packet) := p.receipt.call
@[coder_level 1] def units (p : Packet) := p.receipt.amount.getD 0

@[coder_level 2] theorem static_fields (g : Goal.State) (p : Packet) :
    (finish g p).turn = g.turn ∧ (finish g p).objective = g.objective ∧
    (finish g p).budget = g.budget := by
  simp only [finish,Goal.settle]; split <;> exact ⟨rfl,rfl,rfl⟩

@[coder_level 2] theorem same_update (g : Goal.State) (p : Packet) (n : Nat) :
    update {g with used := n} p = update g p := by
  suffices h : ∀ xs b, (GoalBatch.run {g with used := n} p.receipt.amount false b xs).request =
      (GoalBatch.run g p.receipt.amount false b xs).request from h _ _
  intro xs
  induction xs with
  | nil => intro b; rfl
  | cons a xs ih =>
    intro b
    have same : GoalBatch.perform {g with used := n} p.receipt.amount false b a =
        GoalBatch.perform g p.receipt.amount false b a := by
      cases a <;> simp [GoalBatch.perform,SigilGoal.mayRun]
    simp only [GoalBatch.run,List.foldl_cons,same]; exact ih _

@[coder_level 3] theorem history (cap : Option Nat) (s : Window) (xs : List Packet)
    (ok : Lifetime.Balanced s.meter s.goal.used) (legal : Legal cap s xs) :
    let t := xs.foldl pay s
    Lifetime.Balanced t.meter t.goal.used ∧ t.goal.turn = s.goal.turn ∧
    t.goal.objective = s.goal.objective ∧ t.goal.budget = s.goal.budget ∧
    t.goal.used = s.goal.used + (xs.map units).sum ∧
    t.meter.bill = (xs.map charge).foldl Accounting.record s.meter.bill ∧
    t.meter.bill.calls = s.meter.bill.calls + xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨ok,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons p xs ih =>
    obtain ⟨⟨live,_⟩,_,tail⟩ := legal
    have used : (pay s p).goal.used = s.goal.used + units p := by
      simp [pay,finish,Goal.settle,live,units]
    have bal : Lifetime.Balanced (pay s p).meter (pay s p).goal.used := by
      rw [used]; exact Lifetime.preserve _ _ (.goal p.receipt) ok
    obtain ⟨valid,turn,obj,budget,num,ledger,calls⟩ := ih (pay s p) bal tail
    obtain ⟨turn',obj',budget'⟩ := static_fields s.goal p
    refine ⟨valid,turn.trans turn',obj.trans obj',budget.trans budget',num.trans ?_,ledger,calls.trans ?_⟩
    · simp [used,Nat.add_assoc]
    · simp only [List.length_cons,pay,Lifetime.step,Accounting.record]; omega

@[coder_level 2] theorem change_base (g : Goal.State) (p : Packet)
    (live : g.status = .active) (again : (finish g p).status = .active) :
    finish g p = {g with used := g.used + units p} := by
  obtain ⟨turn,obj,budget⟩ := static_fields g p
  have amount : (finish g p).used = g.used + units p := by simp [finish,Goal.settle,live,units]
  have eq : ∀ a b : Goal.State, a.objective = b.objective → a.status = b.status →
      a.budget = b.budget → a.used = b.used → a.turn = b.turn → a = b := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩; simp; grind
  exact eq _ _ obj (again.trans live.symm) budget amount turn

@[coder_level 2] def complete (xs : List Packet) := ∀ p ∈ xs, p.receipt.amount.isSome = true

-- Only aggregate measured units, with a terminal decision from the actual
-- last batch. Unknown amounts are not converted into measured zeroes.
@[coder_level 3] theorem collapse (cap : Option Nat) (s : Window) (xs : List Packet) (last : Packet)
    (known : complete (xs ++ [last])) (legal : Legal cap s (xs ++ [last])) :
    ((xs ++ [last]).foldl pay s).goal =
      Goal.settle s.goal (some ((xs ++ [last]).map units).sum) (update s.goal last) := by
  induction xs generalizing s with
  | nil =>
    have h := known last (by simp)
    cases k : last.receipt.amount <;> simp [k] at h
    simp [pay,finish,units,k]
  | cons p xs ih =>
    obtain ⟨⟨live,_⟩,_,more⟩ := legal
    have again : (pay s p).goal.status = .active := by
      cases xs <;> exact more.1.1
    have eq : (pay s p).goal = {s.goal with used := s.goal.used + units p} :=
      change_base s.goal p live again
    simp only [List.cons_append,List.foldl_cons]
    rw [ih _ (fun q h => known q (List.mem_cons_of_mem _ h)) more,eq,same_update]
    simp [Goal.settle,live,Nat.add_assoc]

-- This projection deliberately does not carry a price. The physical
-- ledger below uses every call, including rejected tool attempts.
@[coder_level 1] def decode : Decode (Nat × Goal.Update) := ⟨fun x => some x.1,Prod.snd⟩

@[coder_level 2] def logical (s : State) (g : Goal.State) (xs : List Packet) (last : Packet) :
    Reply (Nat × Goal.Update) :=
  ⟨key s,((xs ++ [last]).map units).sum,update g last⟩

@[coder_level 3] theorem refine_turn (cap : Option Nat) (s : AccountedGoal.Joint) (i : Nat)
    (ok : AccountedGoal.Valid i s) (pending : s.localState.pending = true)
    (g : Goal.State) (goal : s.localState.goal = some g) (xs : List Packet) (last : Packet)
    (known : complete (xs ++ [last])) (legal : Legal cap ⟨g,s.meter⟩ (xs ++ [last])) :
    let r := logical s.localState g xs last
    let t := receive decode s.localState r
    let w := (xs ++ [last]).foldl pay ⟨g,s.meter⟩
    t.1 = .settled ∧ Retired t.2 r.key ∧ t.2.goal = some w.goal ∧
    AccountedGoal.Valid i ⟨t.2,w.meter⟩ ∧
    w.meter.bill = ((xs ++ [last]).map charge).foldl Accounting.record s.meter.bill ∧
    w.meter.bill.calls = s.meter.bill.calls + (xs.length + 1) := by
  intro r t w
  have hit : t.1 = .settled := (decision decode _ r).1.mpr ⟨pending,rfl⟩
  obtain ⟨_,_,_,_,_,_,gone⟩ := match_key decode ok.1 r hit
  have eq : t.2.goal = some w.goal := by
    simp only [t,receive,pending,r,logical,decode,and_self,↓reduceIte,goal,Option.map_some]
    rw [show w.goal = _ from collapse cap ⟨g,s.meter⟩ xs last known legal]
  have initial : Lifetime.Balanced s.meter g.used := by simpa [used,goal] using ok.2
  obtain ⟨bal,_,_,_,_,book,num⟩ := history cap ⟨g,s.meter⟩ _ initial legal
  refine ⟨hit,gone,eq,⟨(receive_safe decode ok.1 r).1,?_⟩,book,?_⟩
  · simp only [used,eq,Option.map_some,Option.getD_some]; exact bal
  · simpa only [List.length_append,List.length_singleton] using num

end Coder.System.Exchanges
