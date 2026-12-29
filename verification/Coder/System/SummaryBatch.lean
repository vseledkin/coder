import Coder.System.SummarySequence

/-! A planned suffix is not evidence of an attempted dispatch. Stop on
preflight refusal or unusable text, but retain the receipt from a failed
part. Even the last successful part may exhaust the goal's budget. -/
namespace Coder.System.SummaryBatch
open SummarySequence SummaryCut MultiWindow
open AccountedGoal (Joint)

@[coder_level 1] def usable : Result → Bool
  | .response _ valid => valid
  | _ => false

@[coder_level 3] def plan (s : Joint) : List (Request × Result) → List Block
  | [] => []
  | (q,a) :: rest =>
    if accepts s q then
      .part q a :: (if usable a then plan (settle s a) rest else [])
    else [.refused q]

variable {s : Joint} {i : Nat} {q : Request} {a : Result}

@[coder_level 3] theorem run (s : Joint) (tasks : List (Request × Result)) : Run s (plan s tasks) := by
  induction tasks generalizing s with
  | nil => trivial
  | cons head rest ih =>
    obtain ⟨q,a⟩ := head
    cases pass : accepts s q with
    | false => simp [plan,pass,Run,Block.allowed]
    | true =>
      rw [plan,ite_eq_left pass]
      refine ⟨pass,?_⟩
      split
      · exact ih _
      · trivial

@[coder_level 3] theorem denied (no : accepts s q = false) (a : Result) (rest : List (Request × Result)) :
    let bs := plan s ((q,a) :: rest)
    bs = [.refused q] ∧ bs.foldl next s = s ∧ bs.flatMap Block.billed = [] := by
  simp [plan,no,next,Block.billed]

@[coder_level 3] theorem failed (pass : accepts s q = true) (bad : usable a = false)
    (rest : List (Request × Result)) :
    let bs := plan s ((q,a) :: rest)
    bs = [.part q a] ∧ bs.foldl next s = settle s a ∧ bs.flatMap Block.billed = (debit a).toList := by
  simp [plan,pass,bad,next,Block.billed]

@[coder_level 3] theorem stop (off : Lifecycle.active s.localState = false)
    (tasks : List (Request × Result)) :
    let bs := plan s tasks
    bs.foldl next s = s ∧ bs.flatMap Block.billed = [] ∧
    (∀ j, admit s j = none) ∧ (∀ q a, ¬ Block.allowed s (.part q a)) := by
  have no : ∀ q, accepts s q = false := by simp [accepts,off]
  cases tasks with
  | nil => exact ⟨rfl,rfl,fun j => (stopped off j).2,by simp [Block.allowed,no]⟩
  | cons head rest =>
    obtain ⟨q,a⟩ := head
    obtain ⟨_,eq,empty⟩ := denied (no q) a rest
    exact ⟨eq,empty,fun j => (stopped off j).2,by simp [Block.allowed,no]⟩

@[coder_level 4] theorem exhausted (pass : accepts s q = true) {g : Goal.State} {limit : Nat}
    (goal : s.localState.goal = some g) (budget : g.budget = some limit)
    (r : Session.Receipt) (full : limit ≤ g.used + r.amount.getD 0)
    (rest : List (Request × Result)) :
    let bs := plan s ((q,.response r true) :: rest)
    let t := bs.foldl next s
    bs.flatMap Block.billed = [r] ∧ t = post s r ∧
    t.localState.goal.map Goal.State.status = some .budgetLimited ∧
    (∀ j, admit t j = none) ∧ (∀ q a, ¬ Block.allowed t (.part q a)) := by
  have live : g.status = .active := by
    have h := (authorized (s := s) (q := q) (a := .response r true) pass).2.1
    simpa [Lifecycle.active,goal] using h
  have status : (post s r).localState.goal.map Goal.State.status = some .budgetLimited := by
    simp [post,Lifecycle.active,goal,live,Goal.settle,budget,full]
  have off : Lifecycle.active (post s r).localState = false := by
    cases h : (post s r).localState.goal <;> simp [h,Lifecycle.active] at status ⊢
    simp [status]
  obtain ⟨eq,empty,main,parts⟩ := stop off rest
  simp only [plan,pass,usable,↓reduceIte,List.foldl_cons,next,List.flatMap_cons,Block.billed]
  change [r] ++ (plan (post s r) rest).flatMap Block.billed = [r] ∧ _
  rw [empty]
  change _ ∧ (plan (post s r) rest).foldl next (post s r) = _ ∧ _
  simp only [settle,debit,eq]
  exact ⟨rfl,trivial,status,main,parts⟩

-- A batch can be inserted between any two scheduled histories, but
-- continuation validity must be re-established on the charged state.
@[coder_level 4] theorem splice (ok : Ready i s) (pre tail : List Block) (prefixRun : Run s pre)
    (tasks : List (Request × Result))
    (suffixRun : Run ((plan (pre.foldl next s) tasks).foldl next (pre.foldl next s)) tail) :
    let bs := pre ++ plan (pre.foldl next s) tasks ++ tail
    Run s bs ∧ Effect i s (bs.foldl next s) (bs.flatMap Block.billed) (bs.flatMap Block.turns)
      (outsideUnits s bs) := by
  intro bs
  have all : Run s bs := by
    rw [SummarySequence.split,SummarySequence.split,List.foldl_append]
    exact ⟨⟨prefixRun,run ..⟩,suffixRun⟩
  exact ⟨all,SummarySequence.history ok all⟩

end Coder.System.SummaryBatch
