import Coder.System.SummaryBatch

/-! Full goal continuation after automatic compaction. The borrowed Sigil
host checks the original offer against current permissions after logging
preparation. Native checks goal activity before preparing. Assume all
other grant bits stable and the non-goal checks successful. -/
namespace Coder.System.SummaryGuard
open AccountedGoal (Joint)
open MultiWindow

@[coder_level 1] structure Decision where
  prepared : Bool
  changed : Bool
  dispatched : Bool
  deriving DecidableEq

@[coder_level 3] def check (graph : Bool) (before after : Joint) (j : Job) : Decision :=
  let saved := Lifecycle.active before.localState
  let live := Lifecycle.active after.localState
  let prepared := graph || live
  let changed := graph && saved != live
  ⟨prepared,changed,prepared && !changed && (admit after j).isSome⟩

@[coder_level 3] theorem transport {s : Joint} (held : Lifecycle.active s.localState)
    (t : Joint) (j : Job) (graph : Bool) :
    (check graph s t j).dispatched = (admit t j).isSome := by
  cases live : Lifecycle.active t.localState with
  | false => simp [check,(stopped live j).2]
  | true => simp [check,held,live]

@[coder_level 3] theorem revoked {s t : Joint} (held : Lifecycle.active s.localState)
    (off : Lifecycle.active t.localState = false) (j : Job) :
    check false s t j = ⟨false,false,false⟩ ∧ check true s t j = ⟨true,true,false⟩ ∧
    step t (.turn j) = t ∧ receipts t (.turn j) = [] ∧ keys t (.turn j) = [] := by
  refine ⟨?_,?_,ignored (stopped off j).2⟩ <;> simp [check,held,off]

@[coder_level 4] theorem after_budget {s : Joint} {q : SummarySequence.Request}
    (pass : SummarySequence.accepts s q = true) {g : Goal.State} {limit : Nat}
    (goal : s.localState.goal = some g) (budget : g.budget = some limit)
    (r : Session.Receipt) (full : limit ≤ g.used + r.amount.getD 0)
    (rest : List (SummarySequence.Request × SummaryCut.Result)) (j : Job) :
    let bs := SummaryBatch.plan s ((q,.response r true) :: rest)
    let t := bs.foldl SummarySequence.next s
    bs.flatMap SummarySequence.Block.billed = [r] ∧
    check false s t j = ⟨false,false,false⟩ ∧ check true s t j = ⟨true,true,false⟩ ∧
    step t (.turn j) = t ∧ receipts t (.turn j) = [] ∧ keys t (.turn j) = [] := by
  intro bs t
  obtain ⟨one,_,status,_⟩ := SummaryBatch.exhausted pass goal budget r full rest
  have held := (SummarySequence.authorized (s := s) (q := q) (a := .response r true) pass).2.1
  have off : Lifecycle.active t.localState = false := by
    change t.localState.goal.map Goal.State.status = some .budgetLimited at status
    cases h : t.localState.goal <;> simp [h,Lifecycle.active] at status ⊢
    simp [status]
  exact ⟨one,revoked held off j⟩

end Coder.System.SummaryGuard
