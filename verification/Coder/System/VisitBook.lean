import Coder.System.GoalMeter
import Coder.System.Refinement

/-! One submitted run. Charge by ordered logical visits, not by raw launches.
Retain an outstanding obligation on both sides of every trace cut. -/
namespace Coder.System.VisitBook
open Session

@[coder_level 0] def issue : Event → Option Sigil.Visit
  | .send k => some k
  | _ => none

@[coder_level 0] def payment : Event → Option (Sigil.Visit × Receipt)
  | .post k r => some (k,r)
  | _ => none

@[coder_level 1] def due (c : Config) (s : State) := if s.pending then [fresh c s] else []

@[coder_level 2] abbrev Trace (c : Config) := Execution (machine c) (fun e => [e])

@[coder_invariant, coder_level 3] structure Balance (c : Config) (s : State) (es : List Event)
    (t : State) : Prop where
  order : due c s ++ es.filterMap issue = (es.filterMap payment).map Prod.fst ++ due c t
  tickets : t.tickets.used.reverse = s.tickets.used.reverse ++ es.filterMap issue
  bill : t.bill = ((es.filterMap payment).map fun p => p.2.call).foldl Accounting.record s.bill
  units : t.goal.used = s.goal.used + ((es.filterMap payment).map fun p => p.2.amount.getD 0).sum

variable {c : Config} {s t u : State} {e : Event} {es fs : List Event}

@[coder_level 3] theorem one (reach : Reachable (machine c) s) (h : step c s e = some t) :
    Balance c s [e] t := by
  cases e with
  | send id =>
    obtain ⟨rfl,l,ticket,rfl⟩ := sent c h
    obtain ⟨grant,_,_,used⟩ := ticket_spec c s l ticket
    constructor <;> simp [List.filterMap_cons,issue,payment,due,dispatched,used,grant.2.2.1,fresh]
  | post id r =>
    simp [step] at h
    obtain ⟨⟨owed,rfl⟩,rfl⟩ := h
    have active := (balanced c reach).1 owed
    constructor <;> simp [List.filterMap_cons,issue,payment,due,posted,owed,Goal.settle,active]
  | enqueue | cancel =>
    simp [step] at h; subst t; constructor <;> simp [List.filterMap_cons,issue,payment,due,fresh]

@[coder_level 2] theorem Balance.append (a : Balance c s es t) (b : Balance c t fs u) :
    Balance c s (es ++ fs) u := by
  constructor
  · rw [List.filterMap_append,List.filterMap_append,List.map_append,← List.append_assoc,
      a.order,List.append_assoc,b.order,List.append_assoc]
  · rw [b.tickets,a.tickets,List.filterMap_append,List.append_assoc]
  · rw [b.bill,a.bill,List.filterMap_append,List.map_append,List.foldl_append]
  · rw [b.units,a.units,List.filterMap_append,List.map_append,List.sum_append,Nat.add_assoc]

@[coder_level 3] theorem history (reach : Reachable (machine c) s) (run : Trace c s es t) :
    Balance c s es t := by
  induction run with
  | nil => constructor <;> simp
  | @cons a e b xs z h _ ih => exact (one (e := e) reach h).append (ih (.next reach h))

-- No duplicate logical charge, even when two receipts have the same payload.
-- A segment beginning with a pending send may settle that earlier visit.
@[coder_level 3] theorem unique (reach : Reachable (machine c) s) (run : Trace c s es t) :
    ((es.filterMap payment).map Prod.fst ++ due c t).Nodup ∧ Balanced t := by
  have endReach := run.reachable reach
  refine ⟨?_,balanced c endReach⟩
  have b := history reach run
  have nodup : t.tickets.used.reverse.Nodup := by
    rw [List.Nodup,List.pairwise_reverse]
    simpa only [List.Nodup,ne_comm] using ((safe c).reachable endReach).2.1.1
  rw [b.tickets] at nodup
  rw [← b.order]
  apply List.Nodup.sublist _ nodup
  apply List.Sublist.append_right
  cases pending : s.pending with
  | false => simp [due,pending]
  | true =>
    have head := ((safe c).reachable reach).2.2.2.2.2 pending
    have mem := List.mem_of_mem_head? (show fresh c s ∈ s.tickets.used.head? from head)
    simpa [due,pending] using mem

@[coder_level 3] theorem complete (reach : Reachable (machine c) s) (run : Trace c s es t) :
    spent t ≠ none ↔ s.bill.priced = true ∧ ∀ p ∈ es.filterMap payment, p.2.charge ≠ none := by
  simp only [spent,Accounting.publish,(history reach run).bill,ne_eq,ite_eq_right_iff,
    reduceCtorEq,imp_false,Accounting.priced_iff,List.forall_mem_map]
  simp only [Receipt.call,Option.isSome_iff_ne_none,ne_eq]
  exact Classical.not_not

end Coder.System.VisitBook
