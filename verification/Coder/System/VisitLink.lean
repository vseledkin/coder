import Coder.System.VisitBridge
import Coder.System.VisitTrail

/-! The runtime observer is silent about billing and individual outcomes.
Join a checked terminal report to its notification history and to logical
requests without attributing ledger identifiers to opaque Sigil handles. -/
namespace Coder.System.VisitLink
open Session VisitBridge

@[coder_level 0] def owner (c : Config) : VisitTrail.Key := ⟨c.owner,c.run⟩

@[coder_level 0] def row (c : Config) (e : Entry) : VisitTrail.Row :=
  ⟨⟨owner c, if e.frame = 0 then "Coder" else "CompactContext",e.site,e.id,e.frame⟩,e.outcome⟩

@[coder_level 0] theorem ask_ids (c : Config) (xs : List Entry) :
    VisitTrail.select "Coder" "ask" ((xs.map (row c)).map VisitTrail.Row.visit) = asks xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold VisitTrail.select at *
    by_cases frame : e.frame = 0 <;> by_cases site : e.site = "ask" <;>
      simp [row,frame,site,asks] at ih ⊢ <;> exact ih

variable {c : Config} {r : Receipt} {rs : List Turns.Round} {xs : List Entry}
  {events : List VisitTrail.Event} {observed : VisitTrail.State}

@[coder_level 4] theorem measured_calls (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true)
    (path : Path c (first c r) 0 19 rs xs)
    (run : VisitTrail.run (owner c) {} events = some observed)
    (join : VisitTrail.paired observed ((submission ++ xs).map (row c)) = true) :
    let started := events.filterMap VisitTrail.Event.start
    let ids := VisitTrail.select "Coder" "ask" started
    let t := rs.foldl (Turns.next c) (first c r)
    ids = List.range' 13 t.bill.calls 19 ∧ ids.Pairwise (· < ·) ∧
    Balanced t ∧ ticket c t = none ∧ nativeTicket c t = none := by
  obtain ⟨_,starts,_⟩ := VisitTrail.history (VisitTrail.initial _) run
  obtain ⟨order,count,balanced,stop,native,_⟩ := foreground admit grant path
  intro started ids t
  have eq : ids = asks (submission ++ xs) := by
    change VisitTrail.select "Coder" "ask" (events.filterMap VisitTrail.Event.start) = _
    change observed.started = [] ++ events.filterMap VisitTrail.Event.start at starts
    rw [List.nil_append] at starts
    rw [← starts,← (VisitTrail.pair_spec.mp join).2.1,ask_ids]
  rw [eq,order,count,order,List.length_range']
  exact ⟨rfl,List.pairwise_lt_range' 19,balanced,stop,native⟩

@[coder_level 2] theorem observed_return {e : Entry}
    (run : VisitTrail.run (owner c) {} events = some observed)
    (join : VisitTrail.paired observed (xs.map (row c)) = true)
    (hit : e ∈ xs) (ok : e.outcome ≠ "failed") :
    let v := (row c e).visit
    v ∈ events.filterMap VisitTrail.Event.start ∧
    VisitTrail.Close.mk v .returned ∈ events.filterMap VisitTrail.Event.stop ∧
    ∀ d ∈ events.filterMap VisitTrail.Event.stop, d.visit.id = e.id → d = ⟨v,.returned⟩ := by
  intro v
  obtain ⟨valid,starts,ends⟩ := VisitTrail.history (VisitTrail.initial _) run
  obtain ⟨_,_,d,mem,eq,compatible,unique⟩ := VisitTrail.row_match valid join
    (List.mem_map_of_mem (f := row c) hit)
  have returned : d.phase = .returned := by
    cases h : d.phase with
    | returned => rfl
    | failed => exact False.elim (ok ((VisitTrail.compatible_spec.mp compatible).2.1 h))
  have close : d = ⟨v,.returned⟩ := by cases d; simp_all [v]
  have seen := (VisitTrail.completed valid mem).1
  change observed.started = events.filterMap VisitTrail.Event.start at starts
  change observed.finished = events.filterMap VisitTrail.Event.stop at ends
  rw [← starts,← ends,← close]
  rw [eq] at seen
  exact ⟨seen,mem,unique⟩

-- A depth-one call closes only after its measurement. Keep the two report
-- rows in admission order, in contrast to the completion subsequence.
@[coder_level 1] def notifications (c : Config) : List Entry → List VisitTrail.Event
  | [] => []
  | e :: more =>
    let v := (row c e).visit
    let close := VisitTrail.Event.finish ⟨v,.returned⟩
    let tail := notifications c more
    .running v :: if e.site == "auto" then tail else if e.site == "measure" then
      close :: .finish ⟨(row c (root e.frame "auto" "done")).visit,.returned⟩ :: tail
    else close :: tail

@[coder_level 1] theorem admission_order (c : Config) (log : List Entry) :
    (notifications c log).filterMap VisitTrail.Event.start = (log.map (row c)).map VisitTrail.Row.visit := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    rw [notifications]
    by_cases a : e.site == "auto" <;> by_cases m : e.site == "measure" <;>
      simp only [a,m,Bool.false_eq_true,↓reduceIte,List.filterMap_cons,VisitTrail.Event.start,List.map_cons,ih]

@[coder_level 2] def accepts (c : Config) (log : List Entry) (events : List VisitTrail.Event) : Bool :=
  (VisitTrail.run (owner c) {} events).any fun t => VisitTrail.paired t (log.map (row c))

@[coder_level 0] theorem accepts_iff (c : Config) (log : List Entry) (events : List VisitTrail.Event) :
    accepts c log events = true ↔ ∃ t, VisitTrail.run (owner c) {} events = some t ∧
      VisitTrail.paired t (log.map (row c)) = true := by simp [accepts,Option.any_eq_true]

@[coder_level 1] def sample := submission ++ window 19 ++ closeView 38 false
@[coder_level 0] def cfg := {fixture 54 with limit := 3}

@[coder_level 2] theorem witness :
    accepts cfg sample (notifications cfg sample) = true ∧
    accepts cfg sample (notifications {cfg with owner := cfg.owner + 1} sample) = false ∧
    accepts cfg sample (notifications cfg (submission ++ closeView 19 false)) = false := by
  decide

end Coder.System.VisitLink
