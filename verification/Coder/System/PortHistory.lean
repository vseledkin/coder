import Coder.System.Port

/-! Conservation for a single Port. Keep every event in the execution;
the normal form is a projection, not a replacement execution. A key (and even
an entire envelope) can recur. The identity here is an occurrence. -/
namespace Coder.System.PortHistory
open Port
variable {K R : Type} {s t u : State K R} {e : Event K R}
  {xs ys zs : List (Event K R)} {k : K} {r : R}

@[coder_level 2] abbrev Trace (s : State K R) (xs : List (Event K R)) (t : State K R) :=
  Execution (system K R) (fun e => [e]) s xs t

@[coder_level 0] def effect : Event K R → Bool
  | .reject .. => false
  | _ => true

@[coder_level 0] def cycle (p : K × R) : List (Event K R) :=
  [.issue p.1, .launch p.1, .produce p.1 p.2, .enqueue p.1 p.2, .consume p.1 p.2]

@[coder_level 1] def pending (s : State K R) : List (Event K R) :=
  match s.slot with
  | none => []
  | some (k,.issued) => [.issue k]
  | some (k,.working) => [.issue k,.launch k]
  | some (k,.answered r) => [.issue k,.launch k,.produce k r] ++
      if s.queue.isSome then [.enqueue k r] else []

@[coder_level 0] def issue : Event K R → Option K
  | .issue k => some k
  | _ => none

@[coder_level 0] def receipt : Event K R → Option (K × R)
  | .consume k r => some (k,r)
  | _ => none

@[coder_level 0] def output : Event K R → Option (K × R)
  | .produce k r => some (k,r)
  | _ => none

@[coder_level 0] def mail : Event K R → Option (K × R)
  | .enqueue k r => some (k,r)
  | _ => none

@[coder_level 0] def active (s : State K R) := s.slot.toList.map Prod.fst

@[coder_level 0] def answered (s : State K R) : List (K × R) :=
  match s.slot with
  | some (k,.answered r) => [(k,r)]
  | _ => []

-- A segment can start in the middle of an operation. The two residuals
-- permit adjacent segments to be joined without any fresh-start premise.
@[coder_invariant, coder_level 2] structure Balance (s : State K R) (xs : List (Event K R)) (t : State K R) : Prop where
  valid : Valid t
  issued : t.issued = s.issued + (xs.filterMap issue).length
  retired : t.retired = s.retired + (xs.filterMap receipt).length
  keys : active s ++ xs.filterMap issue = (xs.filterMap receipt).map Prod.fst ++ active t
  results : answered s ++ xs.filterMap output = xs.filterMap receipt ++ answered t
  channel : s.queue.toList ++ xs.filterMap mail = xs.filterMap receipt ++ t.queue.toList
  form : pending s ++ xs.filter effect = (xs.filterMap receipt).flatMap cycle ++ pending t

@[coder_level 1] theorem local_step (v : Valid s) (hit : Step s e t) : Balance s [e] t := by
  obtain ⟨ok,next⟩ := (safe (K := K) (R := R)).transition s e t v hit
  change Allowed s e at ok
  refine ⟨next,?_,?_,?_,?_,?_,?_⟩ <;> cases hit <;>
    simp only [Allowed] at ok <;>
    (try rcases ok with ⟨a,b⟩) <;>
    simp_all [List.filterMap_cons,pending,active,answered,cycle,effect,issue,output,mail,receipt]

@[coder_level 2] theorem Balance.append (l : Balance s xs u) (h : Balance u ys t) :
    Balance s (xs ++ ys) t := by
  refine ⟨h.valid,?_,?_,?_,?_,?_,?_⟩
  · rw [h.issued,l.issued,List.filterMap_append,List.length_append,Nat.add_assoc]
  · rw [h.retired,l.retired,List.filterMap_append,List.length_append,Nat.add_assoc]
  · rw [List.filterMap_append,List.filterMap_append,List.map_append,← List.append_assoc,
      l.keys,List.append_assoc,h.keys,List.append_assoc]
  · rw [List.filterMap_append,List.filterMap_append,← List.append_assoc,
      l.results,List.append_assoc,h.results,List.append_assoc]
  · rw [List.filterMap_append,List.filterMap_append,← List.append_assoc,
      l.channel,List.append_assoc,h.channel,List.append_assoc]
  · rw [List.filter_append,List.filterMap_append,List.flatMap_append,← List.append_assoc,
      l.form,List.append_assoc,h.form,List.append_assoc]

@[coder_level 2] theorem balance (v : Valid s) (run : Trace s xs t) : Balance s xs t := by
  induction run with
  | nil => exact ⟨v,by simp,by simp,by simp,by simp,by simp,by simp⟩
  | @cons a e b es c hit _ ih =>
    have l := local_step (s := a) (e := e) (t := b) v hit
    have h := ih l.valid
    exact l.append h

-- The retirement index disambiguates repetitions even when both key
-- and payload recur. A segment may inherit a pending issue/result/mail.
@[coder_level 2] theorem Balance.lookup (h : Balance s xs t) {n : Nat}
    (got : (xs.filterMap receipt)[n]? = some (k,r)) :
    (active s ++ xs.filterMap issue)[n]? = some k ∧
    (answered s ++ xs.filterMap output)[n]? = some (k,r) ∧
    (s.queue.toList ++ xs.filterMap mail)[n]? = some (k,r) := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp got
  have len : n < ((xs.filterMap receipt).map Prod.fst).length := by simpa
  rw [h.keys,h.results,h.channel,List.getElem?_append_left len,List.getElem?_map,
    List.getElem?_append_left bound,List.getElem?_append_left bound,got]
  exact ⟨rfl,rfl,rfl⟩

@[coder_level 1] theorem split (run : Trace s (xs ++ ys) t) :
    ∃ u, Trace s xs u ∧ Trace u ys t := by
  generalize eq : xs ++ ys = log at run
  induction run generalizing xs with
  | nil => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,.nil,.nil⟩
  | cons hit tail ih =>
    cases xs with
    | nil => rw [List.nil_append] at eq; subst ys; exact ⟨_,.nil,.cons hit tail⟩
    | cons a as =>
      obtain ⟨rfl,more⟩ := List.cons.inj eq
      obtain ⟨_,left,right⟩ := ih more
      exact ⟨_,.cons hit left,right⟩

@[coder_level 2] theorem at_event (v : Valid s) (run : Trace s (xs ++ e :: ys) t) :
    ∃ u w, Trace s xs u ∧ Allowed u e ∧ Step u e w ∧ Valid w ∧ Trace w ys t := by
  obtain ⟨u,a,b⟩ := split run
  cases b with
  | cons hit tail =>
    have ok := (safe (K := K) (R := R)).transition _ _ _ (balance v a).valid hit
    exact ⟨_,_,a,ok.1,hit,ok.2,tail⟩

@[coder_level 1] theorem empty : Valid ({} : State K R) :=
  (safe (K := K) (R := R)).initial _ rfl

-- Count arbitrary equal keys, without asking an adapter for a BEq or
-- DecidableEq implementation. The ordered equations need no key comparison.
open scoped Classical

@[coder_level 0] noncomputable def issuedAt (k : K) (xs : List (Event K R)) :=
  (xs.filterMap issue).count k

@[coder_level 0] noncomputable def retiredAt (k : K) (xs : List (Event K R)) :=
  ((xs.filterMap receipt).map Prod.fst).count k

@[coder_level 0] noncomputable def outstanding (k : K) (s : State K R) : Nat :=
  if s.slot.map Prod.fst = some k then 1 else 0

@[coder_level 0] theorem active_count (s : State K R) (k : K) : (active s).count k = outstanding k s := by
  cases h : s.slot with
  | none => simp [active,outstanding,h]
  | some p => simp [active,outstanding,h,List.count_singleton]

@[coder_level 2] theorem Balance.per_key (h : Balance s xs t) (k : K) :
    outstanding k s + issuedAt k xs = retiredAt k xs + outstanding k t := by
  have eq := congrArg (List.count k) h.keys
  simpa only [List.count_append,active_count,issuedAt,retiredAt] using eq

-- Every cut of a complete or partial run has an actual pre-state, not
-- just a bound computed on a second trace with the same endpoint.
@[coder_level 2] theorem at_prefix (run : Trace {} (xs ++ ys) t) :
    ∃ u, Trace {} xs u ∧ Trace u ys t ∧ Balance {} xs u ∧
      u.issued = (xs.filterMap issue).length ∧ u.retired = (xs.filterMap receipt).length ∧
      ∀ k, issuedAt k xs = retiredAt k xs + outstanding k u ∧
        retiredAt k xs ≤ issuedAt k xs ∧ issuedAt k xs ≤ retiredAt k xs + 1 := by
  obtain ⟨u,left,right⟩ := split run
  have h := balance empty left
  refine ⟨u,left,right,h,by simpa using h.issued,by simpa using h.retired,?_⟩
  intro k
  have eq : issuedAt k xs = retiredAt k xs + outstanding k u := by
    simpa [show outstanding k ({} : State K R) = 0 by simp [outstanding]] using h.per_key k
  have one : outstanding k u ≤ 1 := by unfold outstanding; split <;> decide
  exact ⟨eq,by omega,by omega⟩

-- The middle state and counter increment are forced by the selected
-- consume occurrence. In particular the receiver has the producer's
-- envelope BEFORE consuming, regardless of any following steps.
@[coder_level 2] theorem consuming (v : Valid s)
    (run : Trace s (xs ++ .consume k r :: ys) t) :
    ∃ u, Trace s xs u ∧ Balance s xs u ∧ u.slot = some (k,.answered r) ∧
      u.queue = some (k,r) ∧
      let w := {u with slot := none,queue := none,retired := u.retired + 1}
      Valid w ∧ Trace w ys t ∧
      outstanding k s + issuedAt k xs = retiredAt k xs + 1 ∧
      pending s ++ xs.filter effect = (xs.filterMap receipt).flatMap cycle ++
        [.issue k,.launch k,.produce k r,.enqueue k r] := by
  obtain ⟨u,w,left,ok,hit,vw,right⟩ := at_event v run
  cases hit with
  | consume q =>
    have slot := ok.1
    have h := balance v left
    refine ⟨_,left,h,slot,q,vw,right,?_,?_⟩
    · simpa [show outstanding k u = 1 by simp [outstanding,slot]] using h.per_key k
    · simpa [pending,slot,q] using h.form

-- Extract a strict ordered suffix on the ORIGINAL list. Each intervening
-- stretch is rejection-only (the filter removes exactly Event.reject).
@[coder_level 0] theorem factor
    (h : xs.filter effect = zs ++ [.issue k,.launch k,.produce k r,.enqueue k r]) :
    ∃ past a b c d, xs = past ++ .issue k :: (a ++ .launch k :: (b ++
      .produce k r :: (c ++ .enqueue k r :: d))) ∧ past.filter effect = zs ∧
      a.filter effect = [] ∧ b.filter effect = [] ∧ c.filter effect = [] ∧ d.filter effect = [] := by
  obtain ⟨past,tail,rfl,done,h⟩ := List.filter_eq_append_iff.mp h
  obtain ⟨skip,tail,rfl,pre,_,h⟩ := List.filter_eq_cons_iff.mp h
  obtain ⟨a,tail,rfl,ha,_,h⟩ := List.filter_eq_cons_iff.mp h
  obtain ⟨b,tail,rfl,hb,_,h⟩ := List.filter_eq_cons_iff.mp h
  obtain ⟨c,d,rfl,hc,_,hd⟩ := List.filter_eq_cons_iff.mp h
  exact ⟨past ++ skip,a,b,c,d,(List.append_assoc ..).symm,
    by rw [List.filter_append,done,List.filter_eq_nil_iff.mpr pre,List.append_nil],
    List.filter_eq_nil_iff.mpr ha,List.filter_eq_nil_iff.mpr hb,List.filter_eq_nil_iff.mpr hc,hd⟩

-- Equality of filtered positions identifies an actual raw event cut,
-- not merely its label. This applies to any of the five milestones.
@[coder_level 0] theorem unique_cut {a b : List (Event K R)} {f : Event K R}
    (same : a ++ e :: xs = b ++ f :: ys) (left : effect e = true) (right : effect f = true)
    (index : (a.filter effect).length = (b.filter effect).length) :
    a = b ∧ e = f ∧ xs = ys := by
  rcases List.append_eq_append_iff.mp same with ⟨gap,rfl,more⟩ | ⟨gap,rfl,more⟩ <;>
    cases gap with
    | nil => simp_all
    | cons x rest =>
      obtain ⟨rfl,_⟩ := List.cons.inj more
      simp [List.filter_append,left,right] at index

@[coder_level 2] theorem provenance (run : Trace {} (xs ++ .consume k r :: ys) t) :
    ∃ past a b c d, xs = past ++ .issue k :: (a ++ .launch k :: (b ++
      .produce k r :: (c ++ .enqueue k r :: d))) ∧
      past.filter effect = (xs.filterMap receipt).flatMap cycle ∧
      a.filter effect = [] ∧ b.filter effect = [] ∧ c.filter effect = [] ∧ d.filter effect = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,form⟩ := consuming empty run
  exact factor form

-- A second consumption, even of the exact same envelope, needs a new
-- issue in the open interval. No freshness condition on either key.
@[coder_level 2] theorem between {j : K} {q : R} (v : Valid s)
    (run : Trace s (xs ++ .consume k r :: (ys ++ .consume j q :: zs)) t) :
    .issue j ∈ ys ∧ issuedAt j ys = retiredAt j ys + 1 ∧
    ys.filter effect = (ys.filterMap receipt).flatMap cycle ++
      [.issue j,.launch j,.produce j q,.enqueue j q] := by
  obtain ⟨_,_,_,_,_,valid,tail,_⟩ := consuming v run
  obtain ⟨_,_,_,_,_,_,_,eq,form⟩ := consuming valid tail
  have norm : ys.filter effect = _ := form
  refine ⟨?_,?_,norm⟩
  · have mem : Event.issue j ∈ ys.filter effect := by rw [norm]; simp
    exact (List.mem_filter.mp mem).1
  · simpa [outstanding] using eq

-- For each consume, the index in the retirement stream selects the
-- matching issue and exactly that result in both earlier streams. Works
-- at a partial start by prepending its still-live contributions.
@[coder_level 2] theorem ordinal (v : Valid s) (run : Trace s (xs ++ .consume k r :: ys) t) :
    active s ++ xs.filterMap issue = (xs.filterMap receipt).map Prod.fst ++ [k] ∧
    answered s ++ xs.filterMap output = xs.filterMap receipt ++ [(k,r)] ∧
    s.queue.toList ++ xs.filterMap mail = xs.filterMap receipt ++ [(k,r)] := by
  obtain ⟨_,_,h,slot,q,_⟩ := consuming v run
  exact ⟨by simpa [active,slot] using h.keys,by simpa [answered,slot] using h.results,
    by simpa [q] using h.channel⟩

@[coder_level 2] theorem exclusive {j : K} {q : R} (v : Valid s)
    (left : Trace s (xs ++ .consume k r :: ys) t)
    (right : Trace s (xs ++ .consume j q :: zs) u) : k = j ∧ r = q := by
  have one := (ordinal v left).2.1
  have two := (ordinal v right).2.1
  simpa using List.append_cancel_left (one.symm.trans two)

-- No validity premise is needed for this case. Filtering rejects does
-- not give permission to insert arbitrary proposals into a valid trace.
@[coder_level 2] theorem refusals (silent : xs.filter effect = []) :
    Trace s xs t ↔ s = t ∧ ∀ k r, .reject k r ∈ xs → s.queue ≠ some (k,r) := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h; simp
    · rintro ⟨rfl,_⟩; exact .nil
  | cons e es ih =>
    cases e <;> try contradiction
    change es.filter effect = [] at silent
    rename_i k r
    constructor
    · intro h
      cases h with
      | cons step tail =>
        change Step _ _ _ at step
        cases step with
        | reject bad =>
          obtain ⟨eq,ok⟩ := (ih silent).mp tail
          refine ⟨eq,fun j q mem => ?_⟩
          rcases List.mem_cons.mp mem with same | m
          · cases same; exact bad
          · exact ok j q m
    · rintro ⟨eq,ok⟩
      exact .cons (Step.reject (ok k r (by simp)))
        ((ih silent).mpr ⟨eq,fun j q mem => ok j q (List.mem_cons_of_mem _ mem)⟩)

namespace Controls

-- Even the same envelope can be retired twice following a real reissue.
-- The intervening stale proposal is recorded, not counted as an effect.
@[coder_level 2] theorem reuse (k : K) (r q : R) :
    Trace {} (cycle (k,r) ++ .reject k r :: cycle (k,q)) {issued := 2,retired := 2} := by
  exact .cons (Step.issue rfl) (.cons (Step.launch rfl) (.cons (Step.produce rfl)
    (.cons (Step.enqueue rfl rfl) (.cons (Step.consume rfl) (.cons (Step.reject (by simp))
    (.cons (Step.issue rfl) (.cons (Step.launch rfl) (.cons (Step.produce rfl)
    (.cons (Step.enqueue rfl rfl) (.cons (Step.consume rfl) .nil))))))))))

@[coder_level 2] theorem duplicate (k : K) (r q : R) (u : State K R) :
    ¬ Trace {} (cycle (k,r) ++ [.reject k r,.consume k q]) u := by
  intro bad
  have need := (between (xs := [.issue k,.launch k,.produce k r,.enqueue k r])
    (ys := [.reject k r]) (zs := []) (k := k) (r := r) (j := k) (q := q) empty bad).1
  simp at need

-- A nonmatching proposal can be rejected and the true result consumed.
-- Mutating just the consumed value, without changing a key, cannot work.
@[coder_level 2] theorem substitution (k : K) {r q : R} (ne : r ≠ q) :
    let xs : List (Event K R) := [.issue k,.launch k,.produce k r,.enqueue k r,.reject k q]
    Trace {} (xs ++ [.consume k r]) {issued := 1,retired := 1} ∧
    ∀ t, ¬ Trace {} (xs ++ [.consume k q]) t := by
  intro xs
  have good : Trace {} (xs ++ [.consume k r]) {issued := 1,retired := 1} :=
    .cons (Step.issue rfl) (.cons (Step.launch rfl) (.cons (Step.produce rfl)
      (.cons (Step.enqueue rfl rfl) (.cons (Step.reject (by simp [ne])) (.cons (Step.consume rfl) .nil)))))
  exact ⟨good,fun _ bad => ne (exclusive empty good bad).2⟩

end Controls
end Coder.System.PortHistory
