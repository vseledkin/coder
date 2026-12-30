import Coder.System.Levels

/-! Synchronous dispatch observations for the Coder root and its depth-one
CompactContext invocations. The key is supplied by the caller, not by Sigil.
Only `Row` has a report outcome. This monitor does not decide graph edges. -/
namespace Coder.System.VisitTrail

@[coder_level 0] structure Key where
  session : Nat
  run : Nat
  deriving DecidableEq

@[coder_level 0] structure Visit where
  key : Key
  agent : String
  site : String
  id : Nat
  frame : Nat
  deriving DecidableEq

@[coder_level 0] inductive Exit where
  | returned | failed
  deriving DecidableEq

@[coder_level 0] structure Close where
  visit : Visit
  phase : Exit
  deriving DecidableEq

@[coder_level 0] inductive Event where
  | running (v : Visit)
  | finish (c : Close)
  deriving DecidableEq

@[coder_level 0] def Event.start : Event → Option Visit
  | .running v => some v
  | .finish _ => none

@[coder_level 0] def Event.stop : Event → Option Close
  | .running _ => none
  | .finish c => some c

@[coder_level 1] structure State where
  started : List Visit := []
  stack : List Visit := []
  finished : List Close := []
  unwinding : Bool := false
  deriving DecidableEq

@[coder_level 0] def caller (v : Visit) : Bool :=
  v.agent == "Coder" && (v.site == "auto" || v.site == "forced")

/-- Only frame shape and first child, not the subsequent routing policy. -/
@[coder_level 1] def nested (v : Visit) : List Visit → Bool
  | [] => v.agent == "Coder" && v.frame == 0
  | [p] => caller p && v.agent == "CompactContext" && v.frame == p.id &&
      decide (p.id < v.id) && (v.id != p.id + 1 || v.site == "measure")
  | _ => false

/-- A caller can fail before a child is admitted (e.g. activation limit).
After a dispatch error only failure propagation is allowed. -/
@[coder_level 1] def canClose (s : State) (c : Close) : Bool :=
  c.phase == .failed || (!s.unwinding &&
    (!caller c.visit || decide (c.visit.id < s.started.length)))

@[coder_level 1] def step (k : Key) (s : State) : Event → Option State
  | .running v =>
    if v.key = k ∧ v.id = s.started.length + 1 ∧ s.unwinding = false ∧ nested v s.stack = true then
      some {s with started := s.started ++ [v], stack := v :: s.stack}
    else none
  | .finish c => match s.stack with
    | [] => none
    | v :: vs =>
      if c.visit.key = k ∧ c.visit = v ∧ canClose s c = true then
        some {s with stack := vs, finished := s.finished ++ [c], unwinding := c.phase == .failed}
      else none

@[coder_level 1] def run (k : Key) (s : State) (xs : List Event) : Option State :=
  xs.foldlM (step k) s

@[coder_invariant, coder_level 1] def Framed : List Visit → Prop
  | [] => True
  | v :: vs => nested v vs = true ∧ Framed vs

/-- Outstanding visits (top first) and observed exits partition all starts
by full identity. Their concatenation need not be in admission order. -/
@[coder_invariant, coder_level 1] def Valid (k : Key) (s : State) : Prop :=
  (s.started.map Visit.id = List.range' 1 s.started.length) ∧
  (∀ v ∈ s.started, v.key = k) ∧ Framed s.stack ∧
  (s.stack ++ s.finished.map Close.visit).Perm s.started

@[coder_level 1] theorem initial (k : Key) : Valid k {} := by
  simp [Valid, Framed]

@[coder_level 1] theorem one {k : Key} {s t : State} {e : Event}
    (ok : Valid k s) (hit : step k s e = some t) :
    Valid k t ∧ t.started = s.started ++ e.start.toList ∧
      t.finished = s.finished ++ e.stop.toList := by
  obtain ⟨ids, own, frames, perm⟩ := ok
  cases e with
  | running v =>
    simp only [step] at hit
    split at hit
    · rename_i h
      cases hit
      refine ⟨⟨?_, ?_, ⟨h.2.2.2, frames⟩, ?_⟩, rfl, by simp [Event.stop]⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, ids, List.length_append,
          List.length_singleton, List.range'_1_concat, h.2.1, Nat.add_comm 1]
      · simp only [List.mem_append, List.mem_singleton]
        rintro a (ha | rfl)
        · exact own _ ha
        · exact h.1
      · exact (perm.cons v).trans (List.perm_append_comm (l₁ := [v]))
    · contradiction
  | finish c =>
    simp only [step] at hit
    split at hit
    · contradiction
    · rename_i v vs hs
      split at hit
      · rename_i h
        cases hit
        rw [hs] at frames perm
        refine ⟨⟨ids, own, frames.2, ?_⟩, by simp [Event.start], rfl⟩
        simp only [List.map_append, List.map_cons, List.map_nil, h.2.1, ← List.append_assoc]
        exact List.perm_append_comm.trans perm
      · contradiction

@[coder_level 2] theorem history {k : Key} {s t : State} {xs : List Event}
    (ok : Valid k s) (hit : run k s xs = some t) :
    Valid k t ∧ t.started = s.started ++ xs.filterMap Event.start ∧
      t.finished = s.finished ++ xs.filterMap Event.stop := by
  induction xs generalizing s with
  | nil => simp [run] at hit; subst t; simp [ok]
  | cons e xs ih =>
    cases h : step k s e with
    | none => simp [run, List.foldlM_cons, h] at hit
    | some u =>
      have next : run k u xs = some t := by simpa [run, List.foldlM_cons, h] using hit
      obtain ⟨vu, a, b⟩ := one ok h
      obtain ⟨vt, c, d⟩ := ih vu next
      refine ⟨vt, ?_, ?_⟩ <;> cases e <;> simp [c, d, a, b, List.filterMap_cons, Event.start, Event.stop]

@[coder_level 1] theorem split_run {k : Key} {s t : State} {xs ys : List Event}
    (hit : run k s (xs ++ ys) = some t) :
    ∃ u, run k s xs = some u ∧ run k u ys = some t := by
  cases h : run k s xs with
  | none => unfold run at h; simp [run, List.foldlM_append, h] at hit
  | some u =>
    refine ⟨u, rfl, ?_⟩
    unfold run at h
    simpa [run, List.foldlM_append, h] using hit

@[coder_level 2] theorem prefixes {k : Key} {t : State} {xs ys : List Event}
    (hit : run k {} (xs ++ ys) = some t) :
    ∃ u, run k {} xs = some u ∧ Valid k u ∧ u.started = xs.filterMap Event.start ∧
      u.finished = xs.filterMap Event.stop ∧ run k u ys = some t := by
  obtain ⟨u, a, b⟩ := split_run hit
  obtain ⟨vu, c, d⟩ := history (initial k) a
  exact ⟨u, a, vu, c, d, b⟩

@[coder_level 1] theorem distinct {k : Key} {s : State} (ok : Valid k s) :
    (s.started.map Visit.id).Nodup ∧
    (s.stack.map Visit.id ++ s.finished.map (fun c => c.visit.id)).Nodup := by
  have h : (s.started.map Visit.id).Nodup := by rw [ok.1]; exact List.nodup_range'
  exact ⟨h, by simpa [List.map_map, Function.comp_def] using
    (ok.2.2.2.map Visit.id).nodup_iff.mpr h⟩

@[coder_level 0] theorem by_id {α : Type} {f : α → Nat} {xs : List α} {a b : α}
    (ok : (xs.map f).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at ok
    rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
    · rfl
    · exact False.elim (ok.1 (List.mem_map.mpr ⟨_, hb1, eq.symm⟩))
    · exact False.elim (ok.1 (List.mem_map.mpr ⟨_, ha1, eq⟩))
    · exact ih ok.2 ha1 hb1

@[coder_level 1] theorem completed {k : Key} {s : State} (ok : Valid k s)
    {c : Close} (h : c ∈ s.finished) :
    c.visit ∈ s.started ∧ c.visit.key = k ∧
    (∀ v ∈ s.started, v.id = c.visit.id → v = c.visit) ∧
    (∀ d ∈ s.finished, d.visit.id = c.visit.id → d = c) ∧
    (∀ v ∈ s.stack, v.id ≠ c.visit.id) := by
  have m := ok.2.2.2.mem_iff.mp (List.mem_append_right _ (List.mem_map_of_mem h))
  obtain ⟨a,b⟩ := distinct ok
  obtain ⟨_,d,apart⟩ := List.nodup_append.mp b
  exact ⟨m, ok.2.1 _ m, fun _ hv => by_id a hv m, fun _ hd => by_id d hd h,
    fun v hv => apart _ (List.mem_map_of_mem hv) _ (List.mem_map_of_mem h)⟩

@[coder_level 1] theorem partition {k : Key} {s : State} (ok : Valid k s) (v : Visit) :
    v ∈ s.started ↔ v ∈ s.stack ∨ ∃ c ∈ s.finished, c.visit = v := by
  rw [← ok.2.2.2.mem_iff, List.mem_append, List.mem_map]

@[coder_level 1] theorem serial {k : Key} {s : State} (ok : Valid k s) (i : Nat)
    (h : i < s.started.length) : s.started[i].id = i + 1 := by
  have e := congrArg (fun l : List Nat => l[i]?) ok.1
  simpa [List.getElem?_eq_getElem, h, Nat.add_comm] using e

@[coder_level 0] def select (agent site : String) (vs : List Visit) : List Nat :=
  (vs.filter (fun v => v.agent == agent && v.site == site)).map Visit.id

@[coder_level 1] theorem selected {k : Key} {s : State} (ok : Valid k s) (a b : String) :
    (select a b s.started).Sublist (s.started.map Visit.id) ∧
    (select a b s.started).Pairwise (· < ·) ∧
    ∀ n, n ∈ select a b s.started ↔
      ∃ v ∈ s.started, v.key = k ∧ v.agent = a ∧ v.site = b ∧ v.id = n := by
  have sub : (select a b s.started).Sublist (s.started.map Visit.id) :=
    List.filter_sublist.map Visit.id
  refine ⟨sub, List.Pairwise.sublist sub ?_, ?_⟩
  · rw [ok.1]; exact List.pairwise_lt_range'
  · intro n
    simp only [select, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨v, ⟨m, ha, hb⟩, eq⟩; exact ⟨v, m, ok.2.1 _ m, ha, hb, eq⟩
    · rintro ⟨v, m, _, ha, hb, eq⟩; exact ⟨v, ⟨m, ha, hb⟩, eq⟩

@[coder_level 1] theorem enter_iff {k : Key} {s t : State} {v : Visit} :
    step k s (.running v) = some t ↔
      v.key = k ∧ v.id = s.started.length + 1 ∧ s.unwinding = false ∧
      nested v s.stack = true ∧ t = {s with started := s.started ++ [v], stack := v :: s.stack} := by
  simp [step, and_assoc]
  grind

@[coder_level 1] theorem exit_iff {k : Key} {s t : State} {c : Close} :
    step k s (.finish c) = some t ↔
      c.visit.key = k ∧ canClose s c = true ∧
      ∃ tail, s.stack = c.visit :: tail ∧
        t = {s with stack := tail, finished := s.finished ++ [c], unwinding := c.phase == .failed} := by
  cases h : s.stack with
  | nil => simp [step, h]
  | cons v vs => simp [step, h]; grind

@[coder_level 2] theorem duplicate {k : Key} {s t : State} {c d : Close} {xs : List Event}
    (ok : Valid k s) (old : c ∈ s.finished) (hit : run k s xs = some t)
    (same : d.visit.id = c.visit.id) : step k t (.finish d) = none := by
  obtain ⟨vt, _, hf⟩ := history ok hit
  have m : c ∈ t.finished := by rw [hf]; exact List.mem_append_left _ old
  cases h : step k t (.finish d) with
  | none => rfl
  | some u =>
    obtain ⟨_, _, tail, eq, _⟩ := exit_iff.mp h
    exact False.elim ((completed vt m).2.2.2.2 d.visit (by simp [eq]) same)

@[coder_level 1] theorem frame_depth {vs : List Visit} (h : Framed vs) :
    vs.length ≤ 2 := by
  match vs with
  | [] | [_] | [_, _] => simp
  | _ :: _ :: _ :: _ => simp [Framed, nested] at h

@[coder_level 1] theorem child {v p : Visit} {vs : List Visit}
    (h : nested v (p :: vs) = true) :
    vs = [] ∧ caller p = true ∧ v.agent = "CompactContext" ∧ v.frame = p.id ∧
      p.id < v.id ∧ (v.id = p.id + 1 → v.site = "measure") := by
  cases vs with
  | nil => simp [nested] at h; grind
  | cons => simp [nested] at h

@[coder_level 1] theorem root_only {p : Visit} {vs : List Visit} (h : Framed (p :: vs))
    (call : caller p = true) : vs = [] := by
  cases vs with
  | nil => rfl
  | cons =>
    have c := (child h.1).2.2.1
    simp [caller, c] at call

@[coder_level 0] def Measures (m p : Visit) : Prop :=
  m.agent = "CompactContext" ∧ m.site = "measure" ∧ m.frame = p.id ∧ m.id = p.id + 1

/-- A still-open caller either has just started or has admitted its measurement.
No return may follow a failed dispatch, even if the child has been popped. -/
@[coder_invariant, coder_level 1] def Progress (s : State) : Prop :=
  (∀ p ∈ s.stack, caller p = true →
    p.id = s.started.length ∨ ∃ m ∈ s.started, Measures m p) ∧
  (s.unwinding = false → ∀ c ∈ s.finished, c.phase = .returned)

@[coder_level 1] theorem progress_step {k : Key} {s t : State} {e : Event}
    (pr : Progress s) (hit : step k s e = some t) : Progress t := by
  cases e with
  | running v =>
    obtain ⟨_, serialV, _, shape, rfl⟩ := enter_iff.mp hit
    refine ⟨?_, pr.2⟩
    intro p member call
    rcases List.mem_cons.mp member with rfl | old
    · left; simpa using serialV
    right
    rcases pr.1 p old call with last | ⟨m, hm, witness⟩
    · cases hs : s.stack with
      | nil => simp [hs] at old
      | cons a rest =>
        rw [hs] at shape old
        obtain ⟨rfl, _, ag, frame, _, first⟩ := child shape
        simp only [List.mem_singleton] at old
        subst p
        have h : v.id = a.id + 1 := by rw [last, serialV]
        exact ⟨v, by simp, ag, first h, frame, h⟩
    · exact ⟨m, List.mem_append_left _ hm, witness⟩
  | finish c =>
    obtain ⟨_, allow, vs, eq, rfl⟩ := exit_iff.mp hit
    refine ⟨fun p m => pr.1 p (by rw [eq]; exact List.mem_cons_of_mem _ m), ?_⟩
    intro quiet d hd
    cases phase : c.phase with
    | failed => simp [phase] at quiet
    | returned =>
      have q : s.unwinding = false := by simp [canClose, phase] at allow; exact allow.1
      rcases List.mem_append.mp hd with old | new
      · exact pr.2 q d old
      · exact (List.mem_singleton.mp new) ▸ phase

@[coder_level 1] theorem progress {k : Key} {s t : State} {xs : List Event}
    (pr : Progress s) (hit : run k s xs = some t) : Progress t := by
  induction xs generalizing s with
  | nil => simp [run] at hit; subst t; exact pr
  | cons e xs ih =>
    cases h : step k s e with
    | none => simp [run, List.foldlM_cons, h] at hit
    | some u =>
      exact ih (progress_step pr h) (by simpa [run, List.foldlM_cons, h] using hit)

/-- A cut at any accepted event, with both projections still in raw order. -/
@[coder_level 2] theorem cut {k : Key} {t : State} {xs ys : List Event} {e : Event}
    (hit : run k {} (xs ++ e :: ys) = some t) :
    ∃ s u, Valid k s ∧ Progress s ∧ s.started = xs.filterMap Event.start ∧
      s.finished = xs.filterMap Event.stop ∧ step k s e = some u ∧ run k u ys = some t := by
  obtain ⟨s, before, vs, a, b, after⟩ := prefixes hit
  have pr := progress (by simp [Progress]) before
  cases h : step k s e with
  | none => simp [run, List.foldlM_cons, h] at after
  | some u => exact ⟨s, u, vs, pr, a, b, h, by simpa [run, List.foldlM_cons, h] using after⟩

@[coder_level 2] theorem position {k : Key} {t : State} {xs ys : List Event} {v : Visit}
    (hit : run k {} (xs ++ .running v :: ys) = some t) :
    v.key = k ∧ v.id = (xs.filterMap Event.start).length + 1 ∧
      (v.agent = "Coder" ∧ v.frame = 0 ∨
        ∃ p, p ∈ xs.filterMap Event.start ∧ caller p = true ∧
          v.agent = "CompactContext" ∧ v.frame = p.id ∧ p.id < v.id ∧
          (v.id = p.id + 1 → v.site = "measure")) := by
  obtain ⟨s, u, ok, _, a, _, h, _⟩ := cut hit
  obtain ⟨key, serialV, _, shape, _⟩ := enter_iff.mp h
  rw [← a]
  refine ⟨key, serialV, ?_⟩
  cases hs : s.stack with
  | nil => left; simpa [hs, nested] using shape
  | cons p vs =>
    rw [hs] at shape
    exact Or.inr ⟨p, (partition ok p).mpr (.inl (by simp [hs])), (child shape).2⟩

/-- Each finish corresponds to a unique earlier Running in the same trace,
whose serial cannot already be in the earlier exit projection. -/
@[coder_level 2] theorem prior {k : Key} {t : State} {xs ys : List Event} {c : Close}
    (hit : run k {} (xs ++ .finish c :: ys) = some t) :
    c.visit.key = k ∧ Event.running c.visit ∈ xs ∧
    (∀ v, Event.running v ∈ xs → v.id = c.visit.id → v = c.visit) ∧
    (∀ d, Event.finish d ∈ xs → d.visit.id ≠ c.visit.id) := by
  obtain ⟨s, u, ok, _, a, b, h, _⟩ := cut hit
  obtain ⟨own, _, tail, eq, _⟩ := exit_iff.mp h
  have m := (partition ok c.visit).mpr (.inl (by simp [eq]))
  refine ⟨own, ?_, ?_, ?_⟩
  · rw [a] at m
    obtain ⟨e, he, value⟩ := List.mem_filterMap.mp m
    cases e <;> simp [Event.start] at value
    subst_vars; exact he
  · intro v hv
    exact by_id (distinct ok).1 (by rw [a]; exact List.mem_filterMap.mpr ⟨_, hv, rfl⟩) m
  · intro d hd eqId
    have md : d ∈ s.finished := by rw [b]; exact List.mem_filterMap.mpr ⟨_, hd, rfl⟩
    exact (completed ok md).2.2.2.2 c.visit (by simp [eq]) eqId.symm

/-- The first measured child has already returned, as have all other
admitted children of this parent. The top-only pop leaves no pending child. -/
@[coder_level 2] theorem parent_return {k : Key} {t : State} {xs ys : List Event} {p : Visit}
    (hit : run k {} (xs ++ .finish ⟨p, .returned⟩ :: ys) = some t) (call : caller p = true) :
    (∃ m ∈ xs.filterMap Event.start, Measures m p) ∧
    (∀ v ∈ xs.filterMap Event.start, p.id < v.id →
      Close.mk v .returned ∈ xs.filterMap Event.stop) := by
  obtain ⟨s, u, ok, pr, a, b, h, _⟩ := cut hit
  obtain ⟨_, allow, vs, eq, _⟩ := exit_iff.mp h
  change s.stack = p :: vs at eq
  have frames := ok.2.2.1
  rw [eq] at frames
  have empty := root_only frames call
  subst vs
  simp [canClose, call] at allow
  rw [← a, ← b]
  refine ⟨(pr.1 p (by simp [eq]) call).resolve_left (Nat.ne_of_lt allow.2), ?_⟩
  intro v hv lt
  rcases (partition ok v).mp hv with live | ⟨c, hc, hcv⟩
  · simp [eq] at live; subst v; exact False.elim (Nat.lt_irrefl _ lt)
  · have close : c = ⟨v, .returned⟩ := by
      have phase := pr.2 allow.1 c hc
      cases c; simp_all
    exact close ▸ hc

@[coder_level 1] theorem refuse_start {k : Key} {s : State} {v : Visit}
    (bad : v.key ≠ k ∨ v.id ≠ s.started.length + 1 ∨ s.unwinding = true ∨
      nested v s.stack = false) : step k s (.running v) = none := by
  cases h : step k s (.running v) with
  | none => rfl
  | some t => obtain ⟨_, _, _, _, _⟩ := enter_iff.mp h; grind

@[coder_level 1] theorem refuse_exit {k : Key} {s : State} {c : Close}
    (bad : c.visit.key ≠ k ∨ s.stack.head? ≠ some c.visit ∨ canClose s c = false) :
    step k s (.finish c) = none := by
  cases h : step k s (.finish c) with
  | none => rfl
  | some t =>
    obtain ⟨_, _, vs, eq, _⟩ := exit_iff.mp h
    rw [eq, List.head?_cons] at bad
    grind

/-- Externally captured report data, keyed by the wrapper in the same way
as the callback. Not an additional field of `Event`. -/
@[coder_level 0] structure Row where
  visit : Visit
  outcome : String
  deriving DecidableEq

/-- `failed` is also a legitimate *returned* primitive label, e.g. admit.
Only the dispatch failure default and the child-call success label are fixed
here. The graph-specific label relation is a separate obligation. -/
@[coder_level 1] def compatible (c : Close) (r : Row) : Bool :=
  decide (r.visit = c.visit) && match c.phase with
    | .failed => r.outcome == "failed"
    | .returned => !caller c.visit || r.outcome == "done"

/-- Strict check for an independently supplied complete report, not a
requirement imposed on unfinished notification prefixes. -/
@[coder_level 1] def paired (s : State) (rs : List Row) : Bool :=
  s.stack.isEmpty && decide (rs.map Row.visit = s.started) &&
    s.finished.all (fun c => rs.any (compatible c))

@[coder_level 1] theorem pair_spec {s : State} {rs : List Row} :
    paired s rs = true ↔ s.stack = [] ∧ rs.map Row.visit = s.started ∧
      ∀ c ∈ s.finished, ∃ r ∈ rs, compatible c r = true := by
  simp [paired, List.all_eq_true, List.any_eq_true, and_assoc]

@[coder_level 1] theorem compatible_spec {c : Close} {r : Row} :
    compatible c r = true ↔ r.visit = c.visit ∧
      (c.phase = .failed → r.outcome = "failed") ∧
      (c.phase = .returned → caller c.visit = true → r.outcome = "done") := by
  cases h : c.phase <;> simp [compatible, h] <;> grind

@[coder_level 1] theorem report_ids {k : Key} {s : State} {rs : List Row}
    (ok : Valid k s) (check : paired s rs = true) :
    rs.map (fun r => r.visit.id) = List.range' 1 rs.length := by
  have eq := (pair_spec.mp check).2.1
  have ids := ok.1
  rw [← eq, List.map_map, List.length_map] at ids
  exact ids

/-- Row ↔ exit is by serial and full identity, never by zipping completion
order with report order. A row's label remains supplied, not reconstructed. -/
@[coder_level 2] theorem row_match {k : Key} {s : State} {rs : List Row}
    (ok : Valid k s) (check : paired s rs = true) {r : Row} (mem : r ∈ rs) :
    r.visit.key = k ∧ (∀ q ∈ rs, q.visit.id = r.visit.id → q = r) ∧
      ∃ c ∈ s.finished, c.visit = r.visit ∧ compatible c r = true ∧
        ∀ d ∈ s.finished, d.visit.id = r.visit.id → d = c := by
  obtain ⟨empty, order, covers⟩ := pair_spec.mp check
  have nd : (rs.map (fun q => q.visit.id)).Nodup := by
    rw [report_ids ok check]; exact List.nodup_range'
  have uniq : ∀ q ∈ rs, q.visit.id = r.visit.id → q = r := fun _ h => by_id nd h mem
  have start : r.visit ∈ s.started := by rw [← order]; exact List.mem_map_of_mem mem
  refine ⟨ok.2.1 _ start, uniq, ?_⟩
  rcases (partition ok r.visit).mp start with live | ⟨c,hc,eq⟩
  · simp [empty] at live
  obtain ⟨q, hq, matchesRow⟩ := covers _ hc
  have same := (compatible_spec.mp matchesRow).1.trans eq
  have qr := uniq _ hq (congrArg Visit.id same)
  subst q
  exact ⟨c, hc, eq, matchesRow, fun d hd h =>
    (completed ok hc).2.2.2.1 _ hd (h.trans (congrArg Visit.id eq.symm))⟩

/-- A reusable projection for queue.delivered, turn.ready, measure.fits etc. -/
@[coder_level 0] def outcomes (a b label : String) (rs : List Row) : List Nat :=
  select a b ((rs.filter (fun r => r.outcome == label)).map Row.visit)

@[coder_level 1] theorem outcome_order {k : Key} {s : State} {rs : List Row}
    (ok : Valid k s) (check : paired s rs = true) (a b label : String) :
    (outcomes a b label rs).Sublist (select a b s.started) ∧
    (outcomes a b label rs).Pairwise (· < ·) := by
  have sub : (outcomes a b label rs).Sublist (select a b s.started) := by
    rw [← (pair_spec.mp check).2.1]
    exact ((List.filter_sublist.map Row.visit).filter _).map Visit.id
  exact ⟨sub, (selected ok a b).2.1.sublist sub⟩

@[coder_level 0] theorem outcome_iff {a b label : String} {rs : List Row} {i : Nat} :
    i ∈ outcomes a b label rs ↔ ∃ r ∈ rs, r.visit.agent = a ∧ r.visit.site = b ∧
      r.outcome = label ∧ r.visit.id = i := by
  simp only [outcomes, select, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨v, ⟨⟨r, ⟨hr, hl⟩, rfl⟩, ha, hb⟩, hi⟩; exact ⟨r, hr, ha, hb, hl, hi⟩
  · rintro ⟨r, hr, ha, hb, hl, hi⟩; exact ⟨_, ⟨⟨r, ⟨hr, hl⟩, rfl⟩, ha, hb⟩, hi⟩

/-- This direction requires a report label distinct from the failure default.
In particular a queue.delivered row has a matching return, not vice versa. -/
@[coder_level 2] theorem reported_return {k : Key} {s : State} {rs : List Row}
    (ok : Valid k s) (check : paired s rs = true) {a b label : String} {i : Nat}
    (hit : i ∈ outcomes a b label rs) (notFail : label ≠ "failed") :
    ∃ v ∈ s.started, v.key = k ∧ v.agent = a ∧ v.site = b ∧ v.id = i ∧
      Close.mk v .returned ∈ s.finished := by
  obtain ⟨r, hr, ag, site, value, serialR⟩ := outcome_iff.mp hit
  obtain ⟨key, _, c, hc, eq, compatibleR, _⟩ := row_match ok check hr
  have m : r.visit ∈ s.started := by
    rw [← (pair_spec.mp check).2.1]; exact List.mem_map_of_mem hr
  refine ⟨_, m, key, ag, site, serialR, ?_⟩
  have phase : c.phase = .returned := by
    cases h : c.phase with
    | returned => rfl
    | failed => exact False.elim (notFail (value.symm.trans ((compatible_spec.mp compatibleR).2.1 h)))
  have same : c = ⟨r.visit, .returned⟩ := by cases c; simp_all
  exact same ▸ hc

/-- Any reported non-default label, including queue.delivered, locates
an ordered Running/Returned pair in the unfiltered observation trace. -/
@[coder_level 2] theorem locate {k : Key} {s : State} {rs : List Row} {xs : List Event}
    (admitted : run k {} xs = some s) (check : paired s rs = true)
    {a b label : String} {i : Nat} (hit : i ∈ outcomes a b label rs)
    (notFail : label ≠ "failed") :
    ∃ v pre mid post, v.key = k ∧ v.agent = a ∧ v.site = b ∧ v.id = i ∧
      i = (pre.filterMap Event.start).length + 1 ∧
      xs = pre ++ .running v :: (mid ++ .finish ⟨v, .returned⟩ :: post) := by
  obtain ⟨ok, _, stops⟩ := history (initial k) admitted
  obtain ⟨v, _, key, agent, site, serialV, ret⟩ := reported_return ok check hit notFail
  change s.finished = xs.filterMap Event.stop at stops
  rw [stops] at ret
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp ret
  have same : e = .finish ⟨v, .returned⟩ := by cases e <;> simp [Event.stop] at eq <;> simp [eq]
  rw [same] at he
  obtain ⟨before, post, rfl⟩ := List.mem_iff_append.mp he
  have start : Event.running v ∈ before := (prior admitted).2.1
  obtain ⟨pre, mid, rfl⟩ := List.mem_iff_append.mp start
  simp only [List.append_assoc, List.cons_append] at admitted ⊢
  exact ⟨v, pre, mid, post, key, agent, site, serialV,
    serialV.symm.trans (position admitted).2.1, rfl⟩

/-- An observer prefix may end mid-dispatch even when the final report
has already been captured elsewhere. It contains exactly an initial segment
of report identities; agreement alone does not restore any missing phases. -/
@[coder_level 2] theorem report_prefix {k : Key} {t : State} {rs : List Row} {xs ys : List Event}
    (hit : run k {} (xs ++ ys) = some t) (check : paired t rs = true) :
    rs.map Row.visit = xs.filterMap Event.start ++ ys.filterMap Event.start ∧
    ∃ u, run k {} xs = some u ∧ Valid k u ∧ Progress u ∧
      u.started = (rs.map Row.visit).take u.started.length ∧
      u.finished = xs.filterMap Event.stop := by
  obtain ⟨u, before, ok, a, b, _⟩ := prefixes hit
  have eq : rs.map Row.visit = xs.filterMap Event.start ++ ys.filterMap Event.start := by
    rw [(pair_spec.mp check).2.1, (history (initial k) hit).2.1, List.filterMap_append]
    rfl
  refine ⟨eq, u, before, ok, progress (by simp [Progress]) before, ?_, b⟩
  rw [eq, ← a, List.take_left]

@[coder_level 1] theorem unwind_only {k : Key} {s t : State} {e : Event}
    (failed : s.unwinding = true) (hit : step k s e = some t) :
    ∃ v, e = .finish ⟨v, .failed⟩ ∧ s.stack = v :: t.stack ∧ t.unwinding = true := by
  cases e with
  | running v => simp [step, failed] at hit
  | finish c =>
    obtain ⟨_, allowed, vs, eq, rfl⟩ := exit_iff.mp hit
    cases c with
    | mk v phase =>
      cases phase with
      | returned => simp [canClose, failed] at allowed
      | failed => exact ⟨v, rfl, eq, rfl⟩

/-- Every later start while the caller is still open belongs to this exact
frame, including a sibling of an already closed measurement. -/
@[coder_invariant, coder_level 1] def Window (s : State) : Prop :=
  ∀ p ∈ s.stack, caller p = true → ∀ v ∈ s.started, p.id < v.id →
    v.agent = "CompactContext" ∧ v.frame = p.id

@[coder_level 1] theorem window_step {k : Key} {s t : State} {e : Event}
    (ok : Valid k s) (w : Window s) (hit : step k s e = some t) : Window t := by
  cases e with
  | finish c =>
    obtain ⟨_, _, vs, eq, rfl⟩ := exit_iff.mp hit
    exact fun p m => w p (by rw [eq]; exact List.mem_cons_of_mem _ m)
  | running u =>
    obtain ⟨_, fresh, _, shape, rfl⟩ := enter_iff.mp hit
    intro p active call v mem lt
    rcases List.mem_cons.mp active with head | old
    · subst p
      rcases List.mem_append.mp mem with earlier | new
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp earlier
        have pos := serial ok i hi
        omega
      · have eq : v = u := List.mem_singleton.mp new
        subst v; exact False.elim (Nat.lt_irrefl _ lt)
    · rcases List.mem_append.mp mem with earlier | new
      · exact w _ old call _ earlier lt
      have eq : v = u := List.mem_singleton.mp new
      subst v
      cases hs : s.stack with
      | nil => simp [hs] at old
      | cons a rest =>
        rw [hs] at shape old
        obtain ⟨rfl, _, ag, frame, _⟩ := child shape
        simp only [List.mem_singleton] at old
        exact ⟨ag, by rw [old, frame]⟩

@[coder_level 1] theorem window {k : Key} {s t : State} {xs : List Event}
    (ok : Valid k s) (w : Window s) (hit : run k s xs = some t) : Window t := by
  induction xs generalizing s with
  | nil => simp [run] at hit; subst t; exact w
  | cons e xs ih =>
    cases h : step k s e with
    | none => simp [run, List.foldlM_cons, h] at hit
    | some u =>
      exact ih (one ok h).1 (window_step ok w h) (by simpa [run, List.foldlM_cons, h] using hit)

@[coder_level 2] theorem siblings {k : Key} {t : State} {xs ys : List Event} {p : Visit}
    (hit : run k {} (xs ++ .finish ⟨p, .returned⟩ :: ys) = some t) (call : caller p = true)
    {v : Visit} (mem : v ∈ xs.filterMap Event.start) (after : p.id < v.id) :
    v.key = k ∧ v.agent = "CompactContext" ∧ v.frame = p.id ∧
      Close.mk v .returned ∈ xs.filterMap Event.stop := by
  obtain ⟨s, before, ok, a, _, rest⟩ := prefixes hit
  have w := window (initial k) (by simp [Window]) before
  have mv : v ∈ s.started := by rw [a]; exact mem
  cases hs : step k s (.finish ⟨p, .returned⟩) with
  | none => simp [run, List.foldlM_cons, hs] at rest
  | some u =>
    obtain ⟨_, _, vs, eq, _⟩ := exit_iff.mp hs
    obtain ⟨ag, frame⟩ := w p (by simp [eq]) call v mv after
    exact ⟨ok.2.1 _ mv, ag, frame, (parent_return hit call).2 _ mem after⟩

namespace Demo

@[coder_level 0] def key : Key := ⟨12, 4⟩

@[coder_level 0] def root (i : Nat) (site : String) : Visit := ⟨key, "Coder", site, i, 0⟩

@[coder_level 0] def measure (i : Nat) : Visit := ⟨key, "CompactContext", "measure", i+1, i⟩

@[coder_level 0] def ok (v : Visit) : Event := .finish ⟨v, .returned⟩

@[coder_level 0] def err (v : Visit) : Event := .finish ⟨v, .failed⟩

@[coder_level 0] def flat (vs : List Visit) : List Event :=
  vs.flatMap (fun v => [.running v, ok v])

/-- `i` denotes the turn site, not a logical turn number. -/
@[coder_level 1] def beforeAuto (i : Nat) : List Visit :=
  [root i "turn", root (i+1) "edit", root (i+2) "budget", root (i+3) "drain", root (i+4) "gate"]

@[coder_level 1] def afterAuto (i : Nat) : List Visit :=
  [root (i+7) "recheck", root (i+8) "progress", root (i+9) "context", root (i+10) "fit",
   root (i+11) "ask", root (i+12) "prior", root (i+13) "decode", root (i+14) "accept",
   root (i+15) "classify", root (i+16) "finish", root (i+17) "final", root (i+18) "queue"]

@[coder_level 1] def lap (i : Nat) : List Event :=
  let p := root (i+5) "auto"
  let m := measure (i+5)
  flat (beforeAuto i) ++ [.running p, .running m, ok m, ok p] ++ flat (afterAuto i)

/-- An independent start-ordered report proposal (not the order of exits). -/
@[coder_level 1] def rows (i : Nat) (queue : String) : List Row :=
  [⟨root i "turn", "ready"⟩, ⟨root (i+1) "edit", "ready"⟩, ⟨root (i+2) "budget", "allowed"⟩,
   ⟨root (i+3) "drain", "ready"⟩, ⟨root (i+4) "gate", "probe"⟩,
   ⟨root (i+5) "auto", "done"⟩, ⟨measure (i+5), "fits"⟩, ⟨root (i+7) "recheck", "allowed"⟩,
   ⟨root (i+8) "progress", "ready"⟩, ⟨root (i+9) "context", "ready"⟩,
   ⟨root (i+10) "fit", "ready"⟩, ⟨root (i+11) "ask", "returned"⟩,
   ⟨root (i+12) "prior", "drained"⟩, ⟨root (i+13) "decode", "valid"⟩,
   ⟨root (i+14) "accept", "ready"⟩, ⟨root (i+15) "classify", "final"⟩,
   ⟨root (i+16) "finish", "final"⟩, ⟨root (i+17) "final", "ready"⟩,
   ⟨root (i+18) "queue", queue⟩]

@[coder_level 1] def trace : List Event := flat [root 1 "open"] ++ lap 2 ++ lap 21

@[coder_level 1] def report : List Row :=
  [⟨root 1 "open", "ready"⟩] ++ rows 2 "delivered" ++ rows 21 "done"

@[coder_level 2] def check (xs : List Event) (rs : List Row) : Bool :=
  match run key {} xs with
  | some s => paired s rs
  | none => false

@[coder_level 2] theorem continuation :
    check trace report = true ∧
    select "Coder" "turn" (trace.filterMap Event.start) = [2, 21] ∧
    select "Coder" "queue" (trace.filterMap Event.start) = [20, 39] ∧
    outcomes "Coder" "queue" "delivered" report = [20] ∧
    outcomes "Coder" "queue" "done" report = [39] ∧
    outcomes "CompactContext" "measure" "fits" report = [8, 27] ∧
    select "CompactContext" "send" (trace.filterMap Event.start) = [] := by decide

@[coder_level 1] def pre : List Event := flat (root 1 "open" :: beforeAuto 2)

@[coder_level 0] def parent := root 7 "auto"

@[coder_level 0] def m := measure 7

@[coder_level 1] def pending : List Event := pre ++ [.running parent, .running m]

@[coder_level 1] def nestedOk : List Event := pending ++ [ok m, ok parent]

@[coder_level 2] theorem pending_witness :
    (run key {} pending).map State.stack = some [m, parent] ∧
    (run key {} pending).map (fun s => s.started.map Visit.id) = some [1,2,3,4,5,6,7,8] ∧
    (run key {} pending).map (fun s => s.finished.map (fun c => c.visit.id)) = some [1,2,3,4,5,6] := by
  decide

@[coder_level 2] theorem postorder :
    (run key {} nestedOk).map (fun s => s.started.map Visit.id) = some [1,2,3,4,5,6,7,8] ∧
    (run key {} nestedOk).map (fun s => s.finished.map (fun c => c.visit.id)) =
      some [1,2,3,4,5,6,8,7] ∧
    (run key {} nestedOk).map State.stack = some [] := by decide

@[coder_level 1] def failure : List Event := pending ++ [err m, err parent]

@[coder_level 1] def failedRows : List Row :=
  report.take 6 ++ [⟨parent, "failed"⟩, ⟨m, "failed"⟩]

@[coder_level 2] theorem unwind :
    check failure failedRows = true ∧
    (run key {} failure).map State.unwinding = some true ∧
    run key {} (pending ++ [err m, ok parent]) = none ∧
    run key {} (failure ++ [.running (root 9 "recheck")]) = none ∧
    check failure (report.take 8) = false ∧
    check failure (report.take 6 ++ [⟨m,"failed"⟩, ⟨parent,"failed"⟩]) = false := by decide

@[coder_level 2] theorem refusals :
    run key {} (pre ++ [.running parent, ok parent]) = none ∧
    run key {} (pending ++ [ok parent]) = none ∧
    run key {} (pending ++ [ok {m with site := "plan"}]) = none ∧
    run key {} (pending ++ [err {m with frame := 0}]) = none ∧
    run key {} (pending ++ [ok {m with key := ⟨12, 3⟩}]) = none ∧
    run key {} (pending ++ [ok {m with key := ⟨13, 4⟩}]) = none ∧
    run key {} (nestedOk ++ [ok parent]) = none ∧
    run key {} (nestedOk ++ [.running (root 8 "recheck")]) = none ∧
    run key {} (pre ++ [.running {parent with id := 8}]) = none ∧
    run key {} (pre ++ [.running {parent with key := ⟨12, 3⟩}]) = none ∧
    run key {} (pre ++ [.running parent, .running {m with frame := 0}]) = none ∧
    run key {} (pre ++ [.running parent, .running {m with site := "plan"}]) = none := by decide

/-- The same observed prefix finishes queue 20 in either case; only the
supplied row distinguishes stopping from continuation. No routing inference. -/
@[coder_level 2] theorem ambiguous :
    check (flat [root 1 "open"] ++ lap 2) (report.take 20) = true ∧
    check (flat [root 1 "open"] ++ lap 2) ([⟨root 1 "open", "ready"⟩] ++ rows 2 "done") = true ∧
    outcomes "Coder" "queue" "delivered" (report.take 20) = [20] ∧
    outcomes "Coder" "queue" "delivered" ([⟨root 1 "open", "ready"⟩] ++ rows 2 "done") = [] := by
  decide

@[coder_level 1] theorem label_collision :
    let admit : Visit := ⟨key, "CompactContext", "admit", 12, 7⟩
    let r : Row := ⟨admit, "failed"⟩
    compatible ⟨admit, .returned⟩ r = true ∧ compatible ⟨admit, .failed⟩ r = true := by decide

/-- No function on notifications alone recovers delivered IDs for every
compatible row proposal. This is intentionally a prefix statement. -/
@[coder_level 2] theorem no_decoder :
    ¬ ∃ decode : List Event → List Nat, ∀ xs rs, check xs rs = true →
      decode xs = outcomes "Coder" "queue" "delivered" rs := by
  rintro ⟨decode, correct⟩
  obtain ⟨a,b,l,r⟩ := ambiguous
  have impossible := l.symm.trans ((correct _ _ a).symm.trans ((correct _ _ b).trans r))
  contradiction

@[coder_level 2] theorem two_children :
    let plan : Visit := ⟨key, "CompactContext", "plan", 9, 7⟩
    let xs := pending ++ [ok m, .running plan, ok plan, ok parent]
    let rs := report.take 7 ++ [⟨m, "required"⟩, ⟨plan, "noCut"⟩]
    check xs rs = true ∧
    (run key {} xs).map (fun s => s.finished.map (fun c => c.visit.id)) =
      some [1,2,3,4,5,6,8,9,7] ∧
    run key {} (pending ++ [ok m, .running {plan with frame := 8}]) = none ∧
    run key {} (pending ++ [ok m, .running plan, ok parent]) = none ∧
    check pending (report.take 8) = false ∧
    check (pre ++ [.running parent, err parent]) (report.take 6 ++ [⟨parent, "failed"⟩]) = true := by
  decide

end Demo
end Coder.System.VisitTrail
