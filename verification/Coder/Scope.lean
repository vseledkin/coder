import Coder.System.Levels
/-! Read-only Scope replay of the synthetic Brief mockup. These are structural
sites in one fixed revision, not a claim that the Teams program executes. -/
namespace Coder.Scope

@[coder_level 0] inductive Site | read | analyze | join | write | validate deriving DecidableEq
@[coder_level 0] inductive Phase | running | waiting | returned | failed | cancelled | denied | verified
  deriving DecidableEq

@[coder_level 0] structure Visit where
  id : Nat
  site : Site
  lane : Nat
  parents : List Nat
  start : Nat
  finish : Nat
  outcome : Phase

@[coder_level 0] def demo (failed : Bool) : List Visit :=
  [⟨1, .read,     0, [],     0,  300, .returned⟩,
   ⟨2, .analyze,  1, [1],  400, 2100, .returned⟩,
   ⟨3, .analyze,  2, [1],  400, 1300, .returned⟩,
   ⟨4, .join,     0, [2,3], 2200, 2500, .returned⟩,
   ⟨5, .write,    0, [4], 2600, 3600, .returned⟩,
   ⟨6, .validate, 0, [5], 3700, 4200, if failed then .failed else .verified⟩]

@[coder_level 1] def Visit.phaseAt (v : Visit) (cursor : Nat) : Phase :=
  if v.finish ≤ cursor then v.outcome else .running

@[coder_level 0] def visible (xs : List Visit) (cursor : Nat) : List Visit :=
  xs.filter fun v => decide (v.start ≤ cursor)

-- Strictly earlier starts give each causal edge a decreasing rank, even
-- though siblings can start together and finish in either order.
@[coder_level 1] def causal (xs : List Visit) : Bool :=
  xs.all fun v => v.parents.all fun id => xs.any fun p =>
    decide (p.id = id ∧ p.start < v.start ∧ p.finish ≤ v.start ∧
      (p.outcome = .returned ∨ p.outcome = .verified))

theorem demo_valid (failed : Bool) :
    (demo failed).Pairwise (fun a b => a.start ≤ b.start) ∧
    ((demo failed).map Visit.id).Nodup ∧ causal (demo failed) = true := by
  constructor
  · simp [demo]
  · cases failed <;> decide

@[coder_level 0] theorem visible_iff (xs : List Visit) (cursor : Nat) (v : Visit) :
    v ∈ visible xs cursor ↔ v ∈ xs ∧ v.start ≤ cursor := by
  simp [visible]

@[coder_level 1] theorem cursor_prefix (xs : List Visit) (early late : Nat) (le : early ≤ late)
    (ordered : xs.Pairwise (fun a b => a.start ≤ b.start)) :
    ∃ more, visible xs late = visible xs early ++ more := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ordered
    by_cases h : x.start ≤ early
    · obtain ⟨more, eq⟩ := ih rest
      refine ⟨more, ?_⟩
      unfold visible at eq ⊢
      simp [h, Nat.le_trans h le, eq]
    · have empty : visible (x :: xs) early = [] := by
        cases eq : visible (x :: xs) early with
        | nil => rfl
        | cons y ys =>
          have seen : y ∈ visible (x :: xs) early := by simp [eq]
          obtain ⟨mem, started⟩ := (visible_iff _ _ _).mp seen
          rcases List.mem_cons.mp mem with rfl | later
          · exact False.elim (h started)
          · exact False.elim (h (Nat.le_trans (first y later) started))
      exact ⟨visible (x :: xs) late, by rw [empty, List.nil_append]⟩

theorem visible_parent (xs : List Visit) (ok : causal xs = true) (cursor : Nat)
    (v : Visit) (seen : v ∈ visible xs cursor) (id : Nat) (ref : id ∈ v.parents) :
    ∃ p ∈ visible xs cursor, p.id = id ∧ p.start < v.start ∧ p.finish ≤ v.start ∧
      (p.phaseAt cursor = .returned ∨ p.phaseAt cursor = .verified) := by
  simp only [causal, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at ok
  obtain ⟨mem, started⟩ := (visible_iff _ _ _).mp seen
  obtain ⟨p, hp, same, before, done, good⟩ := ok v mem id ref
  refine ⟨p, (visible_iff _ _ _).mpr ⟨hp, Nat.le_trans (Nat.le_of_lt before) started⟩,
    same, before, done, ?_⟩
  rw [Visit.phaseAt, ite_eq_left (Nat.le_trans done started)]
  exact good

-- Selecting an activation uses its site, not its lane or its position in
-- completion order. Selecting that site returns every visible activation.
@[coder_level 1] def selected (xs : List Visit) (cursor : Nat) (site : Site) : List Visit :=
  visible (xs.filter fun v => decide (v.site = site)) cursor

@[coder_level 1] theorem linked_selection (xs : List Visit) (cursor : Nat) (site : Site) (v : Visit) :
    v ∈ selected xs cursor site ↔ v ∈ visible xs cursor ∧ v.site = site := by
  simp only [selected, visible_iff, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨⟨mem, same⟩, started⟩ => ⟨⟨mem, started⟩, same⟩,
         fun ⟨⟨mem, started⟩, same⟩ => ⟨⟨mem, same⟩, started⟩⟩

@[coder_level 1] theorem two_visits (failed : Bool) (cursor : Nat) (started : 400 ≤ cursor) :
    (selected (demo failed) cursor .analyze).map (fun v => (v.id, v.lane)) =
      [(2,1), (3,2)] := by
  simp [selected, demo, visible, started]

@[coder_level 1] def returned (xs : List Visit) (cursor : Nat) (site : Site) : List Visit :=
  (selected xs cursor site).filter fun v => v.phaseAt cursor == .returned

@[coder_level 0] def byFinish (v : Visit) : List Visit → List Visit
  | [] => [v]
  | x :: xs => if v.finish ≤ x.finish then v :: x :: xs else x :: byFinish v xs

@[coder_level 1] def analystOrder (xs : List Visit) (cursor : Nat) : List Nat :=
  let done := returned xs cursor .analyze
  (done.foldr byFinish []).map Visit.id

@[coder_level 1] def joinInputs (xs : List Visit) (cursor : Nat) : List Nat :=
  (selected xs cursor .join).flatMap Visit.parents

theorem reverse_finish (failed : Bool) :
    analystOrder (demo failed) 400 = [] ∧ analystOrder (demo failed) 1300 = [3] ∧
    analystOrder (demo failed) 2100 = [3,2] := by
  cases failed <;> decide

theorem join_input_order (failed : Bool) :
    joinInputs (demo failed) 2100 = [] ∧ joinInputs (demo failed) 2200 = [2,3] ∧
    joinInputs (demo failed) 2500 = (selected (demo failed) 2500 .analyze).map Visit.id ∧
    analystOrder (demo failed) 2500 = [3,2] := by
  cases failed <;> decide

@[coder_level 1] def countPhase (xs : List Visit) (cursor : Nat) (phase : Phase) : Nat :=
  (visible xs cursor).countP fun v => v.phaseAt cursor == phase

theorem returned_not_verified (failed : Bool) :
    (returned (demo failed) 3600 .write).map Visit.id = [5] ∧
    countPhase (demo failed) 3600 .verified = 0 ∧
    countPhase (demo failed) 4199 .running = 1 ∧
    countPhase (demo failed) 4199 .verified = 0 ∧
    countPhase (demo failed) 4199 .failed = 0 := by
  cases failed <;> decide

@[coder_level 1] theorem validation_outcome (failed : Bool) :
    countPhase (demo failed) 4200 .verified = (!failed).toNat ∧
    countPhase (demo failed) 4200 .failed = failed.toNat := by
  cases failed <;> decide

-- Only the fixture uses single-digit IDs. Keep the two orderings as lists
-- until encoding the observation for the independent headless comparison.
@[coder_level 0] def digits (ids : List Nat) : Nat := ids.foldl (fun n id => 10 * n + id) 0

@[coder_level 1] def row (failed : Bool) (cursor : Nat) : List Nat :=
  let xs := demo failed
  [failed.toNat, cursor, (visible xs cursor).length, (selected xs cursor .analyze).length,
   digits (analystOrder xs cursor), digits (joinInputs xs cursor),
   (returned xs cursor .write).length, countPhase xs cursor .verified,
   countPhase xs cursor .failed]

@[coder_level 0] structure Clock where
  live : Nat
  cursor : Nat

@[coder_level 1] def advance (c : Clock) (dt : Nat) (paused : Bool) : Clock :=
  ⟨c.live + dt, if paused then c.cursor else c.live + dt⟩

@[coder_level 1] theorem pause_view_only (failed : Bool) (c : Clock) (dt : Nat) :
    row failed (advance c dt true).cursor = row failed c.cursor ∧
    (advance c dt true).live = c.live + dt ∧
    (advance c dt true).live = (advance c dt false).live := by
  exact ⟨rfl, rfl, rfl⟩

-- A retry references a prior unsuccessful attempt, never a successful
-- dependency. The coordinator has no inputs for a join in this schedule.
@[coder_level 0] def interrupted : List Visit :=
  [⟨1, .read,    0, [],  0,    300, .returned⟩,
   ⟨2, .analyze, 1, [1], 400,  800, .denied⟩,
   ⟨3, .analyze, 2, [1], 400, 1300, .waiting⟩,
   ⟨4, .analyze, 1, [1], 1000, 1800, .cancelled⟩]

@[coder_level 1] def retry (p v : Visit) : Prop :=
  p.site = v.site ∧ p.lane = v.lane ∧ p.start < v.start ∧ p.finish ≤ v.start ∧
    (p.outcome = .failed ∨ p.outcome = .denied ∨ p.outcome = .cancelled)

@[coder_level 1] theorem retry_separate (p v : Visit) (h : retry p v) :
    p.outcome ≠ .returned ∧ p.outcome ≠ .verified ∧ p.finish ≤ v.start := by
  obtain ⟨_, _, _, done, outcome⟩ := h
  rcases outcome with e | e | e <;> simp [e, done]

theorem denied_retry : retry interrupted[1] interrupted[3] ∧ causal interrupted = true := by
  unfold retry
  decide

@[coder_level 1] theorem no_join (cursor : Nat) : selected interrupted cursor .join = [] := by
  simp [selected, interrupted, visible]

@[coder_level 1] def stopRow (t : Nat) : List Nat :=
  let n := countPhase interrupted t
  [2, t, (visible interrupted t).length, (selected interrupted t .analyze).length,
   if interrupted[3].start ≤ t then interrupted[1].id else 0,
   n .denied, n .waiting, n .cancelled, n .verified]

end Coder.Scope

def Coder.scopeReplay : List (List Nat) :=
  ([false, true].flatMap fun failed =>
    [0, 400, 1300, 2100, 2500, 3600, 4200].map (Scope.row failed)) ++
    [800, 999, 1000, 1300, 1800].map Scope.stopRow
