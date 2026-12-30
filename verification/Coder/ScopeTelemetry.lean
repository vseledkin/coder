import Coder.System.Levels
/-! Scope v2 after decoding. ScopeAttach handles visit identity and LIFO;
only depth and elapsed microseconds matter here. Meter prices and plan flags
are not inputs to the count or sequencing checks. -/
namespace Coder.ScopeTelemetry

@[coder_level 0] structure Totals where
  calls : Nat
  input : Option Nat
  output : Option Nat
  cached : Option Nat
  written : Option Nat

-- Sum only the available evidence, without filling in missing measurements
-- in the snapshot. Natural addition cannot wrap at the wire's u64 limit.
@[coder_level 0] def Totals.knownSum (t : Totals) : Nat := t.cached.getD 0 + t.written.getD 0

def Totals.consistent (t : Totals) : Bool :=
  match t.input, t.output with
  | none, none => t.cached.isNone && t.written.isNone
  | some n, some _ => decide (t.knownSum ≤ n)
  | _, _ => false

theorem consistent_iff (t : Totals) : t.consistent = true ↔
    (t.input = none ∧ t.output = none ∧ t.cached = none ∧ t.written = none) ∨
    (∃ n m, t.input = some n ∧ t.output = some m ∧ t.knownSum ≤ n) := by
  cases hi : t.input <;> cases ho : t.output <;> simp [Totals.consistent, hi, ho]

theorem checked_sum (t : Totals) (n : Nat) (input : t.input = some n)
    (wire : n < 2^64) (ok : t.consistent = true) : t.knownSum ≤ n ∧ t.knownSum < 2^64 := by
  rw [consistent_iff] at ok
  simp [input] at ok
  exact ⟨ok.2, Nat.lt_of_le_of_lt ok.2 wire⟩

inductive Event where
  | enter (micros : Nat)
  | exit (micros : Nat)
  | totals (snapshot : Totals)
  | finish

structure State where
  depth : Nat := 0
  micros : Nat := 0
  latest : Option Totals := none
  ended : Bool := false

@[coder_level 0] def State.calls (s : State) : Nat := (s.latest.map Totals.calls).getD 0

def step (s : State) (e : Event) : Option State :=
  if s.ended then none else
  match e with
  | .enter us => if s.micros ≤ us ∧ s.depth < 2 then
                   some {s with micros := us, depth := s.depth + 1} else none
  | .exit us => if s.micros ≤ us ∧ 0 < s.depth then
                  some {s with micros := us, depth := s.depth - 1} else none
  | .totals t => if s.depth = 0 ∧ s.calls ≤ t.calls ∧ t.consistent then
                   some {s with latest := some t} else none
  | .finish => if s.depth = 0 then some {s with ended := true} else none

def advance (s : State) (e : Event) : State := (step s e).getD s

theorem rejected (s : State) (e : Event) (h : step s e = none) : advance s e = s := by
  simp [advance, h]

theorem after_end (s : State) (e : Event) (h : s.ended = true) : step s e = none := by
  simp [step, h]

theorem enter_iff (s r : State) (us : Nat) : step s (.enter us) = some r ↔
    s.ended = false ∧ s.micros ≤ us ∧ s.depth < 2 ∧
    {s with micros := us, depth := s.depth + 1} = r := by
  simp [step, and_assoc]

theorem exit_iff (s r : State) (us : Nat) : step s (.exit us) = some r ↔
    s.ended = false ∧ s.micros ≤ us ∧ 0 < s.depth ∧
    {s with micros := us, depth := s.depth - 1} = r := by
  simp [step, and_assoc]

theorem totals_iff (s r : State) (t : Totals) : step s (.totals t) = some r ↔
    s.ended = false ∧ s.depth = 0 ∧ s.calls ≤ t.calls ∧ t.consistent = true ∧
    {s with latest := some t} = r := by
  simp [step, and_assoc]

theorem end_iff (s r : State) : step s .finish = some r ↔
    s.ended = false ∧ s.depth = 0 ∧ {s with ended := true} = r := by
  simp [step]

-- Both snapshots are legal, even with zero calls. They remain distinguishable
-- after acceptance, including when input itself was measured as zero.
theorem measured_zero_ne_unknown (s : State) (live : s.ended = false) (idle : s.depth = 0)
    (n m : Nat) :
    let zero : Totals := ⟨s.calls, some n, some m, some 0, some 0⟩
    let missing : Totals := ⟨s.calls, some n, some m, none, none⟩
    (advance s (.totals zero)).latest = some zero ∧
    (advance s (.totals missing)).latest = some missing ∧
    advance s (.totals zero) ≠ advance s (.totals missing) := by
  simp [advance, step, live, idle, Totals.consistent, Totals.knownSum]

@[coder_invariant, coder_level 2] def Valid (s : State) : Prop :=
  s.depth ≤ 2 ∧ (s.ended = true → s.depth = 0) ∧
  ∀ t, s.latest = some t → t.consistent = true

@[coder_level 2] theorem preserves (s : State) (e : Event) (ok : Valid s) : Valid (advance s e) := by
  unfold advance step
  split
  · exact ok
  rename_i live
  split
  · split
    · next h => exact ⟨h.2, fun ended => False.elim (live ended), ok.2.2⟩
    · exact ok
  · split
    · exact ⟨Nat.le_trans (Nat.sub_le _ _) ok.1, fun ended => False.elim (live ended), ok.2.2⟩
    · exact ok
  · split
    · next h => exact ⟨ok.1, ok.2.1, by simp [h.2.2]⟩
    · exact ok
  · split
    · next idle => exact ⟨ok.1, fun _ => idle, ok.2.2⟩
    · exact ok

@[coder_level 2] theorem stream_invariant (events : List Event) : Valid (events.foldl advance {}) := by
  have run (s : State) (ok : Valid s) : Valid (events.foldl advance s) := by
    induction events generalizing s with
    | nil => exact ok
    | cons e es ih => exact ih _ (preserves s e ok)
  exact run {} (by simp [Valid])

-- Across any suffix, including rejected events, neither clock nor call count resets.
@[coder_level 2] theorem monotone (s : State) (events : List Event) :
    s.micros ≤ (events.foldl advance s).micros ∧ s.calls ≤ (events.foldl advance s).calls := by
  induction events generalizing s with
  | nil => simp
  | cons e es ih =>
    have one : s.micros ≤ (advance s e).micros ∧ s.calls ≤ (advance s e).calls := by
      unfold advance step
      split
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      split <;> split <;> simp_all [State.calls]
    exact ⟨Nat.le_trans one.1 (ih (advance s e)).1, Nat.le_trans one.2 (ih (advance s e)).2⟩

@[coder_level 0] def events : List Event :=
  [.totals ⟨0, none, none, none, none⟩, .enter 100,
   .totals ⟨1, some 40, some 2, some 8, some 0⟩, .enter 99, .enter 103, .exit 105, .exit 110,
   .totals ⟨1, some 40, some 2, some 0, some 0⟩,
   .totals ⟨2, some 40, some 2, some 30, some 11⟩,
   .totals ⟨0, none, none, none, none⟩, .totals ⟨2, none, none, some 0, none⟩,
   .totals ⟨2, some 40, none, none, none⟩, .totals ⟨2, some 40, some 2, some 8, some 0⟩,
   .enter 109, .enter 110, .finish, .exit 120, .totals ⟨3, some 40, some 2, none, none⟩,
   .finish, .enter 121, .totals ⟨3, some 40, some 2, some 8, some 0⟩]

@[coder_level 2] def rows (s : State) (ordinal : Nat) : List Event → List (List Nat)
  | [] => []
  | e :: es =>
    let result := step s e
    [ordinal, result.isSome.toNat] :: rows (result.getD s) (ordinal + 1) es

end Coder.ScopeTelemetry

@[coder_level 2] def Coder.scopeTelemetry : List (List Nat) := ScopeTelemetry.rows {} 1 ScopeTelemetry.events

@[coder_level 2] theorem Coder.ScopeTelemetry.trace_checked : Coder.scopeTelemetry =
    [[1,1],[2,1],[3,0],[4,0],[5,1],[6,1],[7,1],[8,1],[9,0],[10,0],[11,0],
     [12,0],[13,1],[14,0],[15,1],[16,0],[17,1],[18,1],[19,1],[20,0],[21,0]] := by
  decide
