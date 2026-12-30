import Coder.System.Levels
import Coder.Adaptive

/-! Estimate the capped residual life of a task before dispatch. Current
request demand is certain. One explicit pseudo-observation stabilizes sparse
ages. No floating-point probabilities, no rounding the expected horizon. -/
namespace Coder.Continuation
open Adaptive ProviderCache

@[coder_level 1] structure Cohort where
  completed : List Nat
  age : Nat -- already observed usage events in the current task

-- A boundary closes the preceding task. A failed or interrupted attempt
-- is censored, not a sample of zero remaining work.
@[coder_level 1] def boundary (s : Cohort) (success : Bool) : Cohort :=
  ⟨if success && s.age > 0 then s.age :: s.completed else s.completed, 0⟩

@[coder_level 1] def observe (s : Cohort) : Cohort := {s with age := s.age + 1}

@[coder_level 1] theorem excludes_current (s : Cohort) : (observe s).completed = s.completed := rfl

@[coder_level 1] theorem censored (s : Cohort) : boundary s false = ⟨s.completed,0⟩ := by simp [boundary]

-- Future calls only. Task lengths equal to age do not reach this decision.
@[coder_level 1] def tails (s : Cohort) (prior : Nat) :=
  (prior - 1) :: ((s.completed.filter (fun n => n > s.age)).map (fun n => n - s.age - 1))

@[coder_level 0] def survivors (xs : List Nat) (k : Nat) := (xs.filter (fun n => k ≤ n)).length

@[coder_level 0] def mass (xs : List Nat) (cap : Nat) := (xs.map (fun n => min n cap)).sum

@[coder_level 0] theorem increment (xs : List Nat) (k : Nat) :
    mass xs (k+1) = mass xs k + survivors xs (k+1) := by
  induction xs with
  | nil => simp [mass,survivors]
  | cons x xs ih =>
    unfold mass survivors at *
    by_cases ge : k+1 ≤ x <;> simp [List.filter,ge] <;> omega

@[coder_level 0] theorem tail_sum (xs : List Nat) (cap : Nat) :
    mass xs cap = ((List.range cap).map fun k => survivors xs (k+1)).sum := by
  induction cap with
  | zero => induction xs <;> simp_all [mass]
  | succ k ih => rw [increment, ih, List.range_succ]; simp

@[coder_level 0] theorem bounded (xs : List Nat) (cap : Nat) : mass xs cap ≤ xs.length * cap := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    unfold mass at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

-- Sum of per-sample charges, before division by the common sample count.
-- The immediate request list includes generation and recovery exactly once.
@[coder_level 1] def weighted (now : List Request) (later : Request) (xs : List Nat) (cap : Nat) : Option Nat := do
  let first ← total now
  let future ← if mass xs cap = 0 then some 0 else charge later
  return xs.length * first + mass xs cap * future

@[coder_level 0] theorem expected (now : List Request) (later : Request) (xs : List Nat) (cap a b : Nat)
    (ha : total now = some a) (hb : charge later = some b) :
    weighted now later xs cap = some (xs.length * a +
      ((List.range cap).map fun k => survivors xs (k+1)).sum * b) := by
  rw [← tail_sum]; by_cases zero : mass xs cap = 0 <;> simp [weighted,ha,hb,zero]

@[coder_level 1] theorem no_future (now : List Request) (later : Request) (xs : List Nat) (cap : Nat)
    (zero : mass xs cap = 0) :
    weighted now later xs cap = (total now).map (xs.length * ·) := by
  cases h : total now <;> simp [weighted,h,zero]

@[coder_level 3] def price (c : Config) (h : History) (d : Nat) (a : Action) (xs : List Nat) :=
  let n := base c h a + d
  let repeatCall := CacheReplay.request c.policy ⟨1,n⟩ ⟨1,0,n,n,h.lastOutput,0,0⟩
  weighted (forecast {c with horizon := 1} h d a) repeatCall xs (c.horizon - 1)

@[coder_level 3] def pick (c : Config) (m : Mode) (h : History) (i : Input) (xs : List Nat) :=
  let quote := fun a => price c h (delta m i) a xs
  guardAction c m h i (h.measured && rewrite (quote .keep) (quote .reset))

@[coder_level 1] theorem strict_reset (c : Config) (m : Mode) (h : History) (i : Input) (xs : List Nat)
    (room : h.size + delta m i ≤ c.cap) (yes : pick c m h i xs = .reset) :
    h.measured = true ∧ ∃ k r, price c h (delta m i) .keep xs = some k ∧
      price c h (delta m i) .reset xs = some r ∧ r < k := by
  simp [pick,guardAction,room,Nat.not_lt.mpr room,strict] at yes
  split at yes
  · contradiction
  · split at yes
    · rename_i ok
      simpa using ok.2.2
    · contradiction

theorem safe (c : Config) (m : Mode) (h : History) (r : Row) (xs : List Nat)
    (go : pick c m h r.now xs ≠ .stop) :
    let next := advance c m h r (pick c m h r.now xs)
    h.pinned + r.now.pin ≤ next.size ∧ next.size ≤ c.cap := safe_guard c m h r _ go

@[coder_level 1] inductive Event where
  | usage (r : Row)
  | result (success : Bool)

@[coder_level 3] def runOnline (c : Config) (m : Mode) (prior : Nat) (s : Cohort) (h : History) : List Event → List Action
  | [] => []
  | .result ok :: rest => runOnline c m prior (boundary s ok) h rest
  | .usage r :: rest =>
    let a := pick c m h r.now (tails s prior)
    a :: (if a = .stop then [] else runOnline c m prior (observe s) (advance c m h r a) rest)

theorem causal (c : Config) (m : Mode) (prior : Nat) (s : Cohort) (h : History) (xs ys : List Event) :
    runOnline c m prior s h xs <+: runOnline c m prior s h (xs ++ ys) := by
  induction xs generalizing s h with
  | nil => simp [runOnline]
  | cons x xs ih =>
    cases x with
    | result ok => exact ih _ _
    | usage r =>
      by_cases stop : pick c m h r.now (tails s prior) = .stop
      · simp [runOnline,stop]
      · simp only [List.cons_append,runOnline,stop,↓reduceIte]
        exact List.cons_prefix_cons.mpr ⟨rfl,ih _ _⟩

-- Cross-multiply instead of rounding the mean. The current demand is
-- certain; only the repeated demand is weighted by the survival curve.
@[coder_level 0] theorem break_even (keep reset : List Request) (k r : Request) (xs : List Nat)
    (cap a b x y : Nat) (ha : total keep = some a) (hb : total reset = some b)
    (hx : charge k = some x) (hy : charge r = some y) :
    rewrite (weighted keep k xs cap) (weighted reset r xs cap) = true ↔
      xs.length * b + mass xs cap * y < xs.length * a + mass xs cap * x := by
  rw [expected keep k xs cap a x ha hx, expected reset r xs cap b y hb hy, ← tail_sum]
  simp [rewrite]

@[coder_level 3] def witness (c : Config) (s : Cohort) (prior : Nat) :=
  let xs := tails s prior
  let i : Input := ⟨0,0,0⟩
  [xs.length, mass xs (c.horizon - 1), (price c start 0 .keep xs).getD 0,
    (price c start 0 .reset xs).getD 0, code (pick c .economic start i xs)]

@[coder_level 3] def receipt :=
  let s : Cohort := ⟨[1,2,3,12],2⟩
  let live := observe s
  [witness testConfig s 4, witness testConfig live 4,
   witness testConfig (boundary live true) 4, witness testConfig (boundary live false) 4,
   witness {testConfig with recovery := 1} live 4,
   witness testConfig ⟨[],0⟩ 4, witness {testConfig with horizon := 1} s 4]

end Coder.Continuation

@[coder_level 3] def Coder.continuationReplay := Coder.Continuation.receipt
