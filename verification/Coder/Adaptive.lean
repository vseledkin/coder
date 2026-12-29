import Coder.System.Levels
import Coder.CacheReplay
import Coder.SemanticMemory

/-! Online comparison, not an assertion that a summary is lossless. Pinned
facts are copied separately. Only certified spare growth may be removed.
A paid checkpoint replaces the old unpinned part, never the current delta. -/
namespace Coder.Adaptive
open ProviderCache

@[coder_level 0] inductive Mode | full | first | economic | hybrid deriving DecidableEq
@[coder_level 0] inductive Action | keep | reset | stop deriving DecidableEq

@[coder_level 0] structure Config where
  policy : CacheReplay.Policy
  cap : Nat
  summary : Nat
  overhead : Nat
  recovery : Nat
  horizon : Nat

@[coder_level 1] structure History where
  size : Nat
  pinned : Nat
  lastOutput : Nat
  measured : Bool

@[coder_level 0] structure Input where
  growth : Nat
  spare : Nat
  pin : Nat

@[coder_level 0] structure Row where
  now : Input
  output : Nat
  age : Nat
  measured : Bool

@[coder_level 1] def trim (m : Mode) (i : Input) :=
  if m = .first ∨ m = .hybrid then min i.spare (i.growth - i.pin) else 0

@[coder_level 1] def delta (m : Mode) (i : Input) := i.growth - trim m i

@[coder_level 1] theorem pinned_growth (m : Mode) (i : Input) (ok : i.pin ≤ i.growth) :
    i.pin ≤ delta m i ∧ delta m i ≤ i.growth := by
  unfold delta trim; split <;> omega

@[coder_level 0] def base (c : Config) (h : History) (a : Action) :=
  if a = .reset then h.pinned + c.summary else h.size

@[coder_level 1] def fits (c : Config) (h : History) (d : Nat) : Bool :=
  decide (h.pinned + c.summary < h.size ∧ h.size + c.overhead ≤ c.cap ∧
    h.pinned + c.summary + d ≤ c.cap ∧ c.recovery ≤ c.cap)

-- Forecast: the next demand repeats without extra growth. Prior output
-- proxies unknown output. A warm prior prefix is a scenario, not a promise.
@[coder_level 3] def forecast (c : Config) (h : History) (d : Nat) (a : Action) : List Request :=
  let s : CacheReplay.State := ⟨1,h.size⟩
  let n := base c h a + d
  let q : CacheReplay.Event := ⟨1,0,n,n,h.lastOutput,0,0⟩
  let future := List.replicate c.horizon q
  if a = .reset then
    let summary : CacheReplay.Event := ⟨1,0,h.size,h.size+c.overhead,c.summary,0,0⟩
    let recovery := if c.recovery = 0 then [] else
      [CacheReplay.request c.policy ⟨2,0⟩ ⟨2,0,0,c.recovery,0,0,0⟩]
    CacheReplay.checkpoint c.policy s summary future ++ recovery
  else CacheReplay.replay c.policy s future

@[coder_level 3] def wins (c : Config) (h : History) (d : Nat) :=
  h.measured && cheaper (forecast c h d .keep) (forecast c h d .reset)

@[coder_level 1] def guardAction (c : Config) (m : Mode) (h : History) (i : Input) (win : Bool) : Action :=
  let d := delta m i
  if i.pin > i.growth ∨ h.pinned > h.size then .stop
  else if (m = .economic ∨ m = .hybrid) ∧ fits c h d ∧
      (h.size + d > c.cap ∨ win) then .reset
  else if h.size + d ≤ c.cap then .keep else .stop

@[coder_level 3] def choose (c : Config) (m : Mode) (h : History) (i : Input) : Action :=
  guardAction c m h i (wins c h (delta m i))

@[coder_level 3] theorem voluntary (c : Config) (m : Mode) (h : History) (i : Input)
    (room : h.size + delta m i ≤ c.cap) (a : choose c m h i = .reset) :
    h.measured = true ∧ ∃ k r, total (forecast c h (delta m i) .keep) = some k ∧
      total (forecast c h (delta m i) .reset) = some r ∧ r < k := by
  simp [choose, guardAction, Nat.not_lt.mpr room, room, wins, cheaper_iff] at a
  split at a
  · contradiction
  · split at a
    · rename_i yes
      simpa using yes.2.2
    · contradiction

@[coder_level 3] theorem no_tie (c : Config) (m : Mode) (h : History) (i : Input)
    (room : h.size + delta m i ≤ c.cap)
    (tie : total (forecast c h (delta m i) .keep) = total (forecast c h (delta m i) .reset)) :
    choose c m h i ≠ .reset := by
  intro a
  obtain ⟨_,k,r,ek,er,lt⟩ := voluntary c m h i room a
  rw [ek,er] at tie
  injection tie
  omega

@[coder_level 1] theorem unknown (c : Config) (m : Mode) (h : History) (i : Input)
    (room : h.size + delta m i ≤ c.cap) (missing : h.measured = false) :
    choose c m h i ≠ .reset := by
  intro a
  exact Bool.noConfusion (missing.symm.trans (voluntary c m h i room a).1)

@[coder_level 1] theorem capacity (c : Config) (h : History) (i : Input)
    (valid : i.pin ≤ i.growth ∧ h.pinned ≤ h.size) (over : h.size + delta .hybrid i > c.cap) :
    choose c .hybrid h i = if fits c h (delta .hybrid i) then .reset else .stop := by
  simp [choose, guardAction, Nat.not_lt.mpr valid.1, Nat.not_lt.mpr valid.2, over, Nat.not_le.mpr over]

@[coder_level 1] def advance (c : Config) (m : Mode) (h : History) (r : Row) (a : Action) : History :=
  ⟨base c h a + delta m r.now, h.pinned + r.now.pin, r.output, r.measured⟩

theorem safe_guard (c : Config) (m : Mode) (h : History) (r : Row) (win : Bool)
    (go : guardAction c m h r.now win ≠ .stop) :
    let next := advance c m h r (guardAction c m h r.now win)
    h.pinned + r.now.pin ≤ next.size ∧ next.size ≤ c.cap := by
  simp only [guardAction,advance,base] at *
  split at go
  · contradiction
  · rename_i ok
    have pin := pinned_growth m r.now (by omega)
    simp only [ite_eq_right ok]
    split at go
    · rename_i yes
      simp only [ite_eq_left yes, ↓reduceIte]
      have bound := yes.2.1
      simp [fits] at bound
      omega
    · rename_i no
      split at go
      · rename_i room
        simp [no,room]; omega
      · contradiction

theorem safe_step (c : Config) (m : Mode) (h : History) (r : Row)
    (go : choose c m h r.now ≠ .stop) :
    let next := advance c m h r (choose c m h r.now)
    h.pinned + r.now.pin ≤ next.size ∧ next.size ≤ c.cap :=
  safe_guard c m h r _ go

-- The immutable journal is the input to every projection. Reachable keys
-- include pending obligations, objectives, constraints and their dependencies.
@[coder_level 1] def view (m : Mode) (a : Action) (j : SemanticMemory.Table) :=
  if m = .first ∨ m = .hybrid ∨ a = .reset then SemanticMemory.collect j else j

theorem evidence (m : Mode) (a : Action) (j : SemanticMemory.Table) (k : SemanticMemory.Key)
    (needed : SemanticMemory.Reach j k) : view m a j k = j k := by
  unfold view; split
  · exact SemanticMemory.preserved j k needed
  · rfl

@[coder_level 3] def run (c : Config) (m : Mode) (h : History) : List Row → List Action
  | [] => []
  | r::rs =>
    let a := choose c m h r.now
    a :: (if a = .stop then [] else run c m (advance c m h r a) rs)

@[coder_level 1] theorem causal (c : Config) (m : Mode) (h : History) (xs ys : List Row) :
    (run c m h (xs ++ ys)).take xs.length = run c m h xs := by
  induction xs generalizing h with
  | nil => simp [run]
  | cons x xs ih =>
    by_cases stop : choose c m h x.now = .stop <;> simp [run,stop,ih]

-- Project only the visible table; keep the authoritative journal intact.
@[coder_level 1] structure Snapshot where
  journal : SemanticMemory.Table
  visible : SemanticMemory.Table

@[coder_level 1] def install (m : Mode) (s : Snapshot) (a : Action) : Snapshot :=
  ⟨s.journal, view m a s.journal⟩

@[coder_level 1] theorem immutable (m : Mode) (s : Snapshot) (actions : List Action) :
    (actions.foldl (install m) s).journal = s.journal := by
  induction actions generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (install m s a)

-- Score only after choosing. Age is a completion-time proxy, so it is not
-- part of Input. Recovery is an independent, cold, input-only request.
@[coder_level 3] def settle (c : Config) (m : Mode) (h : History) (r : Row) (a : Action) :=
  let p := c.policy
  let n := (advance c m h r a).size
  let s : CacheReplay.State := ⟨1,h.size⟩
  let q : CacheReplay.Event := ⟨1,r.age,h.size,n,r.output,0,0⟩
  if a = .reset then
    let recovery := if c.recovery = 0 then [] else
      [CacheReplay.request p ⟨2,0⟩ ⟨2,0,0,c.recovery,0,0,0⟩]
    CacheReplay.checkpoint p s ⟨1,r.age,h.size,h.size+c.overhead,c.summary,0,0⟩ [q] ++ recovery
  else [CacheReplay.request p s q]

@[coder_level 3] def score (c : Config) (m : Mode) (h : History) : List Row → List Action → Option Nat
  | [], [] => some 0
  | r::rs, a::actions => do
    guard (r.now.pin ≤ r.now.growth ∧ h.pinned ≤ h.size)
    guard ((a = .keep ∧ h.size + delta m r.now ≤ c.cap) ∨
      (a = .reset ∧ fits c h (delta m r.now) ∧ (m = .economic ∨ m = .hybrid)))
    return (← total (settle c m h r a)) + (← score c m (advance c m h r a) rs actions)
  | _, _ => none

-- Enumerate only tiny fixtures in Lean; Rust merges equivalent states.
@[coder_level 0] def schedules : Nat → List (List Action)
  | 0 => [[]]
  | n+1 => (schedules n).flatMap fun xs => [.keep::xs, .reset::xs]

@[coder_level 3] def best (c : Config) (m : Mode) (h : History) (rows : List Row) :=
  ((schedules rows.length).filterMap (score c m h rows)).min?

@[coder_level 0] theorem lower_bound (c : Config) (m : Mode) (h : History) (rows : List Row)
    (actions : List Action) (k bill : Nat) (listed : actions ∈ schedules rows.length)
    (priced : score c m h rows actions = some bill) (opt : best c m h rows = some k) : k ≤ bill := by
  unfold best at opt
  exact (List.min?_eq_some_iff.mp opt).2 bill (List.mem_filterMap.mpr ⟨actions, listed, priced⟩)

@[coder_level 0] def testConfig : Config := ⟨⟨10,1,1,100,[2,1,2,4,1],[]⟩,100,2,0,0,5⟩
@[coder_level 0] def start : History := ⟨4,0,0,true⟩
@[coder_level 0] def rows : List Row := [⟨⟨2,1,1⟩,1,1,true⟩,⟨⟨1,1,0⟩,3,10,true⟩]
@[coder_level 0] def code : Action → Nat | .keep => 0 | .reset => 1 | .stop => 2

@[coder_level 3] def comparison (m : Mode) :=
  let actions := run testConfig m start rows
  (actions.map code) ++ [(score testConfig m start rows actions).getD 0,
    (best testConfig m start rows).getD 0]

@[coder_level 3] def boundaries :=
  let c := testConfig
  let input : Input := ⟨0,0,0⟩
  let unpriced := {start with measured := false}
  let tight := {c with cap := 4}
  [choose {c with horizon := 4} .economic start input,
   choose c .economic start input, choose c .economic unpriced input,
   choose tight .hybrid unpriced ⟨2,0,0⟩, choose tight .hybrid unpriced ⟨3,0,0⟩,
   choose c .hybrid start ⟨1,1,2⟩, choose {c with recovery := 2} .economic start input,
   choose {c with policy := {c.policy with base := []}} .economic start input].map code

@[coder_level 3] def receipt := boundaries :: [Mode.full,.first,.economic,.hybrid].map comparison

end Coder.Adaptive

@[coder_level 3] def Coder.adaptiveReplay := Coder.Adaptive.receipt
