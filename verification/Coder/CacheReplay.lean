import Coder.System.Levels
import Coder.ProviderCache

/-! Offline last-prefix simulator. State and hit counts are counterfactual;
recorded counters must instead go directly to ProviderCache.charge. Amounts
are integer nanodollars. TTL is exclusive; a different scope starts cold. -/
namespace Coder.CacheReplay
open ProviderCache

@[coder_level 1] structure Policy where
  ttl : Nat
  minimum : Nat
  block : Nat
  threshold : Nat
  base : List Int
  long : List Int

@[coder_level 1] structure State where
  scope : Nat
  reusable : Nat

@[coder_level 1] structure Event where
  scope : Nat
  age : Nat
  shared : Nat
  input : Nat
  output : Nat
  writes : Nat := 0
  extended : Nat := 0

@[coder_level 1] def reads (p : Policy) (s : State) (e : Event) : Nat :=
  eligible (s.scope == e.scope) (e.age < p.ttl) p.minimum p.block
    (min s.reusable (min e.shared (e.input - e.writes)))

@[coder_level 1] def request (p : Policy) (s : State) (e : Event) : Request :=
  ⟨e.input, some (reads p s e), e.writes, e.extended, e.output,
   if e.input > p.threshold then p.long else p.base⟩

@[coder_level 1] def advance (e : Event) : State := ⟨e.scope,e.input⟩

def replay (p : Policy) (s : State) : List Event → List Request
  | [] => []
  | e :: rest => request p s e :: replay p (advance e) rest

@[coder_level 1] theorem read_bound (p : Policy) (s : State) (e : Event) :
    reads p s e ≤ s.reusable ∧ reads p s e ≤ e.shared ∧ reads p s e ≤ e.input - e.writes := by
  unfold reads
  have h := eligibility_bound (s.scope == e.scope) (decide (e.age < p.ttl)) p.minimum p.block
    (min s.reusable (min e.shared (e.input-e.writes)))
  omega

@[coder_level 1] theorem valid_split (p : Policy) (s : State) (e : Event)
    (w : e.writes ≤ e.input) (x : e.extended ≤ e.writes) :
    Pricing.Valid ⟨e.input, reads p s e, e.writes, e.extended⟩ := by
  have h := read_bound p s e
  simp only [Pricing.Valid]; omega

@[coder_level 1] theorem expired (p : Policy) (s : State) (e : Event)
    (h : s.scope ≠ e.scope ∨ p.ttl ≤ e.age) : reads p s e = 0 := by
  apply cold
  rcases h with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl (by simp [Nat.not_lt.mpr h]))

theorem composition (p : Policy) (s : State) (a b : List Event) :
    replay p s (a ++ b) = replay p s a ++ replay p (a.foldl (fun _ e => advance e) s) b := by
  induction a generalizing s with
  | nil => rfl
  | cons e es ih => simp [replay, ih]

-- The summary is a paid request. Its response is not a cached prompt.
-- The first post-checkpoint request is cold, even with the same route.
def checkpoint (p : Policy) (s : State) (summary : Event) (after : List Event) :=
  request p s summary :: replay p ⟨summary.scope,0⟩ after

@[coder_level 1] theorem first_cold (p : Policy) (scope : Nat) (e : Event) : reads p ⟨scope,0⟩ e = 0 :=
  Nat.eq_zero_of_le_zero (read_bound p ⟨scope,0⟩ e).1

@[coder_level 3] theorem break_even (p : Policy) (s : State) (before after : List Event) (summary : Event)
    (keep setup tail : Nat) (a : total (replay p s before) = some keep)
    (b : charge (request p s summary) = some setup)
    (c : total (replay p ⟨summary.scope,0⟩ after) = some tail) :
    cheaper (replay p s before) (checkpoint p s summary after) = true ↔ setup + tail < keep := by
  have cost := total_append [request p s summary] (replay p ⟨summary.scope,0⟩ after)
  rw [c] at cost
  have one : total [request p s summary] = some setup := by simp [total, List.mapM_cons, b]
  rw [one] at cost
  simp [cheaper, checkpoint, a, show total (request p s summary :: replay p ⟨summary.scope,0⟩ after) = some (setup + tail) from cost, rewrite]

-- If each future request saves d at its own cache split/tier, wins occur
-- precisely beyond the setup charge. No constant hit ratio is assumed.
@[coder_level 1] theorem amortized (base compact : List Request) (q : Request) (b c setup n d : Nat)
    (h : total base = some b) (k : total compact = some c) (g : charge q = some setup)
    (gap : b = c + n*d) : cheaper base (q :: compact) = true ↔ setup < n*d := by
  have cost := total_append [q] compact
  have one : total [q] = some setup := by simp [total, List.mapM_cons, g]
  rw [one,k] at cost
  simp only [cheaper, h, show total (q::compact) = some (setup+c) from cost, rewrite, decide_eq_true_eq]
  omega

-- Token sizes and rates are synthetic, independent of user journals.
-- Keep losses signed: the first cold request may be more expensive than
-- keeping history. Each pair may have different tariffs and output lengths.
@[coder_level 1] def margins : List (Request × Request) → Option Int
  | [] => some 0
  | (a,b)::xs => do
    let x ← charge a
    let y ← charge b
    return (x : Int) - y + (← margins xs)

@[coder_level 1] theorem margins_total (xs : List (Request × Request)) :
    margins xs = (do return (↑(← total (xs.map Prod.fst)) : Int) - ↑(← total (xs.map Prod.snd)) : Option Int) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    have cons (q : Request) (qs : List Request) : total (q::qs) =
        (do return (← charge q) + (← total qs) : Option Nat) := by
      have h := total_append [q] qs
      cases e : charge q <;> simp [total,List.mapM_cons,e] at h ⊢ <;>
        cases qs.mapM charge <;> simp
    simp only [margins, ih, List.map_cons, cons]
    cases charge a <;> cases charge b <;> cases total (xs.map Prod.fst) <;>
      cases total (xs.map Prod.snd) <;> simp <;> omega

-- Extra requests (summary, retries, retrieval) have their own cache state
-- and tariff embedded in their priced requests. Totals are additive AFTER
-- replay. This does not permit reordering events before cache simulation.
@[coder_level 1] theorem net_gain (pairs : List (Request × Request)) (extra : List Request) :
    cheaper (pairs.map Prod.fst) (extra ++ pairs.map Prod.snd) = true ↔
      ∃ gain fee, margins pairs = some gain ∧ total extra = some fee ∧ (fee : Int) < gain := by
  rw [margins_total, cheaper, total_append]
  cases total (pairs.map Prod.fst) <;> cases total (pairs.map Prod.snd) <;>
    cases total extra <;> simp [rewrite] <;> omega

-- Four future calls exactly repay the summary. Only the fifth wins.
@[coder_level 3] def boundary (n : Nat) :=
  let p : Policy := ⟨60,1,1,100,[2,1,2,4,1],[]⟩
  let s : State := ⟨1,4⟩
  let keep := replay p s (List.replicate n ⟨1,1,4,4,0,0,0⟩)
  let reset := checkpoint p s ⟨1,0,4,4,2,0,0⟩ (List.replicate n ⟨1,1,2,2,0,0,0⟩)
  [(total keep).getD 0, (total reset).getD 0, (cheaper keep reset).toNat]

@[coder_level 3] theorem tie_then_win : boundary 4 = [16,16,0] ∧ boundary 5 = [20,18,1] := by decide
@[coder_level 1] def fixture : Policy := ⟨60,128,128,512,[10,1,12,20,40],[20,2,24,40,60]⟩
@[coder_level 1] def sample : List Event := [⟨1,0,0,256,10,0,0⟩, ⟨1,1,256,384,5,0,0⟩,
  ⟨1,1,127,384,5,100,20⟩, ⟨1,60,384,512,5,0,0⟩, ⟨2,1,512,640,5,0,0⟩,
  ⟨2,1,640,640,5,0,0⟩]

@[coder_level 3] def receipt :=
  let xs := replay fixture ⟨0,0⟩ sample
  let old : State := ⟨1,256⟩
  let keep := replay fixture old [⟨1,1,256,384,5,0,0⟩,⟨1,1,384,512,5,0,0⟩]
  let reset := checkpoint fixture old ⟨1,0,256,256,32,0,0⟩
    [⟨1,1,0,160,5,0,0⟩,⟨1,1,160,288,5,0,0⟩]
  [xs.map fun q => q.reads.getD 0, xs.map fun q => (charge q).getD 0,
   [(total keep).getD 0,(total reset).getD 0,(cheaper keep reset).toNat], boundary 4, boundary 5]
end Coder.CacheReplay

@[coder_level 3] def Coder.checkpointReplay := Coder.CacheReplay.receipt
