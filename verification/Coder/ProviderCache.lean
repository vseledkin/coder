import Coder.System.Levels
import Coder.CachePricing

/-! Provider cache economics. Common prefix is an eligibility bound, not a
promise about routing, eviction, tokenization or provider-specific TTLs. -/
namespace Coder.ProviderCache

-- Think of each Nat as a token in the complete provider-visible request.
@[coder_level 0] def common : List Nat → List Nat → Nat
  | x :: xs, y :: ys => if x = y then common xs ys + 1 else 0
  | _, _ => 0

@[coder_level 0] theorem prepend (p xs ys : List Nat) :
    common (p ++ xs) (p ++ ys) = p.length + common xs ys := by
  induction p with
  | nil => simp
  | cons a p ih => simp [common, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

@[coder_level 0] theorem append_only (p xs : List Nat) : common p (p ++ xs) = p.length := by
  simpa [common] using prepend p [] xs

@[coder_level 0] theorem first_change (p xs ys : List Nat) (x y : Nat) (h : x ≠ y) :
    common (p ++ x :: xs) (p ++ y :: ys) = p.length := by simp [prepend, common, h]

@[coder_level 1] def eligible (sameScope live : Bool) (minimum block prefixLen : Nat) : Nat :=
  if sameScope && live && minimum ≤ prefixLen then prefixLen / block * block else 0

@[coder_level 0] theorem eligibility_bound (scope live : Bool) (m b n : Nat) : eligible scope live m b n ≤ n := by
  unfold eligible; split
  · exact Nat.div_mul_le_self n b
  · exact Nat.zero_le _

@[coder_level 1] theorem cold (scope live : Bool) (m b n : Nat)
    (h : scope = false ∨ live = false ∨ n < m ∨ b = 0) : eligible scope live m b n = 0 := by
  rcases h with h | h | h | h
  · simp [eligible, h]
  · simp [eligible, h]
  · simp [eligible, Nat.not_le.mpr h]
  · simp [eligible, h]

-- Rates are nonnegative integer units. Pricing.estimate applies the caller's
-- selected tier, including disjoint short/extended writes and output.
@[coder_level 0] def quote (input hits written extended output : Nat) (rates : List Int) :=
  Pricing.estimate (some ⟨input,hits,written,extended⟩) output rates

@[coder_level 0] def bill (n h plain read : Nat) := (n - h) * plain + h * read

@[coder_level 0] theorem pricing_agrees (n h plain read : Nat) (valid : h ≤ n) :
    quote n h 0 0 0 [plain,read,0,0,0] = some (bill n h plain read) := by
  have ok : Pricing.Valid ⟨n,h,0,0⟩ := by simp [Pricing.Valid, valid]
  simp [quote, Pricing.estimate, Pricing.valid_split _ ok, Pricing.approved, guard, bill]

-- The closed form is algebra, not a price for an invalid split. Derive
-- the discount identity from the kernel and only then specialize to bill.
@[coder_level 0] theorem quote_balance (n h plain read : Nat) (valid : h ≤ n) (discount : read ≤ plain) :
    (quote n h 0 0 0 [plain,read,0,0,0]).map (· + h * (plain - read)) = some (n * plain) := by
  have ok : Pricing.Valid ⟨n,h,0,0⟩ := by simp [Pricing.Valid, valid]
  simp [quote, Pricing.estimate, Pricing.valid_split _ ok, Pricing.approved, guard]
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le discount, ← Nat.add_mul,
      Nat.sub_add_cancel valid]

@[coder_level 0] theorem balance (n h plain read : Nat) (valid : h ≤ n) (discount : read ≤ plain) :
    bill n h plain read + h * (plain - read) = n * plain := by
  simpa only [pricing_agrees n h plain read valid, Option.map_some, Option.some.injEq] using
    quote_balance n h plain read valid discount

-- Fixed tier, projected input shorter by d, projected cache reads reduced by l.
-- Extra cost includes any additional output, writes or downstream recovery.
@[coder_level 0] theorem break_even (n h d l plain read extra : Nat)
    (a : h ≤ n) (b : h - l ≤ n - d) (c : l ≤ h) (e : d ≤ n) (r : read ≤ plain) :
    bill (n-d) (h-l) plain read + extra < bill n h plain read ↔
      l * (plain-read) + extra < d * plain := by
  have old := balance n h plain read a r
  have new := balance (n-d) (h-l) plain read b r
  have left : (n-d)*plain + d*plain = n*plain := by rw [← Nat.add_mul, Nat.sub_add_cancel e]
  have right : (h-l)*(plain-read) + l*(plain-read) = h*(plain-read) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel c]
  omega

-- A conservative one-step scenario: assume all prior hits are lost. This
-- dominates any partial loss at the same tier. Ties preserve the prefix.
@[coder_level 0] theorem worst_case (n h d plain read hits : Nat) (valid : hits ≤ n-d)
    (discount : read ≤ plain) (win : bill (n-d) 0 plain read < bill n h plain read) :
    bill (n-d) hits plain read < bill n h plain read := by
  have eq := balance (n-d) hits plain read valid discount
  have zero : bill (n-d) 0 plain read = (n-d) * plain := by simp [bill]
  rw [zero] at win
  omega

-- Unknown forecast is not a zero-dollar quote.
@[coder_level 1] def rewrite (keep change : Option Nat) : Bool := match keep, change with
  | some k, some c => decide (c < k)
  | _, _ => false

@[coder_level 1] theorem strict (a b : Option Nat) : rewrite a b = true ↔
    ∃ keep change, a = some keep ∧ b = some change ∧ change < keep := by
  cases a <;> cases b <;> simp [rewrite]

@[coder_level 0] theorem shorter_costs_more :
    quote 10000 9000 0 0 0 [10,1,0,0,0] = some 19000 ∧
    quote 5000 0 0 0 0 [10,1,0,0,0] = some 50000 ∧
    quote 10000 9000 1000 200 50 [10,1,12,20,40] = some 24600 := by decide


-- Conformance scenarios: lose, win, tie, unknown rates, an explicit write,
-- and a price tier reduction. Rates supplied separately for each request.
@[coder_level 1] def compare (n h w after : Nat) (rates next : List Int) :=
  if w > 0 then false else rewrite (quote n h 0 0 0 rates) (quote after 0 0 0 0 next)

@[coder_level 1] def casesObserved : List Nat :=
  let rates := [10,1,0,0,0]
  [compare 10000 9000 0 5000 rates rates,
   compare 10000 9000 0 1800 rates rates,
   compare 10000 9000 0 1900 rates rates,
   compare 10000 9000 0 500 [] [],
   compare 10000 9000 100 500 rates rates,
   compare 10000 9000 0 5000 rates [3,1,0,0,0]].map Bool.toNat

@[coder_level 1] theorem decisions : casesObserved = [0,1,0,0,0,1] := by decide
end Coder.ProviderCache

@[coder_level 1] def Coder.cacheChoices := Coder.ProviderCache.casesObserved

namespace Coder.ProviderCache

-- One complete provider request. No implicit hit rate or price defaults.
-- The adapter selects the tier for *this request*; retries and summaries
-- are separate requests, not adjustments to the main prompt's hit count.
@[coder_level 0] structure Request where
  input : Nat
  reads : Option Nat
  writes : Nat
  extended : Nat
  output : Nat
  rates : List Int

@[coder_level 1] def charge (q : Request) : Option Nat := do
  quote q.input (← q.reads) q.writes q.extended q.output q.rates

@[coder_level 1] def total (requests : List Request) := (requests.mapM charge).map List.sum

def cheaper (baseline candidate : List Request) := rewrite (total baseline) (total candidate)

@[coder_level 0] theorem total_append (xs ys : List Request) :
    total (xs ++ ys) = (do return (← total xs) + (← total ys) : Option Nat) := by
  induction xs with
  | nil => simp [total]
  | cons q xs ih =>
    unfold total at *
    simp only [List.cons_append, List.mapM_cons]
    cases h : charge q <;> cases a : xs.mapM charge <;> cases b : ys.mapM charge <;>
      cases c : (xs ++ ys).mapM charge <;> simp_all [Nat.add_assoc]

@[coder_level 1] theorem missing_reads (a b : List Request) (q : Request) (missing : q.reads = none) :
    total (a ++ q :: b) = none := by
  rw [total_append]
  cases total a <;> simp [total, List.mapM_cons, charge, missing]

@[coder_level 1] theorem cheaper_iff (base candidate : List Request) :
    cheaper base candidate = true ↔ ∃ x y, total base = some x ∧ total candidate = some y ∧ y < x :=
  strict _ _

-- The full model is always enabled. Measured zero is a cold observation,
-- not a disabled cache. Admission is only for a proven price improvement.
@[coder_level 1] def forecast (n : Nat) (h : Option Nat) (writes after : Nat) (rates next : List Int) : Bool :=
  match h with
  | none => false
  | some hits => after ≤ n && compare n hits writes after rates next

@[coder_level 1] theorem unknown_not_cold :
    forecast 10000 none 0 9500 [10,1,0,0,0] [10,1,0,0,0] = false ∧
    forecast 10000 (some 0) 0 9500 [10,1,0,0,0] [10,1,0,0,0] = true := by decide

-- Wire fixture: identical shape, repeated short file, different observed reads.
-- Exact tail size is immaterial: a reduction below 8100 cannot repay the
-- discount on 9000 reads at 10 vs 1. No price rounding is needed here.
@[coder_level 0] theorem warm_guard (n d : Nat) (big : 9000 ≤ n) (small : d ≤ 8100) :
    ¬ bill (n-d) 0 10 1 < bill n 9000 10 1 := by
  have eq := break_even n 9000 d 9000 10 1 0 big (by omega) (by decide) (by omega) (by decide)
  simp only [Nat.sub_self, Nat.add_zero] at eq
  omega

-- Only use the algebraic comparisons as price tests after validating both
-- splits. Extra is a supplied charge in the same units, not a token count.
@[coder_level 1] theorem quote_break_even (n h d l plain read extra : Nat)
    (a : h ≤ n) (b : h - l ≤ n - d) (c : l ≤ h) (e : d ≤ n) (r : read ≤ plain) :
    rewrite (quote n h 0 0 0 [plain,read,0,0,0])
      ((quote (n-d) (h-l) 0 0 0 [plain,read,0,0,0]).map (· + extra)) = true ↔
      l * (plain-read) + extra < d * plain := by
  rw [pricing_agrees _ _ _ _ a, pricing_agrees _ _ _ _ b]
  simpa [rewrite] using break_even n h d l plain read extra a b c e r

@[coder_level 1] theorem quote_worst_case (n h d plain read hits : Nat)
    (old : h ≤ n) (removed : d ≤ n) (valid : hits ≤ n-d) (discount : read ≤ plain)
    (win : forecast n (some h) 0 (n-d) [plain,read,0,0,0] [plain,read,0,0,0] = true) :
    d + (n-d) = n ∧ rewrite (quote n h 0 0 0 [plain,read,0,0,0])
      (quote (n-d) hits 0 0 0 [plain,read,0,0,0]) = true := by
  refine ⟨by omega, ?_⟩
  simp [forecast,compare,pricing_agrees _ _ _ _ old,pricing_agrees _ _ _ _ (Nat.zero_le (n-d)),
    rewrite] at win
  rw [pricing_agrees _ _ _ _ old, pricing_agrees _ _ _ _ valid]
  simpa [rewrite] using worst_case n h d plain read hits valid discount win

@[coder_level 1] theorem keep_warm (n d : Nat) (big : 9000 ≤ n) (small : d ≤ 8100) :
    forecast n (some 9000) 0 (n-d) [10,1,0,0,0] [10,1,0,0,0] = false := by
  have was := pricing_agrees n 9000 10 1 big
  have now := pricing_agrees (n-d) 0 10 1 (Nat.zero_le _)
  change quote n 9000 0 0 0 [10,1,0,0,0] = some (bill n 9000 10 1) at was
  change quote (n-d) 0 0 0 0 [10,1,0,0,0] = some (bill (n-d) 0 10 1) at now
  simp [forecast,compare,was,now,rewrite,warm_guard n d big small]

@[coder_level 1] def wire := [some 9000,some 0,none].map fun h =>
  let replace := forecast 10000 h 0 9300 [10,1,0,0,0] [10,1,0,0,0]
  [(!replace).toNat, replace.toNat, (h.isSome && !replace).toNat]
end Coder.ProviderCache

@[coder_level 1] def Coder.cacheWire := Coder.ProviderCache.wire

namespace Coder.ProviderCache
-- Hold the input split and tier fixed and pay for every generated token.
@[coder_level 0] theorem output_delta (n h w e out extra p r s t o : Nat)
    (valid : Pricing.Valid ⟨n,h,w,e⟩) :
    quote n h w e (out+extra) [p,r,s,t,o] =
      (quote n h w e out [p,r,s,t,o]).map (· + extra*o) := by
  simp [quote, Pricing.estimate, Pricing.valid_split _ valid, Pricing.approved, guard,
    Nat.add_mul, Nat.add_assoc]

-- Flat tariffs are a special case, not an exception to cache accounting.
@[coder_level 0] def flat (tokens hits rate : Nat) :=
  quote tokens hits 0 0 0 (List.replicate 5 (Int.ofNat rate))

@[coder_level 0] theorem flat_agrees (n h rate : Nat) (ok : h ≤ n) : flat n h rate = some (n * rate) := by
  simpa [flat, quote] using Pricing.flat_rate ⟨n,h,0,0⟩ 0 rate (by simp [Pricing.Valid, ok])

/-- The billing meter uses a zero-read estimate when telemetry is absent.
Keep the original request for cache decisions: `charge` still needs evidence. -/
@[coder_level 1] def meter (q : Request) :=
  quote q.input (q.reads.getD 0) q.writes q.extended q.output q.rates

@[coder_level 1] theorem measured_meter (q : Request) (measured : q.reads.isSome = true) :
    meter q = charge q := by
  cases h : q.reads <;> simp_all [charge,meter]

@[coder_level 1] theorem unmeasured_meter (q : Request) (absent : q.reads = none) :
    charge q = none ∧ meter q = charge {q with reads := some 0} := by
  simp [charge,meter,absent]

/-- Even with separate write durations, only the unassigned (non-write)
input can move between plain and read. No estimate of the hit rate needed. -/
@[coder_level 0] theorem equal_reads (n h w e out p s t o : Nat)
    (valid : Pricing.Valid ⟨n,h,w,e⟩) :
    quote n h w e out [p,p,s,t,o] = quote n 0 w e out [p,p,s,t,o] := by
  have zero : Pricing.Valid ⟨n,0,w,e⟩ := by simp only [Pricing.Valid] at *; omega
  simp [quote, Pricing.estimate, Pricing.valid_split _ valid, Pricing.valid_split _ zero,
    Pricing.approved, guard]
  rw [← Nat.add_assoc, ← Nat.add_mul, show n - h - w + h = n - w by simp only [Pricing.Valid] at valid; omega]

/-- An append keeps the old prefix eligible for at most its own length.
Given a measured hit count under that bound and writes confined to the new
suffix, both quotes are defined. The difference is the read discount alone:
no assumption that every eligible token hit, or that writes are free. -/
@[coder_level 2] theorem append_discount (prefixTokens suffix : List Nat) (scope live : Bool)
    (minimum block h w e out p r s t o : Nat)
    (hits : h ≤ eligible scope live minimum block (common prefixTokens (prefixTokens ++ suffix)))
    (writes : w ≤ suffix.length) (extended : e ≤ w) (discount : r ≤ p) :
    let n := (prefixTokens ++ suffix).length
    let rates : List Int := [p,r,s,t,o]
    ∃ paid, charge ⟨n,some h,w,e,out,rates⟩ = some paid ∧
      charge ⟨n,some 0,w,e,out,rates⟩ = some (paid + h * (p-r)) := by
  rw [append_only] at hits
  have bound := Nat.le_trans hits (eligibility_bound scope live minimum block prefixTokens.length)
  have warm : Pricing.Valid ⟨prefixTokens.length + suffix.length,h,w,e⟩ := by
    simp only [Pricing.Valid]; omega
  have coldSplit : Pricing.Valid ⟨prefixTokens.length + suffix.length,0,w,e⟩ := by
    simp only [Pricing.Valid]; omega
  let n := (prefixTokens ++ suffix).length
  let rates : List Int := [p,r,s,t,o]
  change ∃ paid, quote n h w e out rates = some paid ∧
    quote n 0 w e out rates = some (paid + h * (p-r))
  simp [quote, Pricing.estimate, n, rates, Pricing.valid_split _ warm,
    Pricing.valid_split _ coldSplit, Pricing.approved, guard]
  have exactCost : (prefixTokens.length + suffix.length - h - w) * p + h * r + h * (p-r) =
      (prefixTokens.length + suffix.length - w) * p := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le discount, ← Nat.add_mul]
    congr 1; omega
  omega

/-- Per-row check for the numeric journal adapter. A later row may not
compensate for a wrong amount. Invalid price and valid mismatch differ. -/
@[coder_level 1] def checkRow (q : Request) (expected : Nat) : Option Bool :=
  (charge q).map (· == expected)

@[coder_level 1] theorem checked (q : Request) (expected : Nat) :
    checkRow q expected = some true ↔ charge q = some expected := by
  cases h : charge q <;> simp [checkRow,h]
end Coder.ProviderCache
