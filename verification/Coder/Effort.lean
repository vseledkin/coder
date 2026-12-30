import Coder.System.Levels
/- Effort availability is evidence, not a fixed vocabulary. Rank 0 is off.
   The ranking is used only to fit a preference when changing models. -/
namespace Coder.Effort

def ranks := ["none", "minimal", "low", "medium", "high", "xhigh", "max", "ultra", "persistent"]

/-- A level is represented by its identity, not by a predicate on known names.
    An explicit empty list is evidence; an absent field is not. -/
@[coder_level 1] structure Evidence where
  sameScope : Bool := true
  sameModel : Bool := true
  observed : Nat := 1
  reasoning : Bool := true
  provider : Option (List Nat) := none
  synced : Option (List Nat) := none
  bundled : Option (List Nat) := none

/-- The compatibility menu is not a claim of model support. -/
def fallback : List Nat := [2,3,4,5,6]

@[coder_level 1] def resolve (now : Nat) (e : Evidence) : Nat × List Nat :=
  if e.sameScope && e.sameModel && 0 < e.observed && e.observed ≤ now && (e.provider.isSome || !e.reasoning) then
    (1, e.provider.getD [])
  else match e.synced, e.bundled with
    | some xs, _ => (2, xs)
    | none, some xs => (3, xs)
    | none, none => (4, fallback)

@[coder_level 1] theorem provider_exact (now : Nat) (e : Evidence) (xs : List Nat)
    (scope : e.sameScope = true) (model : e.sameModel = true)
    (valid : 0 < e.observed ∧ e.observed ≤ now) (reported : e.provider = some xs) :
    resolve now e = (1, xs) := by
  simp [resolve, scope, model, valid.1, valid.2, reported]

@[coder_level 1] theorem isolated (now : Nat) (e : Evidence)
    (wrong : e.sameScope = false ∨ e.sameModel = false) :
    resolve now e = resolve now {e with provider := none, reasoning := true} := by
  rcases wrong with h | h <;> simp [resolve, h]

@[coder_level 1] theorem synced_next (now : Nat) (e : Evidence) (xs : List Nat)
    (enabled : e.reasoning = true) (missing : e.provider = none) (found : e.synced = some xs) :
    resolve now e = (2, xs) := by simp [resolve, enabled, missing, found]

@[coder_level 1] theorem invalid_time (now : Nat) (e : Evidence) (bad : e.observed = 0 ∨ now < e.observed) :
    resolve now e = resolve now {e with provider := none, reasoning := true} := by
  rcases bad with h | h
  · simp [resolve,h]
  · simp [resolve,Nat.not_le.mpr h]

@[coder_level 1] theorem explicit_empty (now : Nat) (e : Evidence)
    (scope : e.sameScope = true) (model : e.sameModel = true)
    (valid : 0 < e.observed ∧ e.observed ≤ now)
    (empty : e.provider = some [] ∨ (e.provider = none ∧ e.reasoning = false)) :
    resolve now e = (1, []) := by
  rcases empty with h | ⟨h,disabled⟩
  · exact provider_exact now e [] scope model valid h
  · simp [resolve, scope, model, valid.1, valid.2, h, disabled]

-- The input scope includes credentials, endpoint, protocol and gateway.
-- 9 denotes an opaque provider identifier with no built-in fitting rank.
@[coder_level 1] def sourceCases : List (List Nat) :=
  let e : Evidence := { observed := 100000, provider := some [4,7,8,9],
                        synced := some [1,3], bundled := some [2,3,4,5,6] }
  let absent := {e with provider := none}
  let other := {e with sameModel := false, synced := none, bundled := none}
  let cases := [e, {e with provider := some []}, {e with reasoning := false, provider := none},
                {e with observed := 1}, {e with observed := 103600}, {e with observed := 0},
                absent, {absent with synced := some []}, {absent with synced := none},
                {other with provider := none}, {e with sameScope := false}, other]
  cases.map fun c =>
    let (src, menu) := resolve 100000 c
    let stale := src == 1 && 100000 - c.observed > 24 * 60 * 60
    src :: stale.toNat :: menu

def distance (x y : Nat) := (x - y) + (y - x)

-- Stride 9 makes distance dominate a tie-break of at most 8; 81 ranks off last.
def score (want x : Nat) : Nat :=
  if x = want then 0 else
  if x = 0 then 81 else 9 * distance want x + (8 - x)

def best (w : Nat) (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => best w (if score w x ≤ score w y then x else y) ys

@[coder_level 1] def fit (w : Nat) : List Nat → Nat
  | [] => w
  | x :: xs => best w x xs

theorem optimal (w x : Nat) (xs : List Nat) :
    best w x xs ∈ x :: xs ∧ ∀ y ∈ x :: xs, score w (best w x xs) ≤ score w y := by
  induction xs generalizing x with
  | nil => simp [best]
  | cons z zs ih =>
    simp only [best]
    split
    · specialize ih x
      simp only [List.mem_cons] at *
      grind
    · specialize ih z
      simp only [List.mem_cons] at *
      grind

@[coder_level 1] theorem offered (w : Nat) (xs : List Nat) (h : xs ≠ []) : fit w xs ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact (optimal w x xs).1

@[coder_level 1] theorem preserved (w : Nat) (xs : List Nat) (h : w ∈ xs) : fit w xs = w := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have bound := (optimal w x xs).2 w h
    simp [score, distance] at bound
    unfold fit
    grind

@[coder_level 1] theorem positive (w : Nat) (xs : List Nat) (hw : 0 < w ∧ w ≤ 8)
    (h : ∃ y ∈ xs, 0 < y ∧ y ≤ 8) : 0 < fit w xs := by
  obtain ⟨y, hy, _⟩ := h
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have bound := (optimal w x xs).2 y hy
    unfold fit
    unfold score distance at bound
    grind

theorem tie_up (w x y : Nat) (hx : 0 < x) (hy : y ≤ 8) (hxy : x < y)
    (tie : distance w x = distance w y) : score w y < score w x := by
  unfold score distance at *
  grind

@[coder_level 1] theorem nearest (w : Nat) (xs : List Nat) (y : Nat) (hw : w ≤ 8)
    (member : y ∈ xs) (hy : 0 < y ∧ y ≤ 8) :
    distance w (fit w xs) ≤ distance w y := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have bound := (optimal w x xs).2 y member
    unfold fit
    unfold score distance at *
    grind

@[coder_level 1] def casesFor (mask : Nat) : List Nat :=
  let xs := (List.range ranks.length).filter (fun i => mask.testBit i)
  (List.range ranks.length).map (fun want => fit want xs)

end Coder.Effort
