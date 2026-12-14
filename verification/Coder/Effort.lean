/- Rank 0 is off. The five positive levels increase from low to max.
   Freehand session.fit_effort preserves an available choice, otherwise
   prefers the closest positive level and breaks ties upward. -/
namespace Coder.Effort

def distance (x y : Nat) := (x - y) + (y - x)

def score (want x : Nat) : Nat :=
  if x = want then 0 else
  if x = 0 then 36 else 6 * distance want x + (5 - x)

def best (w : Nat) (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => best w (if score w x ≤ score w y then x else y) ys

def fit (w : Nat) : List Nat → Nat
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

theorem offered (w : Nat) (xs : List Nat) (h : xs ≠ []) : fit w xs ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact (optimal w x xs).1

theorem preserved (w : Nat) (xs : List Nat) (h : w ∈ xs) : fit w xs = w := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have bound := (optimal w x xs).2 w h
    simp [score, distance] at bound
    unfold fit
    grind

theorem positive (w : Nat) (xs : List Nat) (hw : 0 < w ∧ w ≤ 5)
    (h : ∃ y ∈ xs, 0 < y ∧ y ≤ 5) : 0 < fit w xs := by
  obtain ⟨y, hy, _⟩ := h
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have bound := (optimal w x xs).2 y hy
    unfold fit
    unfold score distance at bound
    grind

theorem tie_up (w x y : Nat) (hx : 0 < x) (hy : y ≤ 5) (hxy : x < y)
    (tie : distance w x = distance w y) : score w y < score w x := by
  unfold score distance at *
  grind

theorem nearest (w : Nat) (xs : List Nat) (y : Nat) (hw : w ≤ 5)
    (member : y ∈ xs) (hy : 0 < y ∧ y ≤ 5) :
    distance w (fit w xs) ≤ distance w y := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have bound := (optimal w x xs).2 y member
    unfold fit
    unfold score distance at *
    grind

def casesFor (mask : Nat) : List Nat :=
  let xs := (List.range 6).filter (fun i => mask.testBit i)
  (List.range 6).map (fun want => fit want xs)

end Coder.Effort
