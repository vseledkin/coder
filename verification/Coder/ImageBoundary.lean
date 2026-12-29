import Coder.System.Levels
/- Image selection once the recognizer has found a possible extension.
   The two no-break spaces can be part of a macOS screenshot name. -/
namespace Coder.ImageBoundary

def punctuation := ",.;:)!?"

def separator (space : Char → Bool) (c : Char) :=
  space c && c.toNat != 160 && c.toNat != 8239

@[coder_level 1] def endsName (space : Char → Bool) (tail : List Char) :=
  (tail.takeWhile fun c => !separator space c).all (punctuation.toList.contains ·)

@[coder_level 1] theorem continuation (space : Char → Bool) (tail : List Char) (c : Char)
    (word : separator space c = false) (more : c ∉ punctuation.toList) :
    endsName space (c :: tail) = false := by
  simp [endsName, word, more]

@[coder_level 1] theorem whitespace (space : Char → Bool) (tail : List Char) (c : Char)
    (stop : separator space c = true) : endsName space (c :: tail) = true := by
  simp [endsName, stop]

@[coder_level 1] theorem no_break (space : Char → Bool) (tail : List Char) :
    endsName space (Char.ofNat 160 :: tail) = false ∧
    endsName space (Char.ofNat 8239 :: tail) = false := by
  constructor <;> apply continuation
  · simp [separator, show (Char.ofNat 160).toNat = 160 by decide]
  · decide
  · simp [separator, show (Char.ofNat 8239).toNat = 8239 by decide]
  · decide

-- An extension followed by punctuation may still be part of a longer name.
@[coder_level 1] theorem punctuation_inert (space : Char → Bool) (marks tail : List Char)
    (h : ∀ c ∈ marks, separator space c = false ∧ c ∈ punctuation.toList) :
    endsName space (marks ++ tail) = endsName space tail := by
  induction marks with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.forall_mem_cons] at h
    simpa [endsName, h.1.1, h.1.2] using ih h.2

-- The composer sees the nearest character first and accepts one optional @.
@[coder_level 1] def boundary (space : Char → Bool) : List Char → Bool
  | [] => true
  | ' ' :: '\\' :: _ => false
  | c :: _ => separator space c

@[coder_level 1] def startsDrop (space : Char → Bool) (left : List Char) :=
  boundary space (match left with | '@' :: cs => cs | cs => cs)

@[coder_level 1] theorem embedded (space : Char → Bool) (c : Char) (left : List Char)
    (h : separator space c = false) (other : c ≠ '@') :
    startsDrop space (c :: left) = false := by
  unfold startsDrop
  split
  · grind
  · unfold boundary
    split <;> grind

@[coder_level 1] theorem escaped_space (space : Char → Bool) (left : List Char) :
    startsDrop space (' ' :: '\\' :: left) = false ∧
    startsDrop space ('@' :: ' ' :: '\\' :: left) = false := by
  exact ⟨rfl, rfl⟩

-- Look for evidence of a burst rather than a sequence of single keypresses.
@[coder_level 1] def candidate (space : Char → Bool) (left : List Char) (parts : List (List Char))
    (resolved : List Char → Bool) : Bool :=
  startsDrop space left.reverse && parts.any (fun p => p.length > 1) &&
    resolved parts.flatten

@[coder_level 1] theorem split (space : Char → Bool) (left path : List Char) (resolved : List Char → Bool)
    (long : 3 ≤ path.length) (i : Nat) :
    candidate space left [path.take i, path.drop i] resolved =
      (startsDrop space left.reverse && resolved path) := by
  have burst : 1 < min i path.length ∨ 1 < path.length - i := by omega
  simp [candidate, show (decide (1 < min i path.length) || decide (1 < path.length - i)) = true by
    simpa using burst]

@[coder_level 1] theorem typed (space : Char → Bool) (left path : List Char) (resolved : List Char → Bool) :
    candidate space left (path.map fun c => [c]) resolved = false := by
  simp [candidate]

def source : String :=
  "//! Boundaries of an unquoted image name in ordinary terminal text.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "fn separator(c: char) -> bool {\n" ++
  "    c.is_whitespace() && !matches!(c, '\\u{a0}' | '\\u{202f}')\n}\n\n" ++
  "pub(super) fn ends_name(tail: &str) -> bool {\n    tail.chars()\n" ++
  "        .take_while(|c| !separator(*c))\n        .all(|c| \"" ++ punctuation ++
  "\".contains(c))\n}\n\npub(crate) fn starts_drop(left: &str) -> bool {\n" ++
  "    let prefix = left.strip_suffix('@').unwrap_or(left);\n" ++
  "    prefix.is_empty() || prefix.ends_with(separator) && !prefix.ends_with(\"\\\\ \")\n}\n"

end Coder.ImageBoundary
