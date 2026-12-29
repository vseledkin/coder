import Coder.System.Levels
/-! Scope's local, on-demand session index. File validation and the result of
trying the singleton lock are inputs, not claims about filesystem operations.
The activation channel carries no session identifier or other session data. -/
namespace Coder.ScopeCatalog

@[coder_level 0] inductive Lock | free | held | invalid deriving DecidableEq
@[coder_level 0] inductive Action | openViewer | refresh | unavailable deriving DecidableEq

-- Only acquisition of a validated free lock creates a viewer. Until release,
-- another activation focuses and refreshes the existing viewer instead.
def activate : Lock → Lock × Action
  | .free => (.held, .openViewer)
  | .held => (.held, .refresh)
  | .invalid => (.invalid, .unavailable)

theorem singleton (lock : Lock) :
    ((activate lock).2 = .openViewer ↔ lock = .free) ∧
    ((activate lock).2 = .refresh ↔ lock = .held) ∧
    ((activate lock).2 = .unavailable ↔ lock = .invalid) ∧
    (activate (activate lock).1).2 = (if lock = .invalid then .unavailable else .refresh) := by
  cases lock <;> decide

-- ASCII syntax only: no calendar or clock validation.
def validId (name : String) : Bool :=
  let cs := name.toList
  cs.length == 22 && (cs.take 8).all Char.isDigit && cs[8]? == some '-' &&
    ((cs.drop 9).take 6).all Char.isDigit && cs[15]? == some '-' &&
    (cs.drop 16).all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

@[coder_level 0] inductive FileGate | safe | rejected | overlong deriving DecidableEq

@[coder_level 0] structure PrivateFields where
  title : String := ""
  cwd : String := ""
  model : String := ""
  content : String := ""

-- A candidate directory and the fields of its session.json, if decodable.
-- Missing or non-i64 timestamps cannot produce a row. Units are milliseconds.
@[coder_level 0] structure Directory where
  name : String
  file : FileGate
  id : Option String
  updated : Option Int
  interactive : Option Bool := none
  agent : Option Bool := none
  other : PrivateFields := {}

@[coder_level 0] structure Row where
  id : String
  updated : Nat
  interactive : Bool
  agent : Bool

def readTarget (d : Directory) : Option String :=
  if validId d.name ∧ d.file = .safe then some "session.json" else none

theorem readTarget_iff (d : Directory) (path : String) :
    readTarget d = some path ↔ validId d.name = true ∧ d.file = .safe ∧ path = "session.json" := by
  rw [readTarget, Option.ite_none_right_eq_some, Option.some.injEq, and_assoc,
    show ("session.json" = path) ↔ path = "session.json" from eq_comm]

def inspect (d : Directory) : Option Row :=
  if readTarget d = some "session.json" ∧ d.id = some d.name then
    d.updated.bind fun ms =>
      if 0 ≤ ms ∧ ms < 2^63 then
        some ⟨d.name, ms.toNat, d.interactive.getD false, d.agent.getD false⟩
      else none
  else none

theorem inspect_iff (d : Directory) (r : Row) :
    inspect d = some r ↔ validId d.name = true ∧ d.file = .safe ∧ d.id = some d.name ∧
      ∃ ms, d.updated = some ms ∧ 0 ≤ ms ∧ ms < 2^63 ∧
        (⟨d.name, ms.toNat, d.interactive.getD false, d.agent.getD false⟩ : Row) = r := by
  simp [inspect, readTarget, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, and_assoc]

@[coder_level 0] def newer (a b : Row) : Bool :=
  decide (b.updated < a.updated ∨ (a.updated = b.updated ∧ b.id ≤ a.id))

@[coder_level 0] private theorem newer_trans (a b c : Row) :
    newer a b = true → newer b c = true → newer a c = true := by
  simp only [newer, decide_eq_true_eq]
  rintro (ab | ⟨ab, ids⟩) (bc | ⟨bc, more⟩)
  · exact .inl (Nat.lt_trans bc ab)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨ab.trans bc, String.le_trans more ids⟩

@[coder_level 0] private theorem newer_total (a b : Row) : (newer a b || newer b a) = true := by
  simp only [newer, Bool.or_eq_true, decide_eq_true_eq]
  rcases Nat.lt_trichotomy a.updated b.updated with lt | eq | gt
  · exact .inr (.inl lt)
  · rcases String.le_total a.id b.id with ab | ba
    · exact .inr (.inr ⟨eq.symm, ab⟩)
    · exact .inl (.inr ⟨eq, ba⟩)
  · exact .inl (.inl gt)

-- Structural recursion makes the order executable by the kernel as well as
-- the evaluator. The implementation independently maintains a bounded prefix.
@[coder_level 0] def insert (r : Row) : List Row → List Row
  | [] => [r]
  | a :: rest => if newer r a then r :: a :: rest else a :: insert r rest

@[coder_level 0] def sort (rows : List Row) := rows.foldr insert []

@[coder_level 0] private theorem inserted (r : Row) (xs : List Row) : (insert r xs).Perm (r :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [insert]
    split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap r x xs)

@[coder_level 0] private theorem sorted_perm (xs : List Row) : (sort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (inserted x (sort xs)).trans (ih.cons x)

@[coder_level 0] private theorem sorted (xs : List Row) : (sort xs).Pairwise (fun a b => newer a b = true) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    change (insert x (sort xs)).Pairwise _
    generalize sort xs = ys at ih ⊢
    induction ys with
    | nil => simp [insert]
    | cons y ys rec =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp ih
      rw [insert]
      split
      · rename_i h
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨first,rest⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h
        · exact newer_trans _ _ _ h (first z hz)
      · rename_i h
        refine List.pairwise_cons.mpr ⟨?_, rec rest⟩
        intro z hz
        rcases List.mem_cons.mp ((inserted x ys).mem_iff.mp hz) with rfl | hz
        · exact (Bool.or_eq_true_iff.mp (newer_total _ _)).resolve_left h
        · exact first z hz

@[coder_level 2] def catalog (requested : Bool) (dirs : List Directory) : List Row :=
  if requested then (sort (dirs.filterMap inspect)).take 100 else []

theorem on_demand (dirs : List Directory) : catalog false dirs = [] := rfl

@[coder_level 2] theorem privacy (requested : Bool) (dirs : List Directory) (replace : Directory → PrivateFields) :
    catalog requested (dirs.map fun d => { d with other := replace d }) = catalog requested dirs := by
  unfold catalog
  rw [List.filterMap_map]
  rfl

@[coder_level 2] theorem provenance (dirs : List Directory) (r : Row) (shown : r ∈ catalog true dirs) :
    ∃ d ∈ dirs, inspect d = some r := by
  exact List.mem_filterMap.mp ((sorted_perm _).mem_iff.mp (List.mem_of_mem_take shown))

@[coder_level 0] theorem ordered (dirs : List Directory) :
    (catalog true dirs).Pairwise (fun a b => newer a b = true) :=
  (sorted (dirs.filterMap inspect)).take

@[coder_level 0] theorem bound (requested : Bool) (dirs : List Directory) :
    (catalog requested dirs).length ≤ 100 := by
  cases requested <;> simp [catalog, List.length_take, Nat.min_le_left]

-- The cap loses no eligible rows unless there are more than 100; every
-- omitted row ranks no higher than any displayed row.
@[coder_level 2] theorem top (dirs : List Directory) :
    (catalog true dirs).length = min 100 (dirs.filterMap inspect).length ∧
    ∃ rest, (catalog true dirs ++ rest).Perm (dirs.filterMap inspect) ∧
      ∀ a ∈ catalog true dirs, ∀ b ∈ rest, newer a b = true := by
  let ranked := sort (dirs.filterMap inspect)
  have split : catalog true dirs ++ ranked.drop 100 = ranked := List.take_append_drop 100 ranked
  refine ⟨by simp [catalog, List.length_take, (sorted_perm (dirs.filterMap inspect)).length_eq], ranked.drop 100, ?_, ?_⟩
  · rw [split]
    exact sorted_perm _
  · have h : ranked.Pairwise (fun a b => newer a b = true) :=
      sorted _
    rw [← split] at h
    exact (List.pairwise_append.mp h).2.2

-- Synthetic receipt. Only these fixtures encode a decimal suffix as a number.
@[coder_level 0] def fixtureId (n : Nat) : String :=
  let digits := toString n
  "20261220-131028-" ++ String.ofList (List.replicate (6 - digits.length) '0') ++ digits

@[coder_level 0] def fixture (n : Nat) (ms : Int) : Directory :=
  { name := fixtureId n, file := .safe, id := some (fixtureId n), updated := some ms }

@[coder_level 0] def examples : List Directory :=
  let invalid := "20261220-131028-00000z"
  [{ fixture 1 9 with interactive := some true, agent := some false },
   { fixture 2 6 with interactive := some false, agent := some true },
   { fixture 3 9 with interactive := some true, agent := some true },
   fixture 4 (-1),
   { fixture 5 5 with id := some (fixtureId 1) },
   { fixture 6 6 with file := .rejected },
   { fixture 7 7 with name := invalid, id := some invalid },
   { fixture 8 8 with file := .overlong },
   fixture 9 0]

@[coder_level 0] def encode (r : Row) : List Nat :=
  [4, (r.id.toList.drop 16).foldl (fun n c => n * 10 + (c.toNat - 48)) 0, r.updated, r.interactive.toNat, r.agent.toNat]

@[coder_level 0] def actionCode : Action → Nat
  | .openViewer => 1
  | .refresh => 2
  | .unavailable => 0

end Coder.ScopeCatalog

open Coder.ScopeCatalog in
@[coder_level 2] def Coder.scopeCatalog : List (List Nat) :=
  let locks : List Lock := [.free, .held, .invalid]
  let many := (List.range 101).map fun i => fixture (i+1) (Int.ofNat i)
  locks.zipIdx.map (fun (lock, i) => [i+1, actionCode (activate lock).2]) ++
    (catalog true examples).map encode ++ [[5, (catalog true many).length]]
