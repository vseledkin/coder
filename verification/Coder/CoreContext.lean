import Coder.System.Levels
import Coder.ContextPolicies

/-! Host-side projection of native tool results. The adapter supplies matching
call/result IDs, literal command keys, normalized bodies (excluding the shell
exit trailer), and candidate sizes. None of these are authorization signals.
A result becomes eligible only after a later assistant turn. -/
namespace Coder.CoreContext

@[coder_level 0] inductive Family | file | cargo | other deriving DecidableEq
@[coder_level 0] inductive Change | keep | duplicate | superseded | resolved | progress deriving DecidableEq
open Change

@[coder_level 0] structure Result where
  command : Nat
  family : Family
  body : Nat
  ok : Bool := true
  consumed : Bool := true
  noise : Bool := false
  size : Nat := 400
  candidate : Nat := 70
  deriving DecidableEq

-- Last successful observation of this command, not the last arbitrary result.
@[coder_level 1] def latest (r : Result) (later : List Result) :=
  later.reverse.find? fun s => s.ok && s.command == r.command

@[coder_level 1] theorem evidence (r s : Result) (later : List Result) (h : latest r later = some s) :
    s ∈ later ∧ s.ok = true ∧ s.command = r.command := by
  have mem := List.mem_of_find?_eq_some h
  have p := List.find?_some h
  simp at mem p
  exact ⟨mem, p⟩

@[coder_level 1] def propose (r : Result) (later : List Result) : Change :=
  match latest r later with
  | some s =>
    if r.ok && r.body == s.body then duplicate
    else if r.ok && r.family == .file then superseded
    else if !r.ok && r.family == .cargo then resolved
    else if r.ok && r.family == .cargo && r.noise then progress else keep
  | none => if r.ok && r.family == .cargo && r.noise then progress else keep

@[coder_level 1] def choose (closed : Bool) (r : Result) (later : List Result) :=
  if closed && r.consumed && r.candidate < r.size then propose r later else keep

@[coder_level 1] theorem fresh (r : Result) (later : List Result) (c : Bool)
    (h : r.consumed = false ∨ c = false ∨ r.size ≤ r.candidate) : choose c r later = keep := by
  rcases h with h | h | h
  · simp [choose, h]
  · simp [choose, h]
  · simp [choose, Nat.not_lt.mpr h]

@[coder_level 1] theorem changed (r : Result) (later : List Result) (c : Bool) (h : choose c r later ≠ keep) :
    c = true ∧ r.consumed = true ∧ r.candidate < r.size := by
  unfold choose at h
  split at h <;> simp_all

@[coder_level 1] theorem invalidation (r : Result) (later : List Result) (c : Bool)
    (h : choose c r later = superseded ∨ choose c r later = resolved ∨ choose c r later = duplicate) :
    ∃ s ∈ later, s.ok = true ∧ s.command = r.command := by
  cases eq : latest r later with
  | some s => exact ⟨s, evidence r s later eq⟩
  | none => simp only [choose, propose, eq] at h; grind

@[coder_level 1] theorem failures (r : Result) (later : List Result) (c : Bool)
    (bad : r.ok = false) (noneLater : latest r later = none) : choose c r later = keep := by
  simp [choose, propose, noneLater, bad]

-- All non-result items (including prompts, instructions, reasoning and calls)
-- are opaque. Only the text slot of a paired result may change.
@[coder_level 0] structure Item where
  envelope : Nat
  chars : Nat
  result : Option Result := none
  deriving DecidableEq

@[coder_level 1] def step (closed : Bool) (i : Item) (later : List Result) : Item :=
  match i.result with
  | none => i
  | some r => if choose closed {r with size := i.chars} later = keep then i
              else {i with chars := r.candidate}

def project (closed : Bool) : List Item → List Item
  | [] => []
  | i::rest => step closed i (rest.filterMap Item.result) :: project closed rest

@[coder_level 1] theorem pinned (closed : Bool) (i : Item) (later : List Result) (h : i.result = none) :
    step closed i later = i := by simp [step, h]

theorem fallback (items : List Item) : project false items = items := by
  induction items with
  | nil => rfl
  | cons i rest ih => simp [project, ih, step]; cases i.result <;> simp [choose]

theorem pairing (closed : Bool) (items : List Item) :
    (project closed items).map Item.envelope = items.map Item.envelope := by
  induction items with
  | nil => rfl
  | cons i rest ih => simp [project, ih, step]; split <;> first | rfl | (split <;> rfl)

theorem bounded (closed : Bool) (items : List Item) :
    ((project closed items).map Item.chars).sum ≤ (items.map Item.chars).sum := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    simp only [project, List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    unfold step
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · rename_i h
        exact Nat.le_of_lt (changed _ _ _ h).2.2

-- Actual CLI fixture: read, repeat, edit and reread the same file. Each row
-- observes user pinning, old contents, duplicate and stale markers, new contents.
-- Read, duplicate and invalidate an observed file snapshot.
def replay : List (List Nat) :=
  let old : Result := {command := 1, family := .file, body := 1}
  let new := {old with body := 2, consumed := false}
  [[old], [old,old], [old,old,new]].map fun rs =>
    let changes := rs.zipIdx.map fun (r,i) => choose true r (rs.drop (i+1))
    let visible := (rs.zip changes).filter fun p => p.2 == keep
    [1, (visible.any fun p => p.1.body == 1).toNat, (changes.contains duplicate).toNat,
      (changes.contains superseded).toNat, (visible.any fun p => p.1.body == 2).toNat]

-- Independently exercise the result-slot rules in each provider format.
@[coder_level 1] def edges : List Nat :=
  let build : Result := {command := 1, family := .cargo, body := 1, noise := true}
  let failure := {build with ok := false}
  let tiny := {build with size := 5}
  let code := fun (change : Change) => match change with
    | .keep => 0 | .duplicate => 1 | .superseded => 2 | .resolved => 3 | .progress => 4
  [choose true build [], choose true failure [], choose true failure [build],
   choose true {build with consumed := false} [], choose true tiny [tiny],
   choose false build [build], choose true failure [{build with command := 2}],
   choose true build [build]].map code

@[coder_level 1] theorem edge_cases : edges = [4,0,3,0,0,0,0,1] := by decide
end Coder.CoreContext

def Coder.coreReplay := Coder.CoreContext.replay
@[coder_level 1] def Coder.coreEdges := List.replicate 3 Coder.CoreContext.edges
