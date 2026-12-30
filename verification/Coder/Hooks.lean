import Coder.System.Levels
/- Each entry has a position and a parse result. For a valid entry the
   Boolean is the result the external command would return if invoked. -/
namespace Coder.Hooks

@[coder_level 0] abbrev Entry := Nat × Option Bool
@[coder_level 0] abbrev Trace := Bool × List Nat

@[coder_level 0] def valid (h : Entry) := h.2.isSome

def invoke : List Entry → Trace
  | [] => (true, [])
  | (i, some true) :: rest =>
    let t := invoke rest
    (t.1, i :: t.2)
  | (i, some false) :: _ => (false, [i])
  | (_, none) :: _ => (false, [])

@[coder_level 0] inductive Mode | gate | observe

def execute : Mode → List Entry → Trace
  | .gate, xs => if xs.all valid then invoke xs else (false, [])
  | .observe, xs => (true, (xs.filter valid).map Prod.fst)

theorem invalid_never_starts (xs ys : List Entry) (i : Nat) :
    execute .gate (xs ++ (i, none) :: ys) = (false, []) := by
  simp [execute, List.all_append, valid]

theorem first_refusal (prior : List Nat) (i : Nat) (ys : List Entry)
    (h : ys.all valid = true) :
    execute .gate (prior.map (fun n => (n, some true)) ++ (i, some false) :: ys) =
      (false, prior ++ [i]) := by
  induction prior with
  | nil => simp [execute, List.all_cons, h, valid, invoke]
  | cons x xs ih =>
    simp [execute, List.all_append, List.all_map, List.all_cons, h,
      valid, Function.comp_def, invoke] at ih ⊢
    simp [ih]

theorem permitted_iff (xs : List Entry) :
    (execute .gate xs).1 = true ↔ ∀ x ∈ xs, x.2 = some true := by
  induction xs with
  | nil => simp [execute, invoke]
  | cons x xs ih =>
    obtain ⟨i, _ | b⟩ := x
    · simp [execute, valid]
    cases b
    · cases h : xs.all valid <;> simp [execute, List.all_cons, h, invoke, valid]
    cases h : xs.all valid <;> simp [execute, List.all_cons, h, invoke, valid] at ih ⊢
    all_goals simp_all

theorem observations_continue (xs ys : List Entry) :
    execute .observe (xs ++ ys) =
      (true, (execute .observe xs).2 ++ (execute .observe ys).2) := by
  simp [execute]

def attempt (mode : Mode) (n : Nat) : List Nat :=
  let hooks := (List.range 3).map fun i =>
    (i, match n / 3 ^ i % 3 with
        | 0 => some true
        | 1 => some false
        | _ => none)
  let (ok, calls) := execute mode hooks
  (match mode with | .gate => 1 | .observe => 0) :: n :: ok.toNat :: calls

def runs := [Mode.gate, .observe].flatMap fun mode => (List.range 27).map (attempt mode)

@[coder_level 0] def Mode.rust : Mode → String
  | .gate => "        let checked = entries.collect::<Result<Vec<_>, _>>()?;\n" ++
             "        checked.into_iter().try_for_each(invoke)\n"
  | .observe => "        for hook in entries.flatten() {\n" ++
                "            let _ = invoke(hook);\n        }\n        Ok(())\n"

@[coder_level 0] def source := r#"//! Run trusted hook lists according to the policy in Coder.Hooks.

// Rust guideline compliant 2026-08-12

pub(super) fn execute<T, E>(
    blocking: bool,
    entries: impl Iterator<Item = Result<T, E>>,
    mut invoke: impl FnMut(T) -> Result<(), E>,
) -> Result<(), E> {
    if blocking {
"# ++ Mode.gate.rust ++ "    } else {\n" ++ Mode.observe.rust ++ "    }\n}\n"

end Coder.Hooks
