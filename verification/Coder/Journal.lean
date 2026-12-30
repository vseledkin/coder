import Coder.System.Levels
/- One tool slot in a saved turn. Only the process that reserved the
   slot can launch it. Recovery of the placeholder reports interruption. -/
namespace Coder.Journal

@[coder_level 0] inductive Slot | fresh | pending | launched | saved | interrupted
  deriving DecidableEq

@[coder_level 1] inductive Event | reserve | launch | record | resume (grant : Bool)

@[coder_level 1] structure State where
  slot : Slot := .fresh
  permission : Bool
  executions : Nat := 0

@[coder_level 1] def step (s : State) : Event → State
  | .reserve => if s.slot = .fresh then {s with slot := .pending} else s
  | .launch =>
    if s.slot = .pending ∧ s.permission then
      {s with slot := .launched, executions := s.executions + 1}
    else s
  | .record => if s.slot = .launched then {s with slot := .saved} else s
  | .resume grant =>
    let slot := if s.slot = .pending ∨ s.slot = .launched then .interrupted else s.slot
    {s with slot, permission := grant}

@[coder_invariant, coder_level 1] def Valid (s : State) : Prop :=
  s.executions ≤ 1 ∧ (s.slot = .fresh ∨ s.slot = .pending → s.executions = 0)

@[coder_level 1] theorem preserves (s : State) (e : Event) (h : Valid s) : Valid (step s e) := by
  cases e <;> simp [step, Valid] <;> unfold Valid at h <;> grind

theorem at_most_once (grant : Bool) (events : List Event) :
    (events.foldl step {permission := grant}).executions ≤ 1 := by
  suffices ∀ s, Valid s → Valid (events.foldl step s) from
    (this {permission := grant} (by simp [Valid])).1
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun s h => ih _ (preserves s e h)

@[coder_level 1] theorem permission_on_resume (s : State) (grant : Bool) :
    (step s (.resume grant)).permission = grant := rfl

theorem no_replay (s : State) (h : s.slot = .pending ∨ s.slot = .launched)
    (grant : Bool) (events : List Event) :
    (events.foldl step (step s (.resume grant))).executions = s.executions := by
  suffices ∀ t, t.slot = .interrupted → (events.foldl step t).executions = t.executions from
    this (step s (.resume grant)) (by simp [step, h])
  induction events with
  | nil => intros; rfl
  | cons e es ih =>
    intro t ht
    rw [List.foldl_cons, ih _ (by cases e <;> simp [step, ht])]
    cases e <;> simp [step, ht]

-- A completed prefix records a tool result for every slot, but only a
-- shell outcome with an exit code contributes to the Bash count.
@[coder_level 0] structure Totals where
  tools : Nat := 0
  bash : Nat := 0

@[coder_level 0] def record (t : Totals) (exitCode : Bool) : Totals :=
  ⟨t.tools + 1, t.bash + exitCode.toNat⟩

@[coder_level 0] theorem completed_prefix (t : Totals) (xs : List Bool) :
    xs.foldl record t = ⟨t.tools + xs.length, t.bash + xs.count true⟩ := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases x <;> simp [record] <;> omega

@[coder_level 0] inductive Recovery
  | stale
  | legacy
  | restore (tools bash : Nat)

-- Interpret and render the same ordered decision rules. Missing fields
-- are from earlier versions and never overwrite the committed totals.
@[coder_level 0] inductive Rule | stale | complete
@[coder_level 0] def rules : List Rule := [.stale, .complete]

@[coder_level 1] def Rule.check (same : Bool) (t b : Option Nat) : Rule → Option Recovery
  | .stale => if same then none else some .stale
  | .complete => match same, t, b with
    | true, some x, some y => some (.restore x y)
    | _, _, _ => none

@[coder_level 0] def Rule.rust : Rule → String
  | .stale => "        (false, _, _) => Recovery::Stale,\n"
  | .complete => "        (true, Some(t), Some(b)) => Recovery::Restore(t, b),\n"

@[coder_level 0] def source : String :=
  "//! Checkpoint selection checked against Coder.Journal in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "pub(super) enum Recovery {\n    Stale,\n    Legacy,\n    Restore(u64, u64),\n}\n\n" ++
  "pub(super) fn select(\n    current: u64,\n    pending: u64,\n" ++
  "    tools: Option<u64>,\n    bash: Option<u64>,\n) -> Recovery {\n" ++
  "    match (current == pending, tools, bash) {\n" ++
  String.join (rules.map Rule.rust) ++ "        _ => Recovery::Legacy,\n    }\n}\n"

@[coder_level 0] structure Pending where
  generation : Nat
  tools : Option Nat
  bash : Option Nat

@[coder_level 1] structure Ledger where
  generation : Nat
  totals : Totals
  replies : Nat

@[coder_level 1] def select (g : Nat) (p : Pending) : Recovery :=
  (rules.findSome? (Rule.check (g == p.generation) p.tools p.bash)).getD .legacy

@[coder_level 1] def recover (s : Ledger) (p : Pending) : Ledger :=
  let commit := {s with generation := s.generation + 1, replies := s.replies + 1}
  match select s.generation p with
  | .stale => s
  | .legacy => commit
  | .restore t b => {commit with totals := ⟨t, b⟩}

@[coder_level 1] theorem stale_ignored (s : Ledger) (p : Pending) (h : s.generation ≠ p.generation) :
    recover s p = s := by
  simp [recover, select, rules, Rule.check, h]

@[coder_level 1] theorem legacy_counts (s : Ledger) (t b : Option Nat) (h : t = none ∨ b = none) :
    recover s ⟨s.generation, t, b⟩ =
      {s with generation := s.generation + 1, replies := s.replies + 1} := by
  cases t <;> cases b <;> simp_all [recover, select, rules, Rule.check]

@[coder_level 0] def checkpoint (s : Ledger) (xs : List Bool) : Pending :=
  let t := xs.foldl record s.totals
  ⟨s.generation, some t.tools, some t.bash⟩

theorem recovered_prefix (s : Ledger) (xs : List Bool) :
    recover s (checkpoint s xs) =
      ⟨s.generation + 1, ⟨s.totals.tools + xs.length, s.totals.bash + xs.count true⟩,
       s.replies + 1⟩ := by
  simp [recover, select, rules, Rule.check, checkpoint, completed_prefix]

theorem once (s : Ledger) (p : Pending) :
    recover (recover s p) p = recover s p := by
  by_cases h : s.generation = p.generation
  · apply stale_ignored
    cases p with
    | mk g t b =>
      simp only at h
      subst g
      cases t <;> cases b <;> simp [recover, select, rules, Rule.check]
  · rw [stale_ignored s p h, stale_ignored s p h]

theorem repeated_resume (s : Ledger) (p : Pending) (n : Nat) :
    (List.replicate (n+1) p).foldl recover s = recover s p := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    rw [ih, once]
end Coder.Journal
