import Coder.System.Levels
import Coder.Sigil

/-! One bounded run. The host assigns a fresh visit key before resolving
bindings. A port identifies its *producer* visit, not merely a node name.
A snapshot abstracts validated payloads to their nominal type identifiers.
This models first admission, not resumption of a suspended primitive. -/
namespace Coder.Sigil

@[coder_level 0] structure Visit where
  run : Nat
  frame : Nat
  site : Nat
  serial : Nat
  deriving DecidableEq

@[coder_level 0] structure Port where
  producer : Visit
  name : Nat
  deriving DecidableEq

@[coder_level 0] structure Binding where
  port : Port
  schema : Nat

@[coder_level 0] structure Activation where
  visit : Visit
  inputs : List Binding

@[coder_level 0] abbrev Store := Port → Option Nat

-- Signals and data may arrive in either order. The store has no implicit
-- lookup by most recent value, and a guard can never manufacture a signal.
structure Snapshot where
  signals : List Visit
  data : Store

def Ready (s : Snapshot) (a : Activation) : Prop :=
  a.visit ∈ s.signals ∧ ∀ b ∈ a.inputs, s.data b.port = some b.schema

def ready (s : Snapshot) (a : Activation) : Bool :=
  s.signals.contains a.visit && a.inputs.all (fun b => s.data b.port == some b.schema)

theorem ready_iff (s : Snapshot) (a : Activation) : ready s a = true ↔ Ready s a := by
  simp [ready, Ready, List.all_eq_true]

theorem no_control (s : Snapshot) (a : Activation) (h : a.visit ∉ s.signals) :
    ready s a = false := by simp [ready, h]

theorem bad_binding (s : Snapshot) (a : Activation) (b : Binding) (hb : b ∈ a.inputs)
    (h : s.data b.port ≠ some b.schema) : ready s a = false := by
  by_cases ok : ready s a = true
  · exact (h ((ready_iff s a).mp ok |>.2 b hb)).elim
  · simpa using ok

-- A write to another producer visit cannot satisfy this missing input.
theorem stale_write (s : Snapshot) (a : Activation) (b : Binding) (hb : b ∈ a.inputs)
    (missing : s.data b.port = none) (old : Port) (different : old.producer ≠ b.port.producer)
    (schema : Nat) : ready {s with data := fun p => if p = old then some schema else s.data p} a = false := by
  have ne : b.port ≠ old := fun h => different (congrArg Port.producer h.symm)
  apply bad_binding _ a b hb
  simp [ne, missing]

-- An atomic claim consumes one local activation ticket. It does not grant
-- authority to perform effects. Consumption survives duplicate signals.
structure Ledger where
  left : Nat
  used : List Visit := []

def claim (l : Ledger) (s : Snapshot) (a : Activation) : Option Ledger :=
  match l.left with
  | 0 => none
  | n + 1 => if ready s a && !(l.used.contains a.visit) then
      some ⟨n, a.visit :: l.used⟩ else none

theorem claim_iff (l next : Ledger) (s : Snapshot) (a : Activation) :
    claim l s a = some next ↔ Ready s a ∧ a.visit ∉ l.used ∧
      next.left + 1 = l.left ∧ next.used = a.visit :: l.used := by
  cases l with | mk left used =>
    cases next with | mk remaining taken =>
      cases left <;> simp [claim, ready_iff, Option.ite_none_right_eq_some, Ledger.mk.injEq] <;> grind

theorem no_replay (l next : Ledger) (s later : Snapshot) (a b : Activation)
    (h : claim l s a = some next) (same : b.visit = a.visit) : claim next later b = none := by
  obtain ⟨_, _, _, used⟩ := (claim_iff ..).mp h
  cases next with | mk left taken =>
    cases left <;> simp_all [claim]

-- Waiting polls do not spend a visit or count as work. A separate host
-- deadline bounds waiting; no liveness of an external service is assumed.
def poll (l : Ledger) (event : Snapshot × Activation) : Ledger :=
  (claim l event.1 event.2).getD l

@[coder_invariant] def Valid (limit : Nat) (l : Ledger) : Prop :=
  l.used.Nodup ∧ l.left + l.used.length = limit

theorem preserves (limit : Nat) (l : Ledger) (e : Snapshot × Activation)
    (h : Valid limit l) : Valid limit (poll l e) := by
  unfold poll
  cases eq : claim l e.1 e.2 with
  | none => exact h
  | some next =>
    obtain ⟨_, fresh, cost, added⟩ := (claim_iff ..).mp eq
    change Valid limit next
    unfold Valid at *
    rw [added, List.nodup_cons, List.length_cons]
    exact ⟨⟨fresh, h.1⟩, by omega⟩

@[coder_level 2] theorem bounded_history (limit : Nat) (events : List (Snapshot × Activation)) :
    Valid limit (events.foldl poll ⟨limit, []⟩) := by
  suffices ∀ l, Valid limit l → Valid limit (events.foldl poll l) from
    this _ (by simp [Valid])
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun l h => ih _ (preserves limit l e h)

-- Composition: a resolved edge supplies the only control token for this visit.
@[coder_level 2] def enter (edges : Edges S Visit) (x : S) (data : Store) (a : Activation) : Bool :=
  ready ⟨(route edges x).toList, data⟩ a

@[coder_level 2] theorem enter_iff (edges : Edges S Visit) (x : S) (data : Store) (a : Activation) :
    enter edges x data a = true ↔ Permits edges x a.visit ∧
      ∀ b ∈ a.inputs, data b.port = some b.schema := by
  simp [enter, ready_iff, Ready, ← route_iff]

end Coder.Sigil
