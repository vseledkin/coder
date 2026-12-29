import Coder.System.Levels
import Coder.Pricing

/-! A structured memory experiment. The ledger contains host-validated facts;
    dependencies are explicit, not inferred or guaranteed by the model. -/
namespace Coder.SemanticMemory

@[coder_level 0] inductive Kind | constraint | objective | pending | observation | decision | reference | hypothesis
  deriving DecidableEq, Repr

@[coder_level 0] inductive Key | rule | goal | tests | source | trace | budget | price | shipping | scratch
  deriving DecidableEq, Repr

@[coder_level 1] structure Fact where
  key : Key
  kind : Kind
  value : Nat
  detail : Bool := false
  needs : List Key := []
  revision : Option Nat := none
  deriving DecidableEq, Repr

@[coder_level 0] abbrev Table := Key → Option Fact

-- Only a validated host update can supersede an authoritative value. An edit
-- invalidates revision-scoped evidence without erasing its journal entry.
@[coder_level 1] def put (m : Table) (f : Fact) : Table := fun k => if k = f.key then some f else m k

@[coder_level 1] def current (rev : Nat) (m : Table) : Table := fun k =>
  (m k).filter fun f => f.revision.isNone || f.revision == some rev

@[coder_level 1] theorem idempotent (m : Table) (f : Fact) : put (put m f) f = put m f := by
  funext k; by_cases h : k = f.key <;> simp [put,h]

@[coder_level 1] theorem superseded (m : Table) (f g : Fact) (same : g.key = f.key) :
    put (put m f) g f.key = some g := by simp [put, same]

@[coder_level 1] theorem invalidated (m : Table) (f : Fact) (before after : Nat)
    (revEq : f.revision = some before) (changed : before ≠ after) :
    current after (put m f) f.key = none := by simp [current, put, revEq, changed]

@[coder_level 1] def root (f : Fact) : Bool := match f.kind with
  | .constraint | .objective | .pending => true
  | _ => false

@[coder_level 1] inductive Reach (m : Table) : Key → Prop where
  | seed {k f} : m k = some f → root f = true → Reach m k
  | edge {k j f} : Reach m k → m k = some f → j ∈ f.needs → Reach m j

@[coder_level 1] def restrict (m : Table) (keys : List Key) : Table := fun k => if k ∈ keys then m k else none

-- A checkable stopping condition. If the proposed view is not closed, replay
-- all live facts rather than discarding a required dependency.
@[coder_level 0] def keys : List Key := [.rule,.goal,.tests,.source,.trace,.budget,.price,.shipping,.scratch]

@[coder_level 0] theorem listed (k : Key) : k ∈ keys := by cases k <;> decide

@[coder_level 1] def expand (m : Table) (seen : List Key) : List Key :=
  keys.filter fun k => decide (k ∈ seen) || (m k).any root ||
    seen.any fun j => (m j).any fun f => f.needs.contains k

@[coder_level 1] def close (m : Table) : Nat → List Key → List Key
  | 0, _ => keys
  | fuel+1, seen =>
    let next := expand m seen
    if next = seen then seen else close m fuel next

@[coder_level 1] def active (m : Table) := close m (keys.length + 1) []

@[coder_level 1] def collect (m : Table) : Table := restrict m (active m)

-- Even a cycle or a missing key cannot silently truncate a reachable path.
@[coder_level 1] theorem covered (m : Table) (seen : List Key) (fixed : expand m seen = seen)
    (k : Key) (r : Reach m k) : k ∈ seen := by
  induction r with
  | @seed k f h p =>
    rw [← fixed]; simp [expand, listed, h, p]
  | @edge k j f _ h dep ih =>
    rw [← fixed]
    simp only [expand, List.mem_filter, listed, true_and, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨k, ih, by simp [h, dep]⟩

@[coder_level 1] theorem gc_equivalent (m : Table) (seen : List Key) (safe : ∀ k, Reach m k → k ∈ seen)
    (k : Key) : Reach (restrict m seen) k ↔ Reach m k := by
  constructor
  · intro r
    induction r with
    | seed h p => exact Reach.seed (by unfold restrict at h; split at h <;> simp_all) p
    | edge _ h dep ih => exact Reach.edge ih (by unfold restrict at h; split at h <;> simp_all) dep
  · intro r
    induction r with
    | seed h p => exact Reach.seed (h ▸ by simp [restrict, safe _ (.seed h p), h]) p
    | edge r h dep ih => exact Reach.edge ih (by simp [restrict, safe _ r, h]) dep

@[coder_level 1] theorem close_safe (m : Table) (fuel : Nat) (seen : List Key) (k : Key) (r : Reach m k) :
    k ∈ close m fuel seen := by
  induction fuel generalizing seen with
  | zero => exact listed k
  | succ n ih =>
    simp only [close]
    split
    · exact covered m seen (by assumption) k r
    · exact ih _

@[coder_level 1] theorem collector_consistent (m : Table) (k : Key) : Reach (collect m) k ↔ Reach m k :=
  gc_equivalent m (active m) (close_safe m _ []) k

@[coder_level 1] theorem preserved (m : Table) (k : Key) (h : Reach m k) : collect m k = m k := by
  simp [collect, restrict, active, close_safe m (keys.length + 1) [] k h]

@[coder_level 1] theorem pinned (m : Table) (k : Key) (f : Fact) (atKey : m k = some f)
    (pin : f.kind = .constraint) : collect m k = some f := by
  rw [preserved m k (.seed atKey (by simp [root, pin])), atKey]

-- Journal IDs identify immutable core fields. The compact view omits only the
-- detail channel. Missing prerequisites stay missing, never a default value.
@[coder_level 1] def project (compact : Bool) (m : Table) : Table := fun k =>
  (collect m k).map fun f => {f with detail := f.detail && !compact}

@[coder_level 0] def readIds (m : Table) (query : List Key) : Option (List Nat) :=
  query.mapM fun k => (m k).map Fact.value

theorem query_consistent (m : Table) (compact : Bool) (query : List Key)
    (known : ∀ k ∈ query, Reach m k) : readIds (project compact m) query = readIds m query := by
  induction query with
  | nil => rfl
  | cons k ks ih =>
    have tail := ih (fun j h => known j (by simp [h]))
    unfold readIds at *
    rw [List.mapM_cons, List.mapM_cons, tail]
    simp [project, preserved m k (known k (by simp)), Function.comp_def]

def ledger (events : List Fact) : Table := events.foldl put (fun _ => none)

theorem replay_append (events future : List Fact) :
    ledger (events ++ future) = future.foldl put (ledger events) := by simp [ledger, List.foldl_append]

-- The projection is read-only. Even when a *new* goal revives an old fact,
-- reproject from the journal, never from yesterday's collected prompt.
theorem future_consistent (history future : List Fact) (rev : Nat) (q : List Key)
    (h : ∀ k ∈ q, Reach (current rev (ledger (history ++ future))) k) :
    readIds (project true (current rev (future.foldl put (ledger history)))) q =
      readIds (current rev (ledger (history ++ future))) q := by
  rw [← replay_append]; exact query_consistent _ _ _ h

open ProviderCache

-- Requests include explicit per-tier rates, reads, writes and output. Reuse
-- can vary between turns; do not multiply a guessed saving by the turn count.
@[coder_level 1] def cheaperTrace (old projected generation recovery : List Request) :=
  cheaper old (projected ++ generation ++ recovery)

@[coder_level 1] theorem no_free_last_note (past gen recovery : List Request) :
    cheaperTrace past past gen recovery = false := by
  simp only [cheaperTrace, cheaper, total_append]
  cases total past <;> cases total gen <;> cases total recovery <;> simp [rewrite] <;> omega

@[coder_level 0] theorem batching (first second merged : Request) (a b c : Nat)
    (ha : charge first = some a) (hb : charge second = some b) (hc : charge merged = some c) :
    cheaper [first,second] [merged] = true ↔ c < a + b := by
  simp [cheaper, total, List.mapM_cons, ha, hb, hc, rewrite]

-- Two separate warm requests beat a smaller cold batch; the same cold
-- requests favor batching. Only the read counters differ.
@[coder_level 1] theorem batching_reversal :
    let q : Request := ⟨1200,some 1000,0,0,20,[10,1,12,20,40]⟩
    let cold := {q with reads := some 0}
    let batch := {cold with input := 1400, output := 40}
    cheaper [q,q] [batch] = false ∧ cheaper [cold,cold] [batch] = true := by decide

end Coder.SemanticMemory
