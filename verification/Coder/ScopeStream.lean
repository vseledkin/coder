import Coder.System.Levels
/-! Offline Scope synchronization. A reader sees one structural projection;
transport authorization and real execution are deliberately outside the model.
This schedule has one site and lane, and at most one active visit. -/
namespace Coder.ScopeStream

@[coder_level 0] inductive Mode | offline | snapshot | current deriving DecidableEq
@[coder_level 0] inductive Activity | idle | running | waiting deriving DecidableEq
@[coder_level 1] structure View where
  cursor : Nat := 0
  largest : Nat := 0
  active : Activity := .idle
  deriving DecidableEq
@[coder_level 1] structure Reader where
  run : Nat
  mode : Mode := .snapshot
  lost : Bool := false
  hasView : Bool := false
  floor : Nat := 0
  shown : View := {}

@[coder_level 0] inductive Action | start | wait | resume | finish deriving DecidableEq
@[coder_level 0] structure Tick where
  seq : Nat
  id : Nat
  op : Action

-- A partial computation has no public cursor. Commit all ticks or none.
@[coder_level 1] def applyOne (v : View) (e : Tick) : Option View := do
  guard (e.seq = v.cursor + 1)
  match e.op with
  | .start =>
    guard (v.active = .idle ∧ v.largest < e.id)
    return ⟨e.seq, e.id, .running⟩
  | .wait =>
    guard (v.active = .running ∧ e.id = v.largest)
    return {v with cursor := e.seq, active := .waiting}
  | .resume =>
    guard (v.active = .waiting ∧ e.id = v.largest)
    return {v with cursor := e.seq, active := .running}
  | .finish =>
    guard (v.active ≠ .idle ∧ e.id = v.largest)
    return {v with cursor := e.seq, active := .idle}

@[coder_level 1] def close (r : Reader) : Reader := {r with mode := .offline}
@[coder_level 1] def reconnect (r : Reader) : Reader := {r with mode := .snapshot}
@[coder_level 1] def gap (r : Reader) (n : Nat) : Reader :=
  {r with mode := .snapshot, lost := true, floor := max r.floor n}

@[coder_level 1] def snapshot (r : Reader) (run : Nat) (v : View) : Reader :=
  if r.mode = .snapshot ∧ r.run = run ∧ r.floor ≤ v.cursor ∧ r.shown.cursor ≤ v.cursor ∧
     r.shown.largest ≤ v.largest ∧ (r.shown.cursor = v.cursor → r.shown = v) then
    {r with mode := .current, shown := v, hasView := true,
            lost := r.lost || (r.hasView && decide (r.shown.cursor < v.cursor))}
  else close r

@[coder_level 1] def batch (r : Reader) (events : List Tick) : Reader :=
  if r.mode = .current then
    match events.foldlM applyOne r.shown with
    | some v => {r with shown := v}
    | none => gap r 0
  else close r

-- Exact duplicate of the last accepted batch, not a partially overlapping suffix.
@[coder_level 1] inductive Input
  | snap (run : Nat) (through id : Nat)
  | ticks (events : List Tick)
  | duplicate | truncated | disconnect | reconnect
  | expired (through : Nat)

@[coder_level 1] def step (r : Reader) : Input → Reader
  | .snap run n id => snapshot r run ⟨n, id, if id = 0 then .idle else .running⟩
  | .ticks events => batch r events
  | .duplicate => r
  | .truncated | .disconnect => close r
  | .reconnect => reconnect r
  | .expired n => gap r n

@[coder_level 1] theorem snapshot_consistent (r : Reader) (run : Nat) (v : View)
    (ok : (snapshot r run v).mode = .current) :
    r.run = run ∧ r.floor ≤ v.cursor ∧ r.shown.cursor ≤ v.cursor ∧
    (snapshot r run v).shown = v := by
  unfold snapshot at ok ⊢
  split at ok
  · next h => rw [ite_eq_left h]; exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,rfl⟩
  · simp [close] at ok

@[coder_level 1] theorem missed (r : Reader) (run : Nat) (v : View) (existsView : r.hasView = true)
    (later : r.shown.cursor < v.cursor) (ok : (snapshot r run v).mode = .current) :
    (snapshot r run v).lost = true := by
  unfold snapshot at ok ⊢
  split at ok
  · next h => rw [ite_eq_left h]; simp [existsView, later]
  · simp [close] at ok

@[coder_level 1] theorem foreign (r : Reader) (other : Nat) (v : View) (ne : r.run ≠ other) :
    snapshot r other v = close r := by simp [snapshot, ne]

@[coder_level 1] theorem partial_batch (r : Reader) (events : List Tick)
    (bad : events.foldlM applyOne r.shown = none) : (batch r events).shown = r.shown := by
  simp [batch, bad, gap, close]; split <;> rfl

@[coder_level 1] theorem interrupted (r : Reader) : (step r .truncated).shown = r.shown ∧
    (step r .disconnect).shown = r.shown ∧ (step r .duplicate).shown = r.shown := ⟨rfl,rfl,rfl⟩

theorem expiry (r : Reader) (n : Nat) (v : View) (old : v.cursor < n) :
    (snapshot (gap r n) r.run v).shown = r.shown := by
  have below : ¬ max r.floor n ≤ v.cursor := by omega
  simp [snapshot, gap, below, close]

-- Read-only separation in the abstract product: even failed display updates
-- have no access to execution state. Not a timing or IPC-security theorem.
@[coder_level 1] def observe {α : Type} (s : α × Reader) (msg : Input) : α × Reader :=
  (s.1, step s.2 msg)

theorem noninterference {α : Type} (s : α × Reader) (messages : List Input) :
    (messages.foldl observe s).1 = s.1 := by
  induction messages generalizing s with
  | nil => rfl
  | cons m ms ih => exact ih (observe s m)

@[coder_level 0] def row (r : Reader) : List Nat :=
  let status := match r.mode with | .offline => 0 | .snapshot => 1 | .current => 2
  [r.run,status,r.lost.toNat,r.shown.cursor,r.shown.largest,
    (decide (r.shown.active ≠ .idle)).toNat, (decide (r.shown.active = .waiting)).toNat]

@[coder_level 0] def sequence : List Input :=
  [.snap 7 1 1, .ticks [⟨2,1,.wait⟩], .duplicate,
   .ticks [⟨3,1,.resume⟩,⟨5,1,.finish⟩], .snap 7 5 2, .expired 10, .snap 7 8 3,
   .reconnect, .truncated]

def trace (r : Reader) : List Input → List Reader
  | [] => [r]
  | m :: ms => r :: trace (step r m) ms

def observations : List Reader :=
  let first : Reader := {run := 7}
  let resumed := reconnect (sequence.foldl step first)
  let tail : List Input := [.ticks [⟨11,3,.finish⟩,⟨12,4,.start⟩],.disconnect]
  let applied := step resumed (.snap 7 10 3)
  let old := step (reconnect (tail.foldl step applied)) (.snap 8 13 5)
  let fresh : Reader := {run := 8}
  let newer := step fresh (.snap 8 1 1)
  let zero := step {run := 9} (.snap 9 0 0)
  trace first sequence ++ trace applied tail ++
    [old, fresh, newer, step (reconnect old) (.snap 7 12 4), newer, zero,
     step (reconnect (close zero)) (.snap 9 1 1)]

end Coder.ScopeStream

def Coder.scopeStream := ScopeStream.observations.map ScopeStream.row
