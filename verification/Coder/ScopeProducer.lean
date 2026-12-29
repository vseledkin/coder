import Coder.System.Levels
/-! Scope publication within one run, before sequence exhaustion. Events are
represented only by sequence numbers. This models retention and independent
polls, not payload validation, transport, or scheduling latency. -/
namespace Coder.ScopeProducer

@[coder_level 0] structure Snapshot where
  through : Nat := 0
  historyLost : Bool := false

@[coder_level 1] structure Producer where
  snapshot : Snapshot := {}
  retained : List Nat := []

-- Only the oldest entries can fall off the front. Loss is sticky across appends.
@[coder_level 1] def append (c : Nat) (p : Producer) : Producer :=
  let seq := p.snapshot.through + 1
  let events := p.retained ++ [seq]
  let overflow := events.length - c
  ⟨⟨seq, p.snapshot.historyLost || decide (0 < overflow)⟩, events.drop overflow⟩

def publish (c : Nat) : Nat → Producer
  | 0 => {}
  | n + 1 => append c (publish c n)

@[coder_level 1] theorem evict_oldest (c : Nat) (positive : 0 < c) (p : Producer)
    (full : p.retained.length = c) :
    (append c p).retained = p.retained.tail ++ [p.snapshot.through + 1] ∧
    (append c p).snapshot.historyLost = true := by
  have one : (p.retained ++ [p.snapshot.through + 1]).length - c = 1 := by simp [full]
  simp only [append, one, List.drop_append_of_le_length (show 1 ≤ p.retained.length by omega),
    List.drop_one]
  simp

-- Exact suffix invariant, including both an empty and a just-full ring.
theorem retention (c n : Nat) :
    publish c n = ⟨⟨n, decide (c < n)⟩, List.range' (n - c + 1) (min n c)⟩ := by
  induction n with
  | zero => simp [publish]
  | succ n ih =>
    have extend : List.range' (n - c + 1) (min n c) ++ [n + 1] =
        List.range' (n - c + 1) (min n c + 1) := by
      rw [List.range'_1_concat, show n - c + 1 + min n c = n + 1 by omega]
    simp only [publish, ih, append, extend, List.length_range', List.drop_range', Nat.mul_one]
    have lost : (decide (c < n) || decide (0 < min n c + 1 - c)) = decide (c < n + 1) := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true]
      simp only [decide_eq_true_eq]
      omega
    rw [lost, show n - c + 1 + (min n c + 1 - c) = n + 1 - c + 1 by omega,
      show min n c + 1 - (min n c + 1 - c) = min (n + 1) c by omega]

theorem snapshot_cursor (c n : Nat) :
    (publish c n).snapshot.through = n ∧ (publish c n).retained.length = min n c := by
  simp [retention]

theorem history_lost_iff (c n : Nat) :
    (publish c n).snapshot.historyLost = true ↔ (publish c n).retained.length < n := by
  simp only [retention, List.length_range', decide_eq_true_eq]
  omega

@[coder_level 0] inductive Reply
  | gap (through : Nat)
  | batch (cursor : Nat) (events : List Nat)

-- The floor is an exclusive cursor, not the first retained sequence.
@[coder_level 1] def read (p : Producer) (after limit : Nat) : Reply :=
  let n := p.snapshot.through
  let floor := n - p.retained.length
  if n < after ∨ after < floor then .gap n
  else
    let events := (p.retained.drop (after - floor)).take limit
    .batch (after + events.length) events

@[coder_level 1] theorem gap_iff (p : Producer) (a l : Nat) :
    read p a l = .gap p.snapshot.through ↔
    p.snapshot.through < a ∨ a < p.snapshot.through - p.retained.length := by
  simp only [read]
  split <;> simp_all

theorem read_contiguous (c n a l : Nat) (available : n - c ≤ a) (published : a ≤ n) :
    read (publish c n) a l = .batch (a + min l (n - a)) (List.range' (a + 1) (min l (n - a))) := by
  have floor : n - min n c = n - c := by omega
  have window : ¬ (n < a ∨ a < n - c) := by omega
  simp only [read, retention, List.length_range', floor, ite_eq_right window, List.length_take,
    List.length_drop, show min n c - (a - (n - c)) = n - a by omega]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_range']
    omega
  · intro i hi hj
    rw [List.getElem_take, List.getElem_drop, List.getElem_range', List.getElem_range']
    simp only [Nat.one_mul]
    omega

theorem batch_bounds (c n a l cursor : Nat) (events : List Nat)
    (ok : read (publish c n) a l = .batch cursor events) :
    events.length ≤ l ∧ cursor = a + events.length ∧ cursor ≤ n ∧
    ∀ i (h : i < events.length), events[i] = a + 1 + i := by
  have valid := mt (gap_iff (publish c n) a l).mpr (by rw [ok]; simp)
  simp only [retention, List.length_range'] at valid
  rw [read_contiguous c n a l (by omega) (by omega)] at ok
  cases ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_range']; omega
  · rw [List.length_range']
  · omega
  · intro i h
    rw [List.getElem_range', Nat.one_mul]

theorem snapshot_read (c n l : Nat) :
    read (publish c n) (publish c n).snapshot.through l = .batch n [] := by
  rw [(snapshot_cursor c n).1, read_contiguous c n n l (by omega) (by omega)]
  simp

@[coder_level 0] structure Poll where
  after : Nat
  limit : Nat

@[coder_level 1] def fanout (p : Producer) (requests : List Poll) : List Reply :=
  requests.map fun q => read p q.after q.limit

@[coder_level 1] theorem fanout_independent (p : Producer) (before rest : List Poll) (q : Poll) :
    fanout p (before ++ q :: rest) =
      fanout p before ++ read p q.after q.limit :: fanout p rest := by
  simp [fanout]

-- Execution supplies its own state transitions. No reply is an input to one.
@[coder_level 1] inductive Action (α : Type)
  | publish (advance : α → α)
  | poll (requests : List Poll)

@[coder_level 3] def serve {α : Type} (c : Nat) (x : α) (p : Producer) : List (Action α) → (α × Producer) × List Reply
  | [] => ((x, p), [])
  | .publish f :: rest => serve c (f x) (append c p) rest
  | .poll qs :: rest =>
    let result := serve c x p rest
    (result.1, fanout p qs ++ result.2)

@[coder_level 0] def advances {α : Type} (actions : List (Action α)) : List (α → α) :=
  actions.filterMap fun | .publish f => some f | .poll _ => none

@[coder_level 3] theorem noninterference {α : Type} (c n : Nat) (x : α) (actions : List (Action α)) :
    (serve c x (publish c n) actions).1 =
      ((advances actions).foldl (fun y f => f y) x, publish c (n + (advances actions).length)) := by
  induction actions generalizing x n with
  | nil => rfl
  | cons action rest ih =>
    cases action with
    | poll qs => simpa [serve, advances] using ih n x
    | publish f =>
      simpa [serve, advances, Nat.add_assoc, Nat.add_comm 1, publish] using ih (n + 1) (f x)

@[coder_level 1] def row (c : Nat) (p : Producer) (a : Nat) : List Nat :=
  let s := p.snapshot
  let fields := [c, s.through, a, s.historyLost.toNat]
  match read p a 2 with
  | .gap _ => fields ++ [1, 0, 0, 0, 0]
  | .batch cursor events => fields ++ [0, cursor, events.length,
      events.head?.getD 0, events.getLast?.getD 0]

end Coder.ScopeProducer

def Coder.scopeProducer : List (List Nat) :=
  [1, 3, 8].flatMap fun c =>
    [0, 1, 4, 8].flatMap fun n =>
      let p := ScopeProducer.publish c n
      [0, 1, 3, 8, 9].map (ScopeProducer.row c p)
