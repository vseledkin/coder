import Coder.System.Levels
/- The standalone runner must take the lock before it attempts to load
   metadata. A failed load can write a diagnostic, never a new transcript. -/
namespace Coder.Startup

@[coder_level 0] inductive Result | accepted | invalid | busy
  deriving DecidableEq

@[coder_level 1] def openTask (busy valid : Bool) : Result :=
  if busy then .busy else if valid then .accepted else .invalid

@[coder_level 1] structure Disk (α : Type) where
  data : α
  diagnostic : Bool

-- The caller supplies the saved contents and the proposed next state.
@[coder_level 1] def commit (d : Disk α) (next : α) : Result → Disk α
  | .busy => d
  | .invalid => {d with diagnostic := true}
  | .accepted => {d with data := next}

@[coder_level 1] theorem busy_untouched (d : Disk α) (next : α) (valid : Bool) :
    commit d next (openTask true valid) = d := rfl

@[coder_level 1] theorem diagnostic_only (d : Disk α) (next : α) :
    commit d next (openTask false false) = {d with diagnostic := true} := rfl

@[coder_level 1] theorem failed_attempts_preserve (d : Disk α) (attempts : List (Result × α))
    (h : ∀ a ∈ attempts, a.1 ≠ .accepted) :
    (attempts.foldl (fun old a => commit old a.2 a.1) d).data = d.data := by
  induction attempts generalizing d with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by intro b hb; exact h b (by simp [hb]))]
    have denied := h a (by simp)
    cases e : a.1 <;> simp_all [commit]

-- While the foreground session is locked, refresh shares ownership. A
-- descriptor inherited by an unrelated child is never a session owner.
@[coder_level 1] structure Lease where
  owners : Nat
  copies : Nat
  held : Bool

@[coder_level 1] def beginLease (owners copies : Nat) : Lease :=
  ⟨owners, copies, decide (0 < owners)⟩

@[coder_level 0] inductive Action | share | release | inherit | closeCopy

@[coder_level 1] def step (s : Lease) : Action → Lease
  | .share => if s.held then {s with owners := s.owners + 1} else s
  | .release => ⟨s.owners - 1, s.copies, if s.owners ≤ 1 then false else s.held⟩
  | .inherit => {s with copies := s.copies + 1}
  | .closeCopy => {s with copies := s.copies - 1}

@[coder_invariant, coder_level 1] def valid (s : Lease) := s.held = decide (0 < s.owners)

@[coder_level 1] theorem preserves (s : Lease) (a : Action) (h : valid s) : valid (step s a) := by
  cases a <;> unfold valid at h ⊢ <;> simp [step] <;> grind

@[coder_level 1] theorem valid_history (n k : Nat) (es : List Action) :
    valid (es.foldl step (beginLease n k)) := by
  suffices ∀ s, valid s → valid (es.foldl step s) from this _ rfl
  induction es with
  | nil => exact fun _ h => h
  | cons a es ih => exact fun s h => ih _ (preserves s a h)

@[coder_level 1] theorem released (n k : Nat) :
    (List.replicate n Action.release).foldl step (beginLease n k) = beginLease 0 k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have eq : step (beginLease (n+1) k) .release = beginLease n k := by
      cases n <;> simp [step, beginLease]
    rw [eq, ih]

@[coder_level 1] theorem refresh (s : Lease) (h : s.held = true) (v : valid s) :
    step (step s .share) .release = s := by
  unfold valid at v
  have pos : 0 < s.owners := by grind
  simp [step, h, Nat.ne_of_gt pos]
  rw [← h]

@[coder_level 0] def available (s : Lease) := !s.held

@[coder_level 1] def moveToTrash (busy confirmed : Bool) :=
  confirmed && match openTask busy true with
    | .accepted => true
    | _ => false

@[coder_level 1] theorem only_confirmed (busy confirmed : Bool) :
    moveToTrash busy confirmed = true ↔ busy = false ∧ confirmed = true := by
  cases busy <;> cases confirmed <;> decide

-- Failure accounting begins only after acquiring the lease and loading
-- prior state. A diagnostic on its own cannot stand in for the first input.
@[coder_level 1] structure Task where
  crashes : Nat := 0
  diagnostic : Bool := false
  transcript : Bool := false
  deriving DecidableEq

@[coder_level 0] inductive Attempt | busy | unreadable | failed | completed deriving DecidableEq

@[coder_level 1] def attempt (s : Task) : Attempt → Task
  | .busy => s
  | .unreadable => {s with diagnostic := true}
  | .failed => {s with diagnostic := true, crashes := s.crashes + 1}
  | .completed => {s with transcript := true}

@[coder_level 1] theorem only_loaded_failures (s : Task) (xs : List Attempt) :
    (xs.foldl attempt s).crashes = s.crashes + xs.count .failed := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp [ih, attempt] <;> omega

@[coder_level 1] theorem retry_keeps_input (s : Task) (xs : List Attempt)
    (h : Attempt.completed ∉ xs) :
    (xs.foldl attempt s).transcript = s.transcript := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2]
    cases x <;> simp_all [attempt]

@[coder_level 1] theorem busy_no_effect (s : Task) : attempt s .busy = s := rfl

@[coder_level 1] def taskRuns : List (List Nat) :=
  [false,true].flatMap fun structured =>
    let events := [Attempt.busy, .failed, .failed, .completed, .failed]
    let states := events.scanl attempt {}
    (events.zip states.tail).zipIdx.map fun ((event,s),i) =>
      let code := match event with
        | .busy => 2
        | .completed => 0
        | _ => 1
      [structured.toNat,i,code,s.crashes,s.diagnostic.toNat,s.transcript.toNat]

end Coder.Startup
