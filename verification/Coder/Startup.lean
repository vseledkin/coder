/- The standalone runner must take the lock before it attempts to load
   metadata. A failed load can write a diagnostic, never a new transcript. -/
namespace Coder.Startup

inductive Result | accepted | invalid | busy
  deriving DecidableEq

def openTask (busy valid : Bool) : Result :=
  if busy then .busy else if valid then .accepted else .invalid

structure Disk (α : Type) where
  data : α
  diagnostic : Bool

-- The caller supplies the saved contents and the proposed next state.
def commit (d : Disk α) (next : α) : Result → Disk α
  | .busy => d
  | .invalid => {d with diagnostic := true}
  | .accepted => {d with data := next}

theorem busy_untouched (d : Disk α) (next : α) (valid : Bool) :
    commit d next (openTask true valid) = d := rfl

theorem diagnostic_only (d : Disk α) (next : α) :
    commit d next (openTask false false) = {d with diagnostic := true} := rfl

theorem failed_attempts_preserve (d : Disk α) (attempts : List (Result × α))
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
structure Lease where
  owners : Nat
  copies : Nat
  held : Bool

def beginLease (owners copies : Nat) : Lease :=
  ⟨owners, copies, decide (0 < owners)⟩

inductive Action | share | release | inherit | closeCopy

def step (s : Lease) : Action → Lease
  | .share => if s.held then {s with owners := s.owners + 1} else s
  | .release => ⟨s.owners - 1, s.copies, if s.owners ≤ 1 then false else s.held⟩
  | .inherit => {s with copies := s.copies + 1}
  | .closeCopy => {s with copies := s.copies - 1}

def valid (s : Lease) := s.held = decide (0 < s.owners)

theorem preserves (s : Lease) (a : Action) (h : valid s) : valid (step s a) := by
  cases a <;> unfold valid at h ⊢ <;> simp [step] <;> grind

theorem valid_history (n k : Nat) (es : List Action) :
    valid (es.foldl step (beginLease n k)) := by
  suffices ∀ s, valid s → valid (es.foldl step s) from this _ rfl
  induction es with
  | nil => exact fun _ h => h
  | cons a es ih => exact fun s h => ih _ (preserves s a h)

theorem released (n k : Nat) :
    (List.replicate n Action.release).foldl step (beginLease n k) = beginLease 0 k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have eq : step (beginLease (n+1) k) .release = beginLease n k := by
      cases n <;> simp [step, beginLease]
    rw [eq, ih]

theorem refresh (s : Lease) (h : s.held = true) (v : valid s) :
    step (step s .share) .release = s := by
  unfold valid at v
  have pos : 0 < s.owners := by grind
  simp [step, h, Nat.ne_of_gt pos]
  rw [← h]

def available (s : Lease) := !s.held

def moveToTrash (busy confirmed : Bool) :=
  confirmed && match openTask busy true with
    | .accepted => true
    | _ => false

theorem only_confirmed (busy confirmed : Bool) :
    moveToTrash busy confirmed = true ↔ busy = false ∧ confirmed = true := by
  cases busy <;> cases confirmed <;> decide

end Coder.Startup
