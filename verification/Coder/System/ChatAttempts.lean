import Coder.System.RequestPin
import Coder.System.Refinement

/-! Streaming Chat with a saved static key, no summary, one options
fallback, and only advised 503s in the retry layer. A script entry supplies
an outcome and a replacement key at the peer barrier *if* sent. A refused
selection is visible to the local trace but has no peer and no replacement. -/
namespace Coder.System.ChatAttempts

@[coder_level 0] inductive Reply | server | unsupported | success
  deriving DecidableEq

@[coder_level 1] structure Barrier where
  reply : Reply
  after : Nat

@[coder_level 1] structure Post where
  key : Nat
  barrier : Barrier

@[coder_level 1] structure Line where
  options : Bool
  peer : Option Post
  retry : Bool

@[coder_level 1] structure State where
  key : Nat
  options : Bool := true
  first : Option Nat := none
  left : Nat
  stopped : Bool := false

@[coder_level 1] def start (limit key : Nat) : State := {key,left := limit}

@[coder_level 1] def pin (s : State) : RequestPin.State := ⟨s.first.map .key,false⟩
@[coder_level 1] def sample (s : State) : RequestPin.Sample := ⟨some (.key s.key),none⟩

@[coder_level 2] def admit (s : State) : Bool :=
  decide (RequestPin.step (pin s) (sample s) =
    some (⟨some (.key s.key),false⟩,.dispatch (.key s.key) (some s.key)))

@[coder_level 2] theorem grant (s : State) : admit s = true ↔ s.first = none ∨ s.first = some s.key := by
  rw [admit,decide_eq_true_eq,RequestPin.dispatch]
  cases eq : s.first <;> simp [pin,sample,RequestPin.Token,eq]

@[coder_level 2] def again (s : State) : Bool :=
  decide (Retry.next .server (decide (0 < s.left)) false true false false = .request)

@[coder_level 1] theorem retry_iff (s : State) : again s = true ↔ 0 < s.left := by
  by_cases h : 0 < s.left <;> simp only [again,h] <;> decide

@[coder_level 2] def fallback (s : State) : Bool :=
  RequestPin.fallback false true s.options true false true

@[coder_level 1] theorem fallback_iff (s : State) : fallback s = true ↔ s.options = true := by
  simp [fallback,RequestPin.fallback]

@[coder_level 2] def send (limit : Nat) (s : State) (b : Barrier) : Line × State :=
  let posted := some (Post.mk s.key b)
  let stop : State := {s with key := b.after, first := some s.key, stopped := true}
  match b.reply with
  | .success => (⟨s.options,posted,false⟩,stop)
  | .server => if again s then (⟨s.options,posted,true⟩,
        {s with key := b.after,first := some s.key,left := s.left-1})
      else (⟨s.options,posted,false⟩,stop)
  | .unsupported => if fallback s then
        (⟨s.options,posted,false⟩,{key := b.after,first := some s.key,left := limit,options := false})
      else (⟨s.options,posted,false⟩,stop)

@[coder_level 2] def attempt (limit : Nat) (s : State) (b : Barrier) : Line × State :=
  if admit s then send limit s b else (⟨s.options,none,false⟩,{s with stopped := true})

@[coder_level 3] def Step (limit : Nat) (s : State) (l : Line) (t : State) : Prop :=
  s.stopped = false ∧ ∃ b, attempt limit s b = (l,t)

@[coder_level 2] def fuel (limit : Nat) (s : State) : Nat :=
  if s.stopped then 0 else (if s.options then limit+1 else 0) + s.left+1

@[coder_invariant, coder_level 3] def Valid (limit : Nat) (s : State) : Prop :=
  s.left ≤ limit ∧ (s.first = none → s.left = limit)

@[coder_level 3] def Allowed (s : State) (l : Line) : Prop :=
  s.stopped = false ∧ l.options = s.options ∧
  match l.peer with
  | none => l.retry = false ∧ ∃ old, s.first = some old ∧ old ≠ s.key
  | some p => p.key = s.key ∧ (s.first = none ∨ s.first = some p.key) ∧
    (l.retry = true ↔ p.barrier.reply = .server ∧ 0 < s.left)

@[coder_level 3] def system (limit key : Nat) : Machine State Line :=
  ⟨(· = start limit key),Step limit,Valid limit,Allowed⟩

variable {s t : State} {l : Line} {n k : Nat}

@[coder_level 3] theorem preserve (v : Valid n s) (h : Step n s l t) :
    Allowed s l ∧ Valid n t ∧ fuel n t < fuel n s := by
  obtain ⟨open',b,hit⟩ := h
  have cap := v.1
  rw [attempt] at hit
  split at hit
  next ok =>
    have auth := (grant s).mp ok
    cases hr : b.reply <;> simp only [send,hr,retry_iff,fallback_iff] at hit
    all_goals
      repeat' split at hit
      all_goals
        cases hit
        simp [Allowed,Valid,fuel,open',hr,auth,cap]
        all_goals first | omega | (split <;> omega)
  next no =>
    cases hit
    rw [grant] at no
    obtain ⟨old,eq⟩ := Option.ne_none_iff_exists'.mp (fun eq => no (.inl eq))
    have different : old ≠ s.key := by intro h; exact no (.inr (h ▸ eq))
    exact ⟨⟨open',rfl,rfl,old,eq,different⟩,v,by simp [fuel,open']⟩

@[coder_level 3] theorem safe (n k : Nat) : Safe (system n k) := by
  constructor
  · rintro s (rfl : s = _); exact ⟨Nat.le_refl _,fun _ => rfl⟩
  · intro s l t v h
    obtain ⟨a,b,_⟩ := preserve v h
    exact ⟨a,b⟩

end Coder.System.ChatAttempts
