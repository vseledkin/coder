import Coder.System.Composition
import Coder.ScopeAttach

/-! A terminal link is never reused by another chat. We model one relay
loss at a time. A retry samples the close latch before pairing; the
returned relay samples it again before any history is released. A sample
does not cancel an already started syscall. An existing live relay can
still drain an End packet. -/
namespace Coder.System.Revoke

@[coder_level 0] inductive Phase | missing | pairing | connected
  deriving DecidableEq

@[coder_level 1] structure State where
  closed : Bool := false
  phase : Phase := .missing
  history : Nat := 0
  attempts : Nat := 0
  replayed : Nat := 0

@[coder_level 1] inductive Input
  | queue | close | lost | retry | paired (success : Bool)

@[coder_level 1] inductive Effect | quiet | launch | replay (count : Nat)
  deriving DecidableEq

-- The count abstracts a retained prefix without eviction, not visits or
-- the number of records a downstream viewer necessarily received.
@[coder_level 1] def advance (s : State) : Input → Effect × State
  | .close => (.quiet,{s with closed := true})
  | .queue => (.quiet,{s with history := s.history + 1})
  | .lost => (.quiet,{s with phase := .missing})
  | .retry => if s.phase = .missing && !s.closed then
      (.launch,{s with phase := .pairing,attempts := s.attempts + 1}) else (.quiet,s)
  | .paired ok => if s.phase ≠ .pairing then (.quiet,s)
    else if ok && !s.closed then
      (.replay s.history,{s with phase := .connected,replayed := s.replayed + s.history})
    else (.quiet,{s with phase := .missing})

@[coder_level 1] def next (s : State) (a : Input) := (advance s a).2

@[coder_level 1] def Allowed (s : State) : Effect → Prop
  | .quiet => True
  | .launch => s.closed = false ∧ s.phase = .missing
  | .replay n => s.closed = false ∧ s.phase = .pairing ∧ n = s.history

@[coder_level 1] theorem permits (s : State) (i : Input) : Allowed s (advance s i).1 := by
  cases i <;> simp [advance,Allowed] <;> split <;> simp_all <;> grind

@[coder_level 2] theorem revoked (s : State) (closed : s.closed = true) (xs : List Input) :
    let t := xs.foldl next s
    t.closed = true ∧ t.attempts = s.attempts ∧ t.replayed = s.replayed ∧
    ∀ a, (advance t a).1 = .quiet := by
  induction xs generalizing s with
  | nil =>
    refine ⟨closed,rfl,rfl,?_⟩
    intro a; cases a <;> simp [advance,closed] <;> split <;> rfl
  | cons a xs ih =>
    have progress : (next s a).closed = true ∧ (next s a).attempts = s.attempts ∧
        (next s a).replayed = s.replayed := by
      cases a <;> simp [next,advance,closed] <;> split <;> simp [closed]
    obtain ⟨live,tried,sent,quiet⟩ := ih _ progress.1
    exact ⟨live,tried.trans progress.2.1,sent.trans progress.2.2,quiet⟩

-- The execution grant cannot be supplied by an observer. A changed chat,
-- grant mismatch or newly installed hooks invalidates this link forever.
@[coder_level 3] def validate (s : State) (session owner : Nat) (launched bound : Bool)
    (grant : ScopeAttach.Grant) (noHooks : Bool) : State :=
  if session != owner || !ScopeAttach.allows launched bound grant || !noHooks
  then next s .close else s

@[coder_level 3] theorem no_transfer (s : State) (session owner : Nat) (launched bound : Bool)
    (grant : ScopeAttach.Grant) (noHooks : Bool)
    (bad : session ≠ owner ∨ ScopeAttach.allows launched bound grant = false ∨ noHooks = false)
    (xs : List Input) :
    let t := xs.foldl next (validate s session owner launched bound grant noHooks)
    t.closed = true ∧ t.attempts = s.attempts ∧ t.replayed = s.replayed ∧
    ∀ a, (advance t a).1 = .quiet := by
  have stop : validate s session owner launched bound grant noHooks = next s .close := by
    rcases bad with h|h|h <;> simp [validate,h]
  rw [stop]
  exact revoked _ rfl xs

@[coder_level 2] def row (cut : Nat) : List Nat :=
  let start := next {} .queue
  let lost := if cut == 1 then next start .close else start
  let pairing := next lost .retry
  let sampled := if cut == 2 then next pairing .close else pairing
  let t := next sampled (.paired true)
  let ended := decide (t.phase = .connected)
  [cut,t.closed.toNat,t.attempts,t.replayed + ended.toNat,(t.replayed != 0).toNat,ended.toNat]

@[coder_level 2] theorem witnesses : row 0 = [0,0,1,2,1,1] ∧ row 1 = [1,1,0,0,0,0] ∧
    row 2 = [2,1,1,0,0,0] := by decide

end Coder.System.Revoke

@[coder_level 2] def Coder.scopeRevoke := [0,1,2].map System.Revoke.row
