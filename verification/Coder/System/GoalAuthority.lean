import Coder.System.BusyGoal

/-! Run-scoped busy control. A live identity is minted at the committed start,
not by parsing text or by loading a goal. Its copies may outlive settlement,
parking, cancellation, or each other. Equality abstracts allocation identity
while a copy is retained, not a comparison of serialized data. Direct local
commands in this model already passed origin checks under the writer lease. -/
namespace Coder.System.Goal
open Lifecycle AccountedGoal

@[coder_level 0] structure Token where
  owner : Nat
  revision : Nat
  run : Nat
  deriving DecidableEq

@[coder_level 1] def identity (l : Lifecycle.State) : Token := ⟨l.owner,l.revision,l.run⟩

@[coder_level 2] structure Driver where
  book : Joint
  slot : Option Token := none

@[coder_level 2] inductive Input where
  | work (a : Proposal)
  | delayed (seen : Token) (v : BusyGoal.Verb) (locked : Bool) (checks : Checks)

@[coder_invariant, coder_level 3] def Bound (i : Nat) (s : Driver) : Prop :=
  AccountedGoal.Valid i s.book ∧ ∀ k, s.slot = some k → k = identity s.book.localState

@[coder_level 1] def fromDisk (a : Proposal) : Bool :=
  match a.event with | .reopen => true | _ => false

-- The new slot is computed from the actual command outcome. A failed edit
-- without a reload preserves the current slot. A reload never imports one.
@[coder_level 3] def commit (s : Driver) (a : Proposal) (consume : Bool) : Driver :=
  let t := advance s.book a
  let slot := if result s.book a == .started then some (identity t.localState)
    else if consume || fromDisk a || s.book.localState.revision != t.localState.revision
      then none else s.slot
  ⟨t,slot⟩

@[coder_level 2] def admits (s : Driver) (k : Token) (locked : Bool) :=
  locked && !s.book.localState.pending && !active s.book.localState && s.slot == some k

@[coder_level 2] def commandFor (v : BusyGoal.Verb) (x : Checks) : Proposal :=
  ⟨none,.command v.cmd x⟩

@[coder_level 3] def route (s : Driver) : Input → Option (Proposal × Bool)
  | .work a => some (a,false)
  | .delayed k v locked x =>
    if admits s k locked then some (commandFor v x,true) else none

@[coder_level 3] def step (s : Driver) (e : Input) :=
  match route s e with | none => s | some (a,b) => commit s a b

@[coder_level 2] def initial (i : Nat) : Driver := ⟨AccountedGoal.start i,none⟩
@[coder_level 3] def execute (s : Driver) (xs : List Input) := xs.foldl step s

@[coder_level 3] def script (s : Driver) : List Input → List Proposal
  | [] => []
  | e :: es => ((route s e).map Prod.fst).toList ++ script (step s e) es

@[coder_level 3] theorem projection (s : Driver) (xs : List Input) :
    (execute s xs).book = (script s xs).foldl advance s.book := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    change (execute (step s e) es).book = _
    rw [ih,script,List.foldl_append]
    congr 1
    unfold step
    cases route s e <;> rfl

@[coder_level 2] theorem started (s : Joint) (a : Proposal) (h : result s a = .started) :
    Explicit (authorize s.meter a) ∧ allowed s.meter a.cap ∧
    (advance s a).localState.run = s.localState.run + 1 ∧ active (advance s a).localState := by
  have budget := admission s a (.inl h)
  simp only [result,advance,Lifecycle.next] at h ⊢
  cases ev : authorize s.meter a with
  | command c x =>
    rw [ev] at h
    change (command s.localState c x).1 = .started at h
    have ver := versions s.localState c x
    have explicit := (start_authority s.localState c x h).2.2.2
    refine ⟨?_,budget,?_,(ver.2.2 h).1⟩
    · cases c with
      | edit t => cases t <;> simp_all [Explicit]
      | _ => simp_all [Explicit]
    · have one : (command s.localState c x).2.run = s.localState.run +
          (decide ((command s.localState c x).1 = .started)).toNat := ver.1
      rw [h] at one
      exact one
  | _ => rw [ev] at h; simp [Lifecycle.apply,send,receive,park] at h; grind

variable {i : Nat} {s : Driver}

@[coder_level 3] theorem committed (ok : Bound i s) (a : Proposal) (b : Bool) :
    Bound i (commit s a b) := by
  refine ⟨AccountedGoal.preserve ok.1 a,?_⟩
  intro k h
  have g := Lifecycle.preserve decode ok.1.1 (authorize s.book.meter a)
  simp only [commit,beq_iff_eq] at h ⊢
  split at h
  · exact (Option.some.inj h).symm
  · rename_i no
    split at h
    · contradiction
    · rename_i stays
      have rev : s.book.localState.revision = (advance s.book a).localState.revision := by
        simp at stays; exact stays.2
      have runs : (advance s.book a).localState.run = s.book.localState.run :=
        Classical.byContradiction fun diff => no (g.2.2.1 diff).2
      rw [ok.2 _ h]
      unfold identity; rw [rev,runs]; exact congrArg (fun o => Token.mk o _ _) g.2.1.1

@[coder_level 3] theorem preserve (ok : Bound i s) (e : Input) : Bound i (step s e) := by
  unfold step
  cases route s e with
  | none => exact ok
  | some pair => exact committed ok _ _

@[coder_level 3] theorem history (ok : Bound i s) (xs : List Input) :
    let u := execute s xs
    let es := events s.book (script s xs)
    let rs := replies decode s.book.localState es
    Bound i u ∧ u.book.localState = Lifecycle.run decode s.book.localState es ∧
      Advances s.book.localState u.book.localState ∧ (rs.map Reply.key).Nodup ∧
      (∀ r ∈ rs, r.key.owner = i) ∧
      u.book.meter.bill = (rs.map fun r => r.payload.call).foldl Accounting.record s.book.meter.bill ∧
      s.book.meter.retired ≤ u.book.meter.retired := by
  intro u es rs
  constructor
  · unfold u
    clear rs es u
    induction xs generalizing s with
    | nil => exact ok
    | cons e es ih => exact ih (preserve ok e)
  · unfold u; rw [projection]
    have k := AccountedGoal.history ok.1 (script s xs)
    exact ⟨(AccountedGoal.project ok.1 _).1,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2.1,k.2.2.2.2.2.1⟩

end Coder.System.Goal
