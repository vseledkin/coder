import Coder.System.BranchDebt

/-! Serial selection, not the full application. An invalid proposal is a
visible stutter. A command verdict (including save failure) or a received
uncertain outcome is a processed event, not an invalid proposal. -/
namespace Coder.System.Ownership

@[coder_level 2] inductive Action where
  | edit (i : Intent)
  | rotate (policy : Option (Nat × Bool))
  | reserve (cap : Option Nat) (q : Question)
  | send (x : Exchange)
  | response (x : Exchange) (a : Outcome)
  | settle
  | branch (b : Binding) (generation : Nat)

@[coder_level 3] def attempt (s : State) : Action → Option State
  | .edit i => some (command s i)
  | .rotate policy => some (change s policy)
  | .reserve cap q => issue s cap q
  | .send x => launch s x
  | .response x a => observe s x a
  | .settle => post s
  | .branch b g => install s b g

@[coder_level 3] def next (s : State) (a : Action) : State := (attempt s a).getD s

-- An authority sampled before rotation cannot justify a wire send. Paying
-- a debt instead needs the retained source, never a new network grant.
@[coder_level 3] def Permit (s : State) : Action → Prop
  | .edit i => AccountedGoal.result s.goal (intent i) = .started →
      AccountedGoal.allowed s.goal.meter i.cap = true
  | .rotate _ => True
  | .reserve cap q => s.outstanding = none ∧ authority s.selection = some q.grant ∧
      AccountedGoal.allowed s.goal.meter cap = true ∧
      q.turn = ⟨s.goal.localState.owner,s.goal.localState.revision,s.goal.localState.run,
        s.goal.localState.issued + 1⟩
  | .send x => authority s.selection = some x.request.grant ∧
      ∃ p, s.outstanding = some p ∧ p.channel = .ready ∧ Current p x ∧ Bound s x.request
  | .response x _ => ∃ p, s.outstanding = some p ∧ p.channel = .waiting x ∧ Current p x
  | .settle => ∃ p r, s.outstanding = some p ∧ p.channel = .due r ∧
      Current p r.source ∧ r.stamp ∉ s.journal.map Answer.stamp ∧
      r.source.request.turn = Lifecycle.key s.goal.localState
  | .branch b _ => s.outstanding = none ∧ Separate s.selection.binding b

@[coder_level 3] theorem accepted {s t : State} (ok : Coherent s) {a : Action}
    (h : attempt s a = some t) : Permit s a ∧ Coherent t := by
  cases a with
  | edit i =>
    simp only [attempt,Option.some.injEq] at h; subst t
    exact ⟨fun run => AccountedGoal.admission _ (intent i) (.inl run),(edited ok i).1⟩
  | rotate policy => simp only [attempt,Option.some.injEq] at h; subst t; exact ⟨trivial,(renew ok policy).1⟩
  | reserve cap q =>
    obtain ⟨valid,idle,live,funds,_,_,turn⟩ := issued ok h
    exact ⟨⟨idle,live,funds,turn⟩,valid⟩
  | send x =>
    obtain ⟨p,e,c,_,cur,_⟩ := launched h
    obtain ⟨valid,_,_,live⟩ := waiting ok h
    exact ⟨⟨live,p,e,c,cur,by rw [cur.1]; exact (linked ok e).1⟩,valid⟩
  | response x a =>
    obtain ⟨p,_,e,c,_⟩ := observed h
    have cur := (linked ok e).2.2.2.2.2
    rw [c] at cur
    exact ⟨⟨p,e,c,cur⟩,(recorded ok h).1⟩
  | settle =>
    obtain ⟨valid,_,_,p,r,e,c,eq,fresh,_⟩ := posted ok h
    have l := linked ok e
    have cur := l.2.2.2.2.2
    rw [c] at cur
    exact ⟨⟨p,r,e,c,cur.1,fresh,by rw [eq,l.1.2.2.1]⟩,valid⟩
  | branch b g =>
    have valid := (child ok h).1
    simp [attempt,install] at h
    exact ⟨h.1,valid⟩

@[coder_level 3] def machine (sel : Selection) : Machine State (Action × Bool) where
  init s := s = initial sel
  valid := Coherent
  step s e t := e.2 = (attempt s e.1).isSome ∧ t = next s e.1
  permitted s e := if e.2 then Permit s e.1 else attempt s e.1 = none

@[coder_level 3] theorem safe (sel : Selection) : Safe (machine sel) := by
  constructor
  · intro s h; change s = initial sel at h; subst s; exact start sel
  · rintro s ⟨a,b⟩ t ok step
    change b = (attempt s a).isSome ∧ t = next s a at step
    obtain ⟨rfl,rfl⟩ := step
    cases h : attempt s a with
    | none => simpa [machine,next,h] using (show Coherent s from ok)
    | some u => simpa [machine,next,h] using accepted ok h

@[coder_level 3] theorem reachable (sel : Selection) (xs : List Action) :
    Reachable (machine sel) (xs.foldl next (initial sel)) := by
  suffices ∀ s, Reachable (machine sel) s → Reachable (machine sel) (xs.foldl next s) from
    this _ (.start rfl)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro s h
    exact ih (next s a) (.next (e := (a,(attempt s a).isSome)) h ⟨rfl,rfl⟩)

end Coder.System.Ownership
