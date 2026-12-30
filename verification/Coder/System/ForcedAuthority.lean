import Coder.System.ForcedGoal
namespace Coder.System.ForcedGoal
open ActiveReplay MultiWindow

@[coder_level 3] theorem mark (mode : Nat) :
    (readBefore mode).projected = 0 ∨ (readBefore mode).projected = 1 := by
  simp only [readBefore]; cases mode == 2 <;> decide

-- Factor out every dependency on the untrusted string and on the source
-- view. Non-text fields are computed only by the authority and ledger.
@[coder_level 3] theorem field (mode : Nat) (text : String) :
    install (overflow (readBefore mode)) text =
    {install (overflow (readBefore 0)) "" with
      projected := (readBefore mode).projected
      history := [.wrapped text,.marked,.call 1,.output 1 9 27]} := by
  rcases mark mode with h|h <;> simp only [install,overflow,h] <;> rfl

@[coder_level 3] theorem fixed :
    let c := install (overflow (readBefore 0)) ""
    let d := accept c 4 last .read
    let e := accept d 5 endBill (.update .complete)
    c.joint.localState.goal = some ⟨9,.active,some 300,123,1⟩ ∧
    d.history = c.history ++ [.call 4,.output 4 9 157] ∧
    e.joint.localState.goal = some ⟨9,.complete,some 300,184,3⟩ ∧
    e.postings.map Prod.fst = [1,3,4,5] ∧ e.joint.meter.bill.calls = 4 := by decide +kernel
@[coder_level 2] def Related (a b : State) : Prop :=
  a.joint = b.joint ∧ a.postings = b.postings

@[coder_level 3] theorem same {a b : State} (h : Related a b) (n : Nat) (r : Session.Receipt)
    (u : GoalBatch.Call) :
    Related (accept a n r u) (accept b n r u) ∧
    ∃ tail, (accept a n r u).history = a.history ++ tail ∧
            (accept b n r u).history = b.history ++ tail := by
  simp only [accept,h.1]
  split
  · exact ⟨h,[],by simp,by simp⟩
  · simp only [Related,h.2,List.append_assoc]; exact ⟨⟨trivial,trivial⟩,_,rfl,rfl⟩
@[coder_level 2] def Outcome (c : State) : Prop :=
  let d := accept c 4 last .read
  let e := accept d 5 endBill (.update .complete)
  c.joint.localState.goal = some ⟨9,.active,some 300,123,1⟩ ∧
  d.history = c.history ++ [.call 4,.output 4 9 157] ∧
  e.joint.localState.goal = some ⟨9,.complete,some 300,184,3⟩ ∧
  e.postings.map Prod.fst = [1,3,4,5] ∧ e.joint.meter.bill.calls = 4

@[coder_level 3] theorem simulation {c b : State} (h : Related c b) (out : Outcome b) : Outcome c := by
  obtain ⟨rel,tail,l,r⟩ := same h 4 last .read
  have both := (same rel 5 endBill (.update .complete)).1
  unfold Outcome at *; dsimp only at out ⊢
  have ends := List.append_cancel_left (r.symm.trans out.2.1)
  exact ⟨by rw [h.1]; exact out.1, l.trans (congrArg _ ends), by rw [both.1,both.2]; exact out.2.2⟩

@[coder_level 3] theorem trusted (mode : Nat) (text : String) :
    let c := install (overflow (readBefore mode)) text
    view c = [.wrapped text,.marked,.call 1,.output 1 9 27] ∧ Outcome c := by
  intro c; constructor
  · unfold c; rw [field]; rcases mark mode with h|h <;> rw [h] <;> rfl
  · apply simulation (b := install (overflow (readBefore 0)) "")
    · unfold c; rw [field mode text]; exact ⟨rfl,rfl⟩
    · exact fixed
end Coder.System.ForcedGoal
