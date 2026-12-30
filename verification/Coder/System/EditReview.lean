import Coder.System.IdleEdit
import Coder.System.GoalAuthority

/-! Bind the edit decision to the writer before unlock. A reload never
confers permission, even if both writers have a completed goal. Plain
input has no Enter frame: its limit is the pre-unlock observation, not
when the bytes were typed. A real draw invalidates an older frame, but
an off-screen hit-test cannot change the badge. The epoch is a supplied
allocation identity: an open/reload or a new launch rotates it, publishing
a snapshot does not. The proof concerns the draw before key handling, not
the arrival time of bytes buffered by the terminal. -/
namespace Coder.System.IdleEdit.Review
open AccountedGoal Lifecycle

@[coder_level 1] inductive Frame where
  | layout
  | hidden
  | composer (columns : Nat) (status : Bool) (epoch : Nat)

@[coder_level 1] def paint (epoch : Nat) (was : Bool) : Frame → Bool
  | .layout => was
  | .hidden => false
  | .composer n done tag => decide (20 ≤ n) && done && decide (tag = epoch)

@[coder_level 2] theorem visible (epoch : Nat) (xs : List Frame) (hit : xs.foldl (paint epoch) false = true) :
    ∃ pre post n, xs = pre ++ .composer n true epoch :: post ∧ 20 ≤ n ∧ ∀ e ∈ post, e = .layout := by
  rw [← List.reverse_reverse xs] at hit ⊢
  generalize xs.reverse = ys at hit ⊢
  induction ys with
  | nil => contradiction
  | cons e ys ih =>
    rw [List.reverse_cons] at hit ⊢
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at hit
    cases e with
    | hidden => contradiction
    | composer n b tag =>
      simp [paint] at hit
      exact ⟨ys.reverse,[],n,by rw [hit.2,hit.1.2],hit.1.1,by simp⟩
    | layout =>
      obtain ⟨pre,post,n,h,w,only⟩ := ih hit
      exact ⟨pre,post ++ [.layout],n,by simp [h],w,by simp; grind⟩

@[coder_level 2] def approved (epoch : Nat) (before : Joint) (reloaded : Bool) (screen : Option (List Frame)) :=
  complete before && !reloaded && (screen.map (·.foldl (paint epoch) false)).getD true

@[coder_level 3] theorem authorized (epoch : Nat) (before now : Joint) (reloaded : Bool) (screen : Option (List Frame))
    (t : Text) (x : Checks) (cap : Option Nat) (p : Proposal)
    (sent : proposal now (approved epoch before reloaded screen) t x cap = some p)
    (go : result now p = .started) :
    complete before ∧ reloaded = false ∧ complete now ∧ allowed now.meter cap ∧ x.persist ∧
    (applyEdit now (approved epoch before reloaded screen) t x cap).meter.bill = now.meter.bill ∧
    ∀ xs, screen = some xs → ∃ pre post n, xs = pre ++ .composer n true epoch :: post ∧
      20 ≤ n ∧ ∀ e ∈ post, e = .layout := by
  obtain ⟨checked,status,spend,saved,bill⟩ := IdleEdit.launch _ _ _ _ _ _ sent go
  simp only [approved,Bool.and_eq_true,Bool.not_eq_true'] at checked
  refine ⟨checked.1.1,checked.1.2,status,spend,saved,bill,?_⟩
  rintro xs rfl
  exact visible epoch xs checked.2

@[coder_level 3] theorem changed (epoch : Nat) (before now : Joint) (screen : Option (List Frame))
    (t : Text) (x : Checks) (cap : Option Nat) (paid : complete now) :
    proposal now (approved epoch before true screen) t x cap = none ∧
    applyEdit now (approved epoch before true screen) t x cap = now := by
  simpa [approved] using refusal now t x cap paid

/-- Earlier frames may even have shown the right allocation; the last
    real draw wins. The stale command stutters even with no reload now. -/
@[coder_level 3] theorem replaced (before now : Joint) (epoch old : Nat) (stale : old ≠ epoch)
    (prior : List Frame) (n : Nat) (t : Text) (x : Checks) (cap : Option Nat) (paid : complete now) :
    let s := some (prior ++ [.composer n true old,.layout])
    proposal now (approved epoch before false s) t x cap = none ∧
    applyEdit now (approved epoch before false s) t x cap = now := by
  simpa [approved,List.foldl_append,paint,stale] using refusal now t x cap paid

end Coder.System.IdleEdit.Review
