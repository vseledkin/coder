import Coder.System.EditorPromptHistory

/-! Reach the complete suffix by both routes and check observations hidden
by the aggregate charge. The prompt is repaired only in the failure case. -/
namespace Coder.System.EditorWitness
open EditorPayment EditorPaidReplay SigilEditorRenewal

@[coder_level 1] def big : Option Nat := some 46875000
@[coder_level 2] def held (m : SigilHosts.Mode) (c : Option Nat) := (cue m c).getD {}
@[coder_level 2] def cut (m : SigilHosts.Mode) (c : Option Nat) := interrupt lease (held m c)
@[coder_level 2] def job (m : SigilHosts.Mode) (c : Option Nat) := (ready (cut m c) c 4).getD {}
@[coder_level 2] def final (m : SigilHosts.Mode) (bad : Bool) :=
  let t := (prompt m (cut m big) big 4 bad).getD (99,{})
  let a := (probe lease t.2).2
  if bad then ((prompt m a big 5 false).getD (99,{})).2 else a

@[coder_level 4] theorem larger (m : SigilHosts.Mode) (bad : Bool) :
    Suffix m big (cut m big) (final m bad) 1 ∧
    (final m bad).log.usage.cost = 46875000 ∧ (final m bad).booked.length = 3 ∧
    ordinal (final m bad) = 2 ∧ rotations (final m bad).log = 1 ∧
    prompt m (final m bad) big 6 false = some (1,final m bad) := by
  refine ⟨?_,?_⟩
  · cases bad with
    | false =>
      have ok : prompt m (cut m big) big 4 false = some (0,((prompt m (cut m big) big 4 false).getD (99,{})).2) := by cases m <;> rfl
      exact .localProbe (.submit .empty ok)
    | true =>
      have bad : prompt m (cut m big) big 4 true = some (2,job m big) := by cases m <;> rfl
      have ok : prompt m (probe lease (job m big)).2 big 5 false = some (0,final m true) := by cases m <;> rfl
      exact .submit (.localProbe (.submit .empty bad)) ok
  · refine ⟨?_,?_,?_,?_,refused m 6 false ?_⟩ <;> cases m <;> cases bad <;> decide +kernel

@[coder_level 4] theorem joined (m : SigilHosts.Mode) (bad : Bool) :
    ∃ xs : List Pairing, xs.length = 3 ∧ (final m bad).debt = none ∧
      (final m bad).log.wire = xs.map Prod.fst ∧ (final m bad).booked = xs.map Prod.snd ∧
      (final m bad).log.usage = meter (xs.map Prod.snd) := by
  have hit : cue m big = some (held m big) := by cases m <;> rfl
  have act : (held m big).log.chat.pending.isSome := by cases m <;> rfl
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp act
  exact after_cancel hit (by cases m <;> rfl) hp (larger m bad).1

-- Only the replayed next input, not the two live tool notifications.
@[coder_level 2] def interleaved : SigilEditor.History :=
  [.user 3,.call .counter,.output (.count 1),.call .hold,.output .interrupted,.interrupted]
@[coder_level 2] def savedItems : SigilEditor.History :=
  [.user 3,.call .counter,.call .hold,.output (.count 1),.output .interrupted,.interrupted]
@[coder_level 4] theorem order (m : SigilHosts.Mode) (bad : Bool) :
    (cut m big).log.chat.saved = savedItems ∧ interleaved ≠ savedItems ∧
    ((final m bad).log.wire[1]?).map SigilEditor.Request.input =
      some (savedItems ++ [.user (if bad then 5 else 4)]) := by
  cases m <;> cases bad <;> exact ⟨rfl,by intro h; simp [interleaved,savedItems] at h,rfl⟩

-- Cache observability is finer than the row's cost/call fields.
@[coder_level 4] theorem cache (m : SigilHosts.Mode) (bad : Bool) :
    ((final m bad).booked.map fun r => (r.call.input,r.call.cached,r.call.output,r.cacheMeasured)) =
      [(40,8,2,true),(40,0,2,true),(40,0,2,true)] ∧
    (final m bad).booked.map Session.Receipt.sample =
      [some ⟨40,8,0,0⟩,some ⟨40,0,0,0⟩,some ⟨40,0,0,0⟩] ∧
    ((final m bad).booked.map fun r => (r.charge,r.quote)) =
      List.replicate 3 (some 15625000,some 15625000) ∧
    (final m bad).log.usage.cached = 8 := by
  cases m <;> cases bad <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Coder.System.EditorWitness
