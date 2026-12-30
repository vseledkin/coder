import Coder.System.PendingRekey
import Coder.System.OwnerSelection

/-! Commuting square for a paid answer in the single goal-update profile.
The upper edge (live posting) is a specification path, never a write to the
interrupted parent. The child retains the historical answer, not the volatile
update as a new objective. Origin binding and normalized bytes are inputs. -/
namespace Coder.System.Ownership
open Recovery (Job Cut interrupt)

@[coder_level 3] def Reserved (s : State) (j : Job) (r : Answer) : Prop :=
  (∃ p, s.outstanding = some p ∧ p.channel = .due r) ∧
  j.config.owner = s.selection.binding.root.record ∧
  j.base.generation = s.selection.checkpoint ∧ j.source.bill = s.goal.meter.bill ∧
  j.stamp = r.stamp ∧ j.receipt = r.payload

-- Supply the child-local generation after the initial save, before merge.
-- The actual stamp, posting and checkpoint are selected by the historical
-- loader. The answer journal and current-goal partition are reconstructed
-- from the common pre-charge prefix, not added to the loaded bill again.
@[coder_level 3] def inherited (s : State) (b : Binding) (r : Answer)
    (h : PendingRekey.History) : State :=
  let meter := {s.goal.meter with
    bill := h.bill
    retired := s.goal.meter.retired + (Lifecycle.used s.goal.localState + r.payload.amount.getD 0)}
  ⟨⟨b,h.transcript.generation,0,none⟩,⟨{owner := b.root.record},meter⟩,s.journal ++ [r],none⟩

variable {s : State} {j : Job} {r : Answer} {b : Binding}

@[coder_level 3] theorem square (ok : Coherent s) (due : Reserved s j r)
    (apart : Separate s.selection.binding b) (k : Cut) (g : Nat) :
    let image := PendingRekey.fork (interrupt j k) (Image.capture j) g
    let t := inherited s b r image.2
    image.1 = (interrupt j k,Image.capture j) ∧
    image.2.billing.last = some r.stamp ∧ image.2.billing.entries = 1 ∧
    t.selection.checkpoint = g + (k != .merged).toNat ∧
    ∃ u, post s = some u ∧ install u b t.selection.checkpoint = some t ∧
      Coherent t ∧ t.goal.meter.bill = u.goal.meter.bill ∧
      t.goal.localState.goal = none ∧ t.outstanding = none ∧ authority t.selection = none ∧
      t.journal = s.journal ++ [r] ∧ (∀ cap q, issue t cap q = none) := by
  intro image t
  obtain ⟨⟨p,e,c⟩,_,_,bill,stamp,payload⟩ := due
  let u : State := {s with
    goal := AccountedGoal.advance s.goal (entry r)
    journal := s.journal ++ [r], outstanding := none}
  have paid : post s = some u := by simp [post,e,c,u]
  obtain ⟨valid,idle,_,p',r',e',c',_,_,_,debit,units⟩ := posted ok paid
  rw [e] at e'; cases e'; rw [c] at c'; cases c'
  obtain ⟨frame,hist,_,last,_,count,_,_,_,_,repaired,gen,_⟩ := PendingRekey.accounting j k g
  rw [bill,payload,← debit] at hist
  rw [stamp] at last
  rw [repaired] at gen
  have retired : u.goal.meter.retired = s.goal.meter.retired := by
    simp only [u,AccountedGoal.advance,AccountedGoal.authorize,entry,AccountedGoal.impact]
    split <;> rfl
  have ordinary : u.goal.meter.ordinary = s.goal.meter.ordinary := by
    simp only [u,AccountedGoal.advance,AccountedGoal.authorize,entry,AccountedGoal.impact]
    split <;> rfl
  have same : inheritBook u b t.selection.checkpoint = t := by
    change image.2.bill = _ at hist
    simp only [inheritBook,Fork.branch,Lifetime.step,inherited,t,retired,ordinary,units,hist]
    rfl
  have forked : install u b t.selection.checkpoint = some t := by
    have sep : Separate u.selection.binding b := apart
    simp [install,idle,sep,same]
  obtain ⟨co,_,_,none,goal,policy,_,matchBill,_,deny,_⟩ := child valid forked
  exact ⟨frame,last,count,gen,u,paid,forked,co,matchBill,goal,none,policy,rfl,fun cap q => deny q cap⟩

end Coder.System.Ownership
