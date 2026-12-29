import Coder.System.Footprint
import Coder.System.Lineage

/-! Extend the physical frames with the ghost book of fully merged charges.
Reads refer to the decision, its permission check and written values; copying
an unchanged projection is not a read. Fixed parameters are not mutable. -/
namespace Coder.System.LineageFrame
open Lineage Recovery Footprint
open Reservation (Phase)

@[coder_level 1] def reads : Action → List Field
  | .run a => Footprint.reads a
  | .repairLoss => [.mode,.origin,.billing,.diskPending]

@[coder_level 1] def writes : Action → List Field
  | .run a => Footprint.writes a
  | .repairLoss => [.origin,.billing]

/-- The ghost participant does not authorize its own debit. The ordinary
stamp and reserve validation read the prefix before the effect. -/
@[coder_level 1] def consults : Action → Bool
  | .run (.direct ..) | .run (.reserve ..) | .run (.settle _) | .run .recover => true
  | _ => false

@[coder_level 2] def added (o : Origin) (n : Node) : Action → Option Entry
  | .run (.direct _ _ r) => some ⟨o.stamp n.2.length,r.call⟩
  | .run (.settle b) => some ⟨b.stamp,b.receipt.call⟩
  | .run .recover => match n.1 with
    | .down j .. => some (Lineage.debit j)
    | _ => none
  | _ => none

variable (c : Session.Config) (o : Origin)

@[coder_level 2] def Effect (p : Phase) (a : Action) (q : Phase) : Prop := match a with
  | .run e => Footprint.Effect c p e q
  | .repairLoss => ∃ j d i, p = .down j .debited d i ∧ q = .down j .cleared (repair d) i

@[coder_level 3] theorem local_step {p a q} (hit : Step c o p a q) :
    Effect c p.1 a q.1 ∧ (∀ f, f ∉ writes a → Same c p.1 q.1 f) ∧
    q.2 = p.2 ++ (added o p a).toList ∧ (consults a = false → q.2 = p.2) := by
  cases hit with
  | @run p q a xs h =>
    obtain ⟨delta,keep⟩ := Footprint.local_step c o.supply h
    refine ⟨delta,keep,?_⟩
    cases a <;> cases p <;> simp [record,added,consults]
  | repairLoss =>
    refine ⟨⟨_,_,_,rfl,rfl⟩,?_,(List.append_nil _).symm,fun _ => rfl⟩
    intro f h; cases f <;> first | rfl | exact False.elim (h (by simp [writes]))

@[coder_level 3] theorem trace {p xs q} (run : Trace c o p xs q) (f : Field)
    (outside : ∀ a ∈ xs, f ∉ writes a) : Same c p.1 q.1 f := by
  induction run with
  | nil => cases f <;> rfl
  | @cons s a t xs v hit _ ih =>
    have next := ih (fun e h => outside e (List.mem_cons_of_mem a h))
    have now := (local_step c o hit).2.1 f (outside a (by simp))
    cases f <;> exact Eq.trans next now

@[coder_level 3] theorem owner {p xs q} (run : Trace c o p xs q) :
    config c q.1 = config c p.1 := by
  apply trace c o run .config
  intro a _
  cases a with
  | repairLoss => decide
  | run e => cases e <;> simp [writes,Footprint.writes,Footprint.debit] <;> split <;> simp

/-- A control replay needs the book only on a potentially participating
transition. In particular an already stopped reopen has no appended entry. -/
@[coder_level 3] theorem replay {p a q z} (hit : Step c o p a q)
    (agree : Agree c p.1 z.1 (reads a)) (history : consults a = true → z.2 = p.2) :
    ∃ w, Step c o z a w ∧ Agree c q.1 w.1 (writes a) ∧ added o z a = added o p a := by
  obtain ⟨z,ys⟩ := z
  cases hit with
  | @run p q a xs h =>
    obtain ⟨w,other,eq⟩ := Footprint.replay c o.supply h (z := z) agree
    refine ⟨_,.run other,eq,?_⟩
    cases a with
    | direct =>
      have same : ys = xs := history rfl
      simp only [added,same]
    | recover =>
      have m : mode z = mode p := agree.1
      have orig : Footprint.origin z = Footprint.origin p := agree.2.2.1
      cases p <;> cases z <;> simp [mode,Footprint.origin] at m orig <;> simp [added] <;> rw [orig.1]
    | _ => rfl
  | @repairLoss j d i xs =>
    have m : mode z = .down := agree.1
    cases z <;> simp [mode] at m
    rename_i j' k e i'
    have orig : some (j',k) = some (j,Cut.debited) := agree.2.1
    have bill : some e.billing = some d.billing := agree.2.2.1
    simp at orig bill
    obtain ⟨rfl,rfl⟩ := orig
    exact ⟨_,.repairLoss,⟨rfl,congrArg (fun b => some (Billing.clear b)) bill,trivial⟩,rfl⟩

end Coder.System.LineageFrame
