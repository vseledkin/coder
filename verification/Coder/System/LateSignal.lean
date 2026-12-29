import Coder.System.RouteCases
import Coder.System.InputSource

/-! An inhibitor may arrive after posting but before the decision. Keep
that order in the execution. Commutation below concerns only the Session
endpoint, not the order of host callbacks, polls, or physical effects. -/
namespace Coder.System.LateSignal
open Session Handles Route PendingInputs

variable {c : Config} {i : Nat} {s p : State} {r : Reply} {f : Frame}

@[coder_level 2] theorem latch (c : Config) (p : State) (r : Receipt) (xs ys : List Input) :
    Runs c (posted c (latched p xs) r) (ys.map Input.event) (posted c (latched p (xs ++ ys)) r) ∧
    (posted c (latched p (xs ++ ys)) r).bill = (posted c (latched p xs) r).bill ∧
    (posted c (latched p (xs ++ ys)) r).goal = (posted c (latched p xs) r).goal := by
  refine ⟨(endpoint c _ _ _).mpr ?_,rfl,rfl⟩
  simp [latched,posted,Bool.or_assoc]

@[coder_level 3] theorem change (w : Window c i s p r f) (u : Reply) : Window c i s p u f := by
  cases w with
  | first _ ok sent start => exact .first _ ok sent start
  | next _ prev path go => exact .next _ prev path go

-- Both inhibit the next send. The history does not retroactively cancel
-- the already issued request or force the caller to re-post its charge.
@[coder_level 3] theorem after_post (w : Window c i s p r f) (ys : List Input) :
    let u := {r with signals := r.signals ++ ys}
    let t := posted c (latched p u.signals) r.receipt
    let key := fresh c s
    Window c i s p u f ∧
    Runs c s (.send key :: (r.signals.map Input.event ++ .post key r.receipt :: ys.map Input.event)) t ∧
    Reachable (machine c) t ∧ t.bill = Accounting.record s.bill r.receipt.call ∧
    t.goal = Goal.settle p.goal r.receipt.amount r.receipt.update ∧
    (∀ id extra, step c t (.post id extra) = none) ∧
    (ys ≠ [] → Blocked c t ∧ ∃ z, z ≠ .delivered ∧ RouteCases.Refused c i s p u f z) := by
  intro u t key
  obtain ⟨live,send,_⟩ := align w
  have later := change w u
  have before := (settlement c live send r.signals r.receipt).1
  have accounted := (settlement c live send u.signals r.receipt).2
  have trace : Runs c s (.send key :: (r.signals.map Input.event ++ .post key r.receipt :: ys.map Input.event)) t := by
    apply (cons_iff c _ _ _ _).mpr
    exact ⟨p,send,(inputs c p r.signals _ t).mpr ((cons_iff c _ _ _ _).mpr
      ⟨_,before,(latch c p r.receipt r.signals ys).1⟩)⟩
  refine ⟨later,trace,trace.reachable live,accounted.ledger,rfl,accounted.duplicate,?_⟩
  intro nonempty
  have existsInput : u.signals ≠ [] := by simp [u,nonempty]
  have no : (RouteCases.outcome c p u f).2 ≠ .delivered := fun yes =>
    existsInput (((Route.source later).2.2.2.2.2.2.2.mp yes).2.2.1)
  exact ⟨accounted.denied existsInput,_,no,RouteCases.refuse later rfl no⟩

end Coder.System.LateSignal
