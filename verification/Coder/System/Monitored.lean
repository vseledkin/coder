import Coder.System.BindingTrail
import Coder.System.OwnerFrames
import Coder.System.Provenance

/-! The monitor can deny a fork the selected writer alone would process.
A denied request is visible on the parent trace; only a genuine writer
decision has a Boolean acceptance label on the component projection. -/
namespace Coder.System.BindingTrail
open Ownership

@[coder_level 2] def verdict (p : Path) (a : Action) : Option Bool :=
  if fresh p a then some (attempt p.live a).isSome else none

@[coder_level 3] def monitored (sel : Selection) : Machine Path (Action × Option Bool) where
  init p := p = startAt sel
  valid := Valid
  step p e q := e.2 = verdict p e.1 ∧ q = advance p e.1
  permitted p e := match e.2 with
    | none => ∃ b n, e.1 = .branch b n ∧ b ∈ p.used
    | some b => fresh p e.1 = true ∧ (machine sel).permitted p.live (e.1,b)

@[coder_level 3] def writer (sel : Selection) : Projection (monitored sel) (machine sel) where
  state := Path.live
  event e := e.2.map fun b => (e.1,b)
  start := by intro p h; change p = startAt sel at h; subst p; rfl
  simulate := by
    rintro p ⟨a,b⟩ q step
    change b = verdict p a ∧ q = advance p a at step
    obtain ⟨rfl,rfl⟩ := step
    cases h : fresh p a with
    | false => simp [verdict,advance,allow,h]
    | true => cases u : attempt p.live a <;> simp [verdict,advance,allow,machine,Ownership.next,h,u]

@[coder_level 3] theorem security (sel : Selection) : Safe (monitored sel) := by
  constructor
  · intro s h; change s = startAt sel at h; subst s; exact initial_valid _
  · rintro p ⟨a,b⟩ q ok step
    change b = verdict p a ∧ q = advance p a at step
    obtain ⟨rfl,rfl⟩ := step
    refine ⟨?_,preserve ok a⟩
    cases h : fresh p a with
    | false => cases a <;> simp_all [monitored,verdict,fresh]
    | true =>
      have r := (safe sel).transition p.live (a,(attempt p.live a).isSome)
        (Ownership.next p.live a) (show Valid p from ok).1 ⟨rfl,rfl⟩
      simpa only [monitored,verdict,h,ite_true,true_and] using r.1

@[coder_level 3] theorem components {sel : Selection} {p q : Path} {a : Action} {b : Bool}
    (step : (monitored sel).step p (a,some b) q) :
    OwnerFrames.Simulates p.live q.live (OwnerFrames.effect p.live (a,b)) ∧
    (∀ f, f ∉ OwnerFrames.footprint (a,b) → OwnerFrames.Same p.live q.live f) ∧
    q.live.journal = p.live.journal ++ (OwnerFrames.debit p.live (a,b)).toList := by
  have real : (machine sel).step p.live (a,b) q.live := (writer sel).simulate p _ q step
  exact ⟨OwnerFrames.simulate real,OwnerFrames.frame real,(OwnerFrames.components real).2.2⟩

@[coder_level 3] theorem rotate_suffix {p : Path} {g : Grant} (ok : Valid p)
    (live : authority p.live.selection = some g) (policy : Option (Nat × Bool)) (xs : List Action) :
    let t := advance p (.rotate policy)
    authority (xs.foldl advance t).live.selection ≠ some g ∧
      g ∉ (projected t xs).filterMap OwnerChallenge.newWork := by
  intro t
  obtain ⟨binding,epoch⟩ := authorized live
  have old : OwnerChallenge.expired t.live g := .inr (by rw [epoch]; exact Nat.lt_succ_self _)
  have seen : g.binding ∈ t.used := by rw [binding]; exact ok.2.1
  obtain ⟨expired,refused⟩ := no_revival (preserve ok _) old seen xs
  exact ⟨OwnerChallenge.expired_ne expired,refused⟩

@[coder_level 3] theorem conserved (sel : Selection) (xs : List Action) :
    let p := startAt sel
    let ys := projected p xs
    let t := (xs.foldl advance p).live
    let receipts := OwnerTrail.collect (fun _ => OwnerTrail.paid) p.live ys
    (ys.filterMap OwnerChallenge.wire).Nodup ∧
      receipts = t.journal ++ OwnerTrail.debt t ∧ (receipts.map Answer.stamp).Nodup ∧
      t.journal = OwnerTrail.collect OwnerTrail.booked p.live ys ∧ t.goal.meter.bill = bills t.journal ∧
      OwnerTrail.collect OwnerTrail.sends p.live ys =
        OwnerTrail.collect OwnerTrail.returns p.live ys ++ OwnerTrail.flight t := by
  intro p ys t receipts
  obtain ⟨ok,eq,took,_⟩ := project (initial_valid sel) xs
  have ser := (OwnerChallenge.serial (start sel) ys).1
  change OwnerChallenge.taken (initial sel) ys = ys at took
  rw [took] at ser
  refine ⟨ser,?_,(OwnerTrail.ordered sel ys).2.1,?_,ok.1.2.1,?_⟩
  all_goals unfold t p; rw [eq]
  · exact (OwnerTrail.ordered sel ys).1
  · exact (OwnerTrail.ordered sel ys).2.2.1
  · exact OwnerTrail.wire (start sel) ys


@[coder_level 3] theorem exact_history (p : Path) (xs : List Action) :
    (xs.foldl advance p).used = ((projected p xs).flatMap destination).reverse ++ p.used := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    cases h : allow p a with
    | none => simp [projected,h,advance]
    | some u =>
      have short : (destination a).reverse = destination a := by cases a <;> rfl
      simp [projected,h,advance,short]

@[coder_level 3] theorem reachable_live (s : Selection) (xs : List Action) :
    Reachable (machine s) (xs.foldl advance (startAt s)).live := by
  rw [(project (initial_valid s) xs).2.1]
  exact Ownership.reachable s _

open OwnerChallenge.Checks in
@[coder_level 4] theorem truncated :
    let xs := paidOnce ++ [.rotate none,.branch other 11]
    let child := xs.foldl advance (startAt sel)
    let busy := flight ++ [.branch other 11,.response (x 0) (.paid (r 0)),.settle,
      .rotate none,.branch other 11]
    let cut := {child with used := [other]}
    let old := Action.branch home 9
    let changed := {home with load := home.load + 1}
    projected (startAt sel) busy = xs ∧ busy.foldl advance (startAt sel) = child ∧
    Valid child ∧ child.used = [other,home] ∧ Valid cut ∧ cut.live = child.live ∧
    (attempt child.live old).isSome = true ∧ allow child old = none ∧
    advance child old = child ∧ projected child [old] = [] ∧
    projected child [old,.rotate sel.policy,beginGoal,.reserve none (q 1),.send (x 1)] =
      [.rotate sel.policy,beginGoal] ∧
    ¬ (machine sel).step child.live (old,false) child.live ∧
    (allow cut old).isSome = true ∧
    authority (advance (advance cut old) (.rotate sel.policy)).live.selection = some (q 0).grant ∧
    (allow child (.branch changed 9)).isSome = true := by
  intro xs child busy cut old changed
  have good : Valid child := (project (initial_valid sel) xs).1
  have clean : Valid cut := ⟨good.1,List.mem_cons_self,by simp [cut]⟩
  refine ⟨rfl,rfl,good,rfl,clean,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  intro h
  have bad : false = true := h.1
  cases bad

end Coder.System.BindingTrail
