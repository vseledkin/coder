import Coder.System.ScreenSource
import Coder.System.DriverPrefix

/-! Same writer state is not enough: no delivery and a posted refusal can
leave the same bill. Compare the FIFO post and driver decision *before*
hiding steps that emit no work. Direct commands are already classified. -/
namespace Coder.System.ScreenDecision
open ContinueCut

@[coder_level 3] def admitted (s : RunVeto.State) (e : PaintGuard.Event) :=
  if forward s e then PaintGuard.allow s.ui e else none

@[coder_level 3] def post (s : RunVeto.State) (e : PaintGuard.Event) := do
  let a ← admitted s e
  let m ← LeasedMail.offer s.ui.driver a
  GoalMailbox.post s.ui.driver.box m

@[coder_level 3] def driver (s : RunVeto.State) (e : PaintGuard.Event) :=
  (admitted s e).bind LeasedMail.action

@[coder_level 3] theorem match_post (s : LeasedMail.State) (a : LeasedMail.Action) :
    (LeasedMail.offer s a).bind (GoalMailbox.post s.box) =
    (LeasedMail.action a).bind (fun u => (ParkedDriver.route (LeasedMail.frame s) u).post) := by
  cases a with
  | acquire l =>
    cases l <;> cases p : s.phase <;>
      simp [LeasedMail.action,LeasedMail.offer,LeasedMail.frame,p,ParkedDriver.route,GoalMailbox.post]
    cases s.box.mail <;> simp [Goal.dispatch]
  | direct | issue | deliver =>
    cases p : s.phase <;> cases r : s.reserved <;> cases h : s.box.mail <;>
      simp [LeasedMail.action,LeasedMail.offer,LeasedMail.frame,p,r,h,ParkedDriver.route,GoalMailbox.post]
  | park =>
    cases p : s.phase <;> cases q : s.box.writer.book.localState.pending <;>
      simp [LeasedMail.action,LeasedMail.offer,LeasedMail.frame,p,q,ParkedDriver.route,GoalMailbox.post]
  | _ => cases p : s.phase <;>
      simp [LeasedMail.action,LeasedMail.offer,LeasedMail.frame,p,ParkedDriver.route,GoalMailbox.post]

@[coder_level 3] theorem agreement (s : RunVeto.State) (e : PaintGuard.Event) :
    post s e = (driver s e).bind (fun u => (ParkedDriver.route (LeasedMail.frame s.ui.driver) u).post) := by
  cases h : admitted s e with
  | none => simp [post,driver,h]
  | some a => simpa [post,driver,h] using match_post s.ui.driver a

@[coder_level 3] theorem writer (s : RunVeto.State) (e : PaintGuard.Event) :
    (step s e).ui.driver.box.writer =
      ((post s e).map (Goal.step s.ui.driver.box.writer)).getD s.ui.driver.box.writer := by
  unfold step
  split
  case isFalse => rename_i no; simp [post,admitted,no]
  rename_i yes
  cases e with
  | draw => rfl
  | input a =>
    cases r : PaintGuard.reject s.ui (.input a) with
    | true => simp [RunVeto.step,PaintGuard.step,post,admitted,yes,PaintGuard.allow,r]
    | false =>
      cases o : LeasedMail.offer s.ui.driver a with
      | none => simp [RunVeto.step,PaintGuard.step,post,admitted,yes,PaintGuard.allow,r,LeasedMail.step,o]
      | some m =>
        cases hit : GoalMailbox.post s.ui.driver.box m <;>
          simp [RunVeto.step,PaintGuard.step,post,admitted,yes,PaintGuard.allow,r,LeasedMail.step,o,GoalMailbox.step,hit]

@[coder_level 3] def verdict (s : RunVeto.State) (e : PaintGuard.Event) := do
  let b ← post s e
  let (p,_) ← Goal.route s.ui.driver.box.writer b
  return AccountedGoal.result s.ui.driver.box.writer.book p

@[coder_level 3] theorem silent (s : RunVeto.State) (e : PaintGuard.Event) (no : post s e = none) :
    (step s e).ui.driver.box.writer = s.ui.driver.box.writer ∧ verdict s e = none := by
  rw [writer]
  simp [verdict,no]

@[coder_level 3] theorem decision (i : Nat) (xs : List PaintGuard.Event) (e : PaintGuard.Event)
    (b : Goal.Input) (hit : post (run (RunVeto.start i) xs) e = some b) :
    let s := run (RunVeto.start i) xs
    let now := s.ui.driver.box.writer.book
    let next := (step s e).ui.driver.box.writer.book
    let p := DriverPrefix.request b
    let event := AccountedGoal.authorize now.meter p
    let v := AccountedGoal.result now p
    ∃ a, driver s e = some a ∧ verdict s e = some v ∧
      DriverPrefix.verdict (LeasedMail.frame s.ui.driver) a = some v ∧
      ObjectiveAudit.permits now.localState event ∧ next = AccountedGoal.advance now p ∧
      ObjectiveAudit.attempt AccountedGoal.decode now.localState event = (v,next.localState) := by
  intro s now next p event v
  have ok : ParkedDriver.Sound i (LeasedMail.frame s.ui.driver) := by
    unfold s
    rw [project]
    exact (RunVeto.history i _).1
  change post s e = some b at hit
  have h := hit
  rw [agreement] at h
  cases act : driver s e with
  | none => rw [act] at h; contradiction
  | some a =>
    rw [act] at h
    change (ParkedDriver.route (LeasedMail.frame s.ui.driver) a).post = some b at h
    obtain ⟨consume,route⟩ := DriverPrefix.posted h
    change Goal.route s.ui.driver.box.writer b = some (DriverPrefix.request b, consume) at route
    have permit := DriverPrefix.permitted ok (DriverPrefix.forwarded h).2.1
    change ObjectiveAudit.permits now.localState event = true at permit
    have eq : next = AccountedGoal.advance now p := by
      simp only [next,writer,hit,Option.map_some,Option.getD_some,Goal.step,route]
      rfl
    refine ⟨a,rfl,?_,(DriverPrefix.forwarded h).2.2,permit,eq,?_⟩
    · simp [verdict,hit]
      simp [route,v,p,now]
    · rw [eq,ObjectiveAudit.attempt,ite_eq_left permit]
      rfl

end Coder.System.ScreenDecision
