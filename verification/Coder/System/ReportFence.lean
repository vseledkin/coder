import Coder.System.ReportPath

/-! Error exit is a controller action, not a new paid visit. In the
foreground machine there is no explicit user resume. Once parked, all
subsequent accepted actions are therefore queue or cancellation notices.
The proof also covers normalized partial reports outside the measured port. -/
namespace Coder.System.FailureReport
open ResponsesPort

@[coder_level 1] def notice : Session.Event → Prop
  | .enqueue | .cancel => True
  | _ => False

@[coder_level 3] theorem parked (c : Session.Config) {s t : Session.State} {es : List Session.Event}
    (off : s.pending = false) (inactive : s.goal.status ≠ .active)
    (run : Execution (Session.machine c) (fun e => [e]) s es t) :
    (∀ e ∈ es, notice e) ∧ ∃ queued cancelled, t = {s with queued, cancelled} := by
  induction run with
  | nil => exact ⟨by simp,_,_,rfl⟩
  | @cons x a y xs z edge _ ih =>
    have deny := Session.blocked c x (.inr (.inr (.inr (.inl inactive))))
    change Session.step c x a = some y at edge
    cases a <;> simp [Session.step,off,deny] at edge
    all_goals
      subst y
      obtain ⟨seen,q,k,rfl⟩ := ih rfl inactive
      exact ⟨by simp [notice]; exact seen,q,k,by rw [off]⟩

@[coder_level 3] theorem suffix (q : Request) (opened : Opened q) (r : Session.Receipt)
    {es : List Session.Event} {s : Session.State}
    (run : Execution (Session.machine q.cfg) (fun e => [e])
      (exit (Session.posted q.cfg q.waiting (report r).receipt)) es s) :
    (∀ e ∈ es, notice e) ∧ (Session.machine q.cfg).valid s ∧ Session.Balanced s ∧
    s.bill = Accounting.record q.before.bill r.call ∧
    s.goal.used = q.before.goal.used + r.amount.getD 0 ∧
    s.estimated = (q.before.estimated || !r.cacheMeasured || r.amount.isNone) ∧
    Session.ticket q.cfg s = none ∧ Session.nativeTicket q.cfg s = none := by
  let t := Session.posted q.cfg q.waiting (report r).receipt
  have inactive : (exit t).goal.status ≠ .active := Goal.no_unattended_restart _
  obtain ⟨seen,a,b,rfl⟩ := parked q.cfg rfl inactive run
  obtain ⟨post,balance,bill,_,units,est,_⟩ := settle q opened r
  have reachable : Reachable (Session.machine q.cfg) t := .next (.next opened.1 opened.2) post
  obtain ⟨valid,ledger,join⟩ := (Session.safe q.cfg).reachable reachable
  have eq : (exit t).goal.used = t.goal.used := by simp [exit,Goal.reopen]; split <;> rfl
  have goal : Session.GoalValid q.cfg (exit t).goal := by
    refine ⟨?_,?_,fun h => (inactive h).elim⟩
    · simp [exit,Goal.reopen]; split <;> exact valid.1
    · simp [exit,Goal.reopen]; split <;> exact valid.2.1
  have even : Session.Balanced (exit t) := by
    refine ⟨by simp [exit,t,Session.posted],balance.2.1,?_,balance.2.2.2⟩
    intro full
    rw [eq]; exact balance.2.2.1 full
  refine ⟨seen,⟨goal,ledger,?_,join.2⟩,even,bill,units,est,
    Session.blocked q.cfg _ (.inr (.inr (.inr (.inl inactive)))),?_⟩
  · change (Goal.reopen t.goal).turn = _
    unfold Goal.reopen; split <;> exact join.1
  · simp [Session.nativeTicket,SigilGoal.allowed,show (Goal.reopen t.goal).status ≠ .active from inactive,t,exit]

/-- Any measured consumption in any interleaving, including rejected
    deliveries. Its index is the number of real launches, not the number
    of local debits. The port and the parked session both refuse replay. -/
@[coder_level 3] theorem ordered (q : Request) (opened : Opened q) (r : Session.Receipt)
    {pre rest : List Event} {k : Key} {t : State} {s : Session.State} {es : List Session.Event}
    (run : Trace q (start q) (pre ++ .consume k (.ok (report r).receipt) :: rest) t)
    (after : Execution (Session.machine q.cfg) (fun e => [e]) (exit t.live) es s) :
    k.visit = q.visit ∧ k.attempt = (pre.filterMap wire).length ∧
    pre.filterMap localEvent = [] ∧ rest.filter PortHistory.effect = [] ∧
    (∀ e ∈ es, notice e) ∧ Session.Balanced s ∧
    s.bill = Accounting.record q.before.bill r.call ∧
    s.goal.used + r.call.cached = q.before.goal.used + r.call.input + r.call.output ∧
    s.estimated = q.before.estimated ∧ Session.ticket q.cfg s = none ∧
    Session.nativeTicket q.cfg s = none := by
  obtain ⟨u,_,_,same,_,fits,permit,place,no,live,_,stop,_⟩ := accepted q opened run
  rw [live] at after
  obtain ⟨seen,_,ok,bill,units,est,graph,native⟩ := suffix q opened r after
  have reads : r.cacheMeasured = true := fits.1
  have amount : r.amount.isSome = true := fits.2
  refine ⟨?_,place,no,stop,seen,ok,bill,?_,?_,graph,native⟩
  · rw [same] at permit
    exact permit.2.1.trans (admission q opened).2.2.1
  · rw [units,Nat.add_assoc,r.balance.2 amount,← Nat.add_assoc]
  · cases h : r.amount <;> simp [h,est,reads] at amount ⊢

end Coder.System.FailureReport
