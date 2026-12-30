import Coder.System.FailureReport

/-! Refinement into the existing Responses accounting port. `.ok` there
means a complete measured receipt, NOT usable answer content. The error
bit is retained in the outer controller and forces a parked exit. -/
namespace Coder.System.FailureReport
open ResponsesPort

@[coder_level 3] theorem measured (q : Request) (opened : Opened q)
    {offers : List Envelope} {ds : List Nat} {t : Terminal}
    (picked : select q [] offers = some (ds,t)) (fits : Fits (.ok t.receipt)) :
    let k := key q ds
    let pay := Reply.ok t.receipt
    let completed := done q ds t.receipt
    ∃ es, Trace q (start q) (es ++ PortHistory.cycle (k,pay)) completed ∧
      es.filterMap delay = ds ∧ es.filterMap localEvent = [] ∧
      (es ++ PortHistory.cycle (k,pay)).filterMap localEvent = [.post q.visit t.receipt] ∧
      ((es ++ PortHistory.cycle (k,pay)).filterMap wire).length = ds.length + 1 ∧
      completed.live.bill = Accounting.record q.before.bill t.receipt.call ∧
      (∀ fs u, Trace q completed fs u → u = completed ∧ fs.filterMap localEvent = [] ∧
        fs.filter PortHistory.effect = []) ∧
      (t.failed = true → ∃ d r later,
        offers = ds.map (fun n => Envelope.busy n none) ++ .busy d (some r) :: later ∧
        t = report r ∧ Session.Balanced completed.live ∧
        (exit completed.live).goal.used = q.before.goal.used + r.amount.getD 0 ∧
        Session.ticket q.cfg (exit completed.live) = none ∧
        Session.nativeTicket q.cfg (exit completed.live) = none) := by
  intro k pay completed
  obtain ⟨room,more,later,shape,why⟩ := first q picked
  obtain ⟨es,pre,times,launches,silent⟩ := retries q opened ds room
  have run := append q pre (success q opened room fits)
  have valid := (safe q).reachable (run.reachable (.start ⟨opened,rfl⟩))
  refine ⟨es,run,times,silent,?_,?_,?_,fun _ _ h => terminal q valid (.inl rfl) h,?_⟩
  · rw [List.filterMap_append,silent,List.nil_append]; rfl
  · rw [List.filterMap_append,List.length_append,launches]; rfl
  · change Accounting.record q.waiting.bill _ = _
    rw [(admission q opened).2.2.2.2]
  · intro failure
    simp only [List.nil_append] at shape
    subst more
    rcases why with ⟨d,r,word,rfl⟩|⟨r,_,rfl⟩
    · obtain ⟨_,ok,_,_,units,_,graph,native,_⟩ := settle q opened r
      exact ⟨d,r,later,word,rfl,ok,units,graph,native⟩
    · contradiction

end Coder.System.FailureReport
