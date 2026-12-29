import Coder.System.Producer

/-! Same empty-channel Full text prefix, different price at the second
queue. Use only the structural timeline through Consider, *not* the
uncapped observer's second successful reminder or return. -/
namespace Coder.System.Veto
open Session Handles Producer

@[coder_level 0] def cfg := {fixture 100 with limit := 3, cap := some 40000000}
@[coder_level 3] def initialPost := Admission.settle cfg true {state := initial cfg} 0 false
  {measured .progress with charge := some 30000000}
@[coder_level 3] def nextPost := Admission.settle cfg true (Admission.reminder initialPost) 0 false
  {measured .progress with charge := some 10000000}

@[coder_level 4] def observation (s : VisitReplay.Sample) : Row :=
  let t := s.state
  let f := expected cfg.limit (s.starts - 1)
  let events := VisitReplay.history true 6 {budget := 100}
  let atSite (point : Nat) := (events.find? fun r => field r 3 == point && field r 15 == s.starts).getD []
  let checked := atSite 10
  let deliver := atSite 11
  let tick := field (atSite 14) 2
  let decision := Decision.choose cfg true t (.plain [] [])
  let saved := decision == .saved
  let fail := callback cfg t == .fault
  let next := if saved then (expected cfg.limit s.starts).turn.visit else 0
  [s.starts,f.answer.visit,field checked 5,field deliver 5,field checked 2,field checked 2 + 1,
   field deliver 2,tick,tick + (if saved then 3 else 1),s.billed,t.goal.used,
   cfg.cap.getD 0 / 10000000,(spent t).getD 0 / 10000000,
   Admission.decision (Spending.policy cfg.cap (spent t)),saved.toNat,s.reminders,
   s.reminders + saved.toNat,next,fail.toNat,Decision.status (if fail then .usageLimited else t.goal.status)]

-- Unlike queue.done, this is a failed callback *after* consuming the
-- matching finalized view. No replay even with a more permissive state.
@[coder_level 3] theorem late {c : Config} {s : State} {i : Nat} {f : Frame}
    (aligned : Aligned c s i f) (spare : i+1 < c.limit)
    (active : s.goal.status = .active) (clear : s.queued = false)
    (denied : Spending.policy c.cap (spent s) ≠ .allow) :
    let sealedHost := {f.host with pendingView := none}
    let shut := {sealedHost with delivery := none}
    finishView f.host f.turn.value f.context.value = some sealedHost ∧
    close c s f = some (shut,.fault) ∧ shut.through = i ∧
    (∀ other obj, (queue c other shut obj).2 = .invalid) ∧
    ticket c s = none ∧ nativeTicket c s = none ∧
    (∀ es, Continuation.Frozen c s (es.foldl (Progress.attempt c) s) ∧ Progress.count c s es = 0) := by
  intro h shut
  obtain ⟨sealedView,closed,consumed,_,charged,same,_,_,stop⟩ := Handles.decision aligned
  have fault : queue c s h f.obj.value = (shut,.fault) := by
    simp [queue,h,shut,aligned.frame,expected,callback,clear,active,denied,Nat.not_le_of_lt spare]
  rw [fault] at closed consumed
  have no : close c s f ≠ some (idle (i+1) c.limit,.delivered) := by simp [closed]
  have blocked : ticket c s = none := by
    cases eq : ticket c s with
    | none => rfl
    | some ledger => exact (no (charged.mpr (by simp [eq]))).elim
  exact ⟨sealedView,closed,by simp [shut,h,aligned.frame,expected],consumed,blocked,same.trans blocked,stop no⟩

@[coder_level 4] theorem witness :
    let s := initialPost.state
    let t := nextPost.state
    let f := expected cfg.limit 0
    let g := expected cfg.limit 1
    let shut := {g.host with pendingView := none, delivery := none}
    start cfg.limit = some f ∧ Aligned cfg s 0 f ∧
    Decision.choose cfg true s (.plain [] []) = .saved ∧
    resume cfg s f = some g ∧ Aligned cfg t 1 g ∧
    t.goal.used = 54 ∧ t.tickets.left = 1 ∧ spent t = cfg.cap ∧
    Decision.choose cfg true t (.plain [] []) = .denied .reached ∧
    close cfg t g = some (shut,.fault) ∧
    (∀ other obj, (queue cfg other shut obj).2 = .invalid) ∧
    ticket cfg t = none ∧ nativeTicket cfg t = none ∧
    (∀ es, Progress.count cfg t es = 0) := by
  intro s t f g shut
  have init := Admission.start cfg (by simp [cfg,fixture,Admissible,Option.mem_def])
  have sync : Admission.Synced cfg initialPost := (Admission.preserve (graph := true) init
    (l := (ticket cfg (initial cfg)).getD (initial cfg).tickets) rfl 0 false _).1
  have sync' : Admission.Synced cfg nextPost := (Admission.preserve (graph := true) (Admission.saved sync).1
    (l := (ticket cfg s).getD s.tickets) rfl 0 false _).1
  have a : Aligned cfg s 0 f := ⟨⟨sync.1,sync.2.1,by decide⟩,rfl,rfl⟩
  have b : Aligned cfg t 1 g := ⟨⟨sync'.1,sync'.2.1,by decide⟩,rfl,rfl⟩
  obtain ⟨_,fault,_,consumed,off,native,stop⟩ := late b (by decide) rfl rfl (by decide)
  exact ⟨rfl,a,rfl,next_frame a.settled a.calls rfl,b,rfl,rfl,by decide +kernel,by decide +kernel,fault,consumed,off,native,
    fun es => (stop es).2⟩

end Coder.System.Veto

open Coder.System.Veto in
@[coder_level 4] def Coder.foregroundVeto := [initialPost,nextPost].map observation
