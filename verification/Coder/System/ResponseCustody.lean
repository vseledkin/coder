import Coder.System.ResponsesPort
import Coder.System.SecondWriter

/-! A successful result in custody is not yet a local charge. Consumption
is the local posting cut, not another read from the physical socket. -/
namespace Coder.System.ResponseCustody
open ResponsesPort

variable (q : Request) (s : State) (k : Key) (r : Session.Receipt)

@[coder_level 1] def release : State :=
  {s with
    live := Session.posted q.cfg s.live r
    io := {s.io with slot := none, queue := none, retired := s.io.retired+1}}

@[coder_level 3] def Held (es : List Event) : Prop :=
  Opened q ∧ Trace q (start q) es s ∧ s.io.queue = some (k,.ok r)

variable {es : List Event}

@[coder_level 3] theorem consume (h : Held q s k r es) :
    s.live = q.waiting ∧ k.visit = q.visit ∧
    Step q s (.consume k (.ok r)) (release q s r) ∧
    ∀ j z t, Step q s (.consume j z) t → j = k ∧ z = .ok r ∧ t = release q s r := by
  have v := (safe q).reachable (h.2.1.reachable (.start ⟨h.1,rfl⟩))
  have right := (v.slot _ _ (v.channel.2 k _ h.2.2)).1
  have on := (authorized q v right).2.1
  have same : Session.fresh q.cfg s.live = k.visit := by
    rw [right.1,right.2.1,(admission q h.1).2.2.1]
  have pay : Session.step q.cfg s.live (.post k.visit r) = some (release q s r).live := by
    simp [Session.step,on,same,release]
  refine ⟨right.1,right.2.1,⟨trivial,.consume h.2.2,pay,by simp [release,delay]⟩,?_⟩
  rintro j z ⟨live,ds,io⟩ ⟨_,ch,move,eq⟩
  cases ch with
  | consume matchQ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (matchQ.symm.trans h.2.2))
    change Session.step q.cfg s.live (.post _ r) = some live at move
    change ds = s.delays ++ [] at eq
    rw [List.append_nil] at eq
    exact ⟨rfl,rfl,by rw [Option.some.inj (move.symm.trans pay),eq]; rfl⟩

@[coder_level 3] theorem origin (h : Held q s k r es) :
    Authority q s k ∧ Fits (.ok r) ∧ k.attempt = (es.filterMap wire).length ∧
    es.filterMap localEvent = [] ∧
    (es ++ [Port.Event.consume k (Reply.ok r)]).filterMap localEvent = [.post q.visit r] ∧
    (release q s r).live.bill = Accounting.record q.before.bill r.call ∧
    (∀ fs t, Trace q (release q s r) fs t → t = release q s r ∧ fs.filter PortHistory.effect = []) ∧
    ∃ past a b c d, es = past ++ .issue k :: (a ++ .launch k :: (b ++
      .produce k (.ok r) :: (c ++ .enqueue k (.ok r) :: d))) ∧
      a.filter PortHistory.effect = [] ∧ b.filter PortHistory.effect = [] ∧
      c.filter PortHistory.effect = [] ∧ d.filter PortHistory.effect = [] := by
  obtain ⟨_,id,hit,_⟩ := consume q s k r h
  have v := (safe q).reachable (h.2.1.reachable (.start ⟨h.1,rfl⟩))
  obtain ⟨permit,next⟩ := (safe q).transition _ _ _ v hit
  obtain ⟨_,_,_,_,_,fit,_,n,no,_,bill,_,past⟩ :=
    accepted q h.1 (append q h.2.1 (.cons hit .nil))
  have auth : Authority q s k ∧ Fits (.ok r) := permit.2.2
  refine ⟨auth.1,fit,n,no,by simp [no,localEvent,id],bill,?_,past⟩
  intro fs t run
  obtain ⟨eq,_,stutter⟩ := terminal q next (.inl rfl) run
  exact ⟨eq,stutter⟩

@[coder_level 3] theorem possible (opened : Opened q) (ds : List Nat) (ok : room q ds = true)
    (fit : Fits (.ok r)) : ∃ es, Held q (queued q ds (.ok r)) (key q ds) r es := by
  obtain ⟨_,pre,_⟩ := retries q opened ds ok
  exact ⟨_,opened,append q pre (queue q opened ok fit),rfl⟩

end Coder.System.ResponseCustody
