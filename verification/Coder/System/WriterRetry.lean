import Coder.System.WriterHistory
import Coder.System.PairReplay

namespace Coder.System.WriterPort
open SecondWriter (Plan middle final)
open ResponsesPort (queued key)
variable (p : Bridge.Profile) (q : Plan) (a : Policy)

@[coder_level 3] theorem attach {i d s es t fs u} (active : openPort i)
    (wire : ResponsesPort.Trace (request p q a i) s es t)
    (quiet : es.filterMap ResponsesPort.localEvent = [])
    (rest : Trace p q a ⟨d,i,t⟩ fs u) : Trace p q a ⟨d,i,s⟩ (es.map Event.wire ++ fs) u := by
  induction wire with
  | nil => exact rest
  | @cons _ e _ _ _ hit _ ih =>
    cases h : ResponsesPort.localEvent e <;> simp [h] at quiet
    exact .cons (Step.wire active h hit) (ih (by simpa using quiet) rest)

-- In particular this works with different numbers and lengths of waits
-- on the two requests. No successful physical prefix is a premise.
@[coder_level 3] theorem possible {d l} (held : Reachable (SecondWriter.system p q) (d,.held l))
    (x y : List Nat) (room₁ : ResponsesPort.room (first p q a) x = true)
    (room₂ : ResponsesPort.room (second p q a l) y = true)
    (fit₁ : ResponsesPort.Fits (.ok q.text)) (fit₂ : ResponsesPort.Fits (.ok q.turn.receipt)) :
    let r := first p q a
    let t := second p q a l
    let k := key r x
    let j := key t y
    let s := queued t y (.ok q.turn.receipt)
    ∃ xs ys : List ResponsesPort.Event,
      xs.filterMap ResponsesPort.delay = x ∧ ys.filterMap ResponsesPort.delay = y ∧
      xs.filterMap ResponsesPort.wire = (List.range' 1 (x.length+1)).map (ResponsesPort.Key.mk r.visit) ∧
      ys.filterMap ResponsesPort.wire = (List.range' 1 (y.length+1)).map (ResponsesPort.Key.mk t.visit) ∧
      Trace p q a (start p q a d) (prefixOf xs k ++ ys.map Event.wire ++ [.reserve j]) ⟨d,.held l,s⟩ ∧
      Trace p q a (start p q a d) (prefixOf xs k ++ ys.map Event.wire ++ [.reserve j,.settle j])
        ⟨d,.done l,ResponseCustody.release t s q.turn.receipt⟩ := by
  intro r t k j s
  obtain ⟨launch,line,text,⟨host,ticket⟩,tool⟩ := (SecondWriter.safe p q).reachable held
  have next : ResponsesPort.Opened t := ⟨(SecondWriter.progress p q launch text).2.1,
    (SecondWriter.bound p q held).send⟩
  obtain ⟨xs,left⟩ := ResponseCustody.possible _ _ (opening p q a launch) x room₁ fit₁
  obtain ⟨ys,right⟩ := ResponseCustody.possible _ _ next y room₂ fit₂
  obtain ⟨_,_,n,none₁,_⟩ := ResponseCustody.origin _ _ _ _ left
  obtain ⟨_,_,m,none₂,_⟩ := ResponseCustody.origin _ _ _ _ right
  have both {fs u} (tail : Trace p q a ⟨d,.held l,s⟩ fs u) :
      Trace p q a (start p q a d) (prefixOf xs k ++ ys.map Event.wire ++ (.reserve j :: fs)) u := by
    simp only [prefixOf,List.append_assoc,List.cons_append,List.nil_append]
    refine attach p q a (i := .first) trivial left.2.1 none₁ ?_
    refine .cons (Step.answer launch.2.1 text rfl) (.cons (Step.deliver launch.2.1 host ticket) ?_)
    exact attach p q a (i := .sent l) trivial right.2.1 none₂ (.cons (Step.reserve launch.2.1 tool rfl) tail)
  have order₁ := (ResponsesPort.order _ ((ResponsesPort.safe _).initial _ ⟨left.1,rfl⟩) left.2.1).1
  have order₂ := (ResponsesPort.order _ ((ResponsesPort.safe _).initial _ ⟨right.1,rfl⟩) right.2.1).1
  refine ⟨xs,ys,(ResponsesPort.project _ left.2.1).2.1.symm,
    (ResponsesPort.project _ right.2.1).2.1.symm,?_,?_,both .nil,both (.cons (Step.settle launch.2.1 rfl) .nil)⟩
  · rw [← n] at order₁; exact order₁
  · rw [← m] at order₂; exact order₂

@[coder_level 3] theorem debt {d l s} (held : Reachable (system p q a) ⟨d,.held l,s⟩) :
    s.live.bill = Accounting.record {} q.text.call ∧ SecondWriter.Bound p q d l ∧
    ∃ k, s.io.queue = some (k,.ok q.turn.receipt) ∧
      let u := ResponseCustody.release (second p q a l) s q.turn.receipt
      Reachable (system p q a) ⟨d,.done l,u⟩ ∧ u.live = final p q l ∧ SecondWriter.Posted p q d l ∧
      (∀ e t, Step p q a ⟨d,.held l,s⟩ e t → e = .settle k ∧ t = ⟨d,.done l,u⟩) ∧
      ∀ e t, ¬Step p q a ⟨d,.done l,u⟩ e t := by
  have ok := (safe p q a).reachable held
  have b := SecondWriter.bound p q ok.writer
  obtain ⟨k,mail⟩ := ok.debt l rfl
  have paid := Reachable.next held (Step.settle (p := p) (q := q) (a := a) b.owner.1 mail)
  have v := (safe p q a).reachable paid
  refine ⟨(congrArg Session.State.bill ok.joined).trans b.unpaid,b,k,mail,paid,v.joined,
    SecondWriter.posted_once p q v.writer,?_,?_⟩
  · intro e t hit
    cases hit with
    | wire active => contradiction
    | settle _ m => exact ⟨congrArg Event.settle (Prod.mk.inj (Option.some.inj (m.symm.trans mail))).1,rfl⟩
  · intro e t hit; cases hit; contradiction

open PairReplay (profile plan ledger)

@[coder_level 4] theorem witness (graph : Bool) (ms cap : Nat) (fits : ms ≤ cap) :
    let p := profile graph
    let d := WriterStop.desk p
    let a : Policy := ⟨1,some cap⟩
    let k := ResponsesPort.Key.mk (SecondWriter.one p) 2
    let j := ResponsesPort.Key.mk (SecondWriter.two p plan) 1
    ∃ (xs ys : List ResponsesPort.Event) (s : ResponsesPort.State), Trace p plan a (start p plan a d)
        (prefixOf xs k ++ ys.map Event.wire ++ [.reserve j,.settle j]) ⟨d,.done ledger,s⟩ ∧
      xs.filterMap ResponsesPort.delay = [ms] ∧ ys.filterMap ResponsesPort.delay = [] ∧
      xs.filterMap ResponsesPort.wire = [⟨SecondWriter.one p,1⟩,k] ∧
      ys.filterMap ResponsesPort.wire = [j] ∧ s.live.bill.calls = 2 ∧ s.live.goal.used = 38 := by
  intro p d a k j
  have h := (PairReplay.example_run graph).1
  have allowed : ResponsesPort.room (first p plan a) [ms] = true := by
    apply (ResponsesPort.budget _ _).mpr
    exact ⟨Nat.le_refl 1,by simpa [first,a,Option.mem_def] using fits⟩
  obtain ⟨xs,ys,x,y,n,m,_,run⟩ := possible p plan a h [ms] [] allowed rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  exact ⟨xs,ys,_,run,x,y,n,m,rfl,rfl⟩

end Coder.System.WriterPort
