import Coder.System.PairPaths
import Coder.System.PortHistory

/-! Locate the actual permission samples on the full execution. Matching
an eligible ledger and desk from a different history would not suffice. -/
namespace Coder.System.PairCuts
open PairJoin PairAudit
open SecondWriter (Plan reserve deliver)

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (dst : Fence.Address)
  (i : WriterGate.Inputs)

@[coder_level 2] theorem occurrence {s es t f} (run : Trace p q a dst i s es t)
    (mem : f ∈ es.filterMap entry) :
    ∃ xs ys u e v, es = xs ++ e :: ys ∧ entry e = some f ∧ Trace p q a dst i s xs u ∧
      Step p q a dst i u e v ∧ Trace p q a dst i v ys t := by
  induction run with
  | nil => simp at mem
  | @cons x e y ys z step run ih =>
    obtain ⟨k,inList,eq⟩ := List.mem_filterMap.mp mem
    rcases List.mem_cons.mp inList with rfl|later
    · exact ⟨[],_,_,_,_,rfl,eq,.nil,step,run⟩
    obtain ⟨left,right,u,h,v,rfl,found,pre,hit,post⟩ := ih (List.mem_filterMap.mpr ⟨_,later,eq⟩)
    exact ⟨e :: left,right,u,h,v,rfl,found,.cons step pre,hit,post⟩

@[coder_level 3] theorem locate {s es t l} (init : Init p q a s) (run : Trace p q a dst i s es t)
    (done : t.auth.writer.2 = .done l) :
    ∃ xs ys u e v, es = xs ++ e :: ys ∧ entry e = some (reserve p q l) ∧
      Trace p q a dst i s xs u ∧ Step p q a dst i u e v ∧ Trace p q a dst i v ys t ∧
      u.auth.writer = (s.auth.writer.1,.sent l) ∧ u.auth.sampled = true ∧
      PairAuthority.Access p q a s.auth.writer.1 u.auth.observed ∧
      v.auth.writer = (s.auth.writer.1,.held l) ∧ v.auth.sampled = false ∧
      xs.filterMap entry = [deliver p q] := by
  obtain ⟨log,acts,_⟩ := history p q a dst i init run
  unfold Record at log; rw [done] at log
  have mem : reserve p q l ∈ es.filterMap entry := by rw [log.1]; simp
  obtain ⟨xs,ys,u,e,v,eq,hit,left,step,right⟩ := occurrence p q a dst i run mem
  refine ⟨xs,ys,u,e,v,eq,hit,left,step,right,?_⟩
  obtain ⟨past,auths,_⟩ := history p q a dst i init left
  have same := (PairAuthority.retained p q a auths).1
  have valid := ((safe p q a dst i).reachable (left.reachable (.start init))).1
  have last := ((safe p q a dst i).reachable (run.reachable (.start init))).1
  have final := ((PairAuthority.safe p q a).reachable last).2.1.2.2
  change SecondWriter.History p q t.auth.writer.2 at final
  rw [done] at final
  have grant : Session.ticket p.cfg (SecondWriter.middle p q) = some l := final.2.1.2
  have action : authEvent e = some (.act (reserve p q l)) := by
    unfold entry at hit
    split at hit
    · rename_i x h; cases hit; exact h
    · contradiction
  have edge := step.2.1
  rw [action] at edge
  have cut : PairAuthority.Step p q a u.auth (.act (reserve p q l)) v.auth := edge
  have permit := (PairAuthority.safe p q a).dispatch valid cut
  have point : ∃ m, u.auth.writer.2 = .sent m ∧ v.auth.writer.2 = .held m ∧ v.auth.sampled = false := by
    generalize u.auth = x at cut ⊢
    generalize v.auth = y at cut ⊢
    cases cut with
    | act move =>
      generalize ev : reserve p q l = f at move
      cases move <;> try cases ev
      exact ⟨_,rfl,rfl,rfl⟩
  obtain ⟨m,before,after,spent⟩ := point
  have pastGrant := ((PairAuthority.safe p q a).reachable valid).2.1.2.2
  change SecondWriter.History p q u.auth.writer.2 at pastGrant
  rw [before] at pastGrant
  have ticket : Session.ticket p.cfg (SecondWriter.middle p q) = some m := pastGrant.2.2
  have equal := Option.some.inj (ticket.symm.trans grant)
  subst m
  obtain ⟨_,required,fresh,_⟩ := permit
  rw [before] at required fresh
  unfold Record at past; rw [before] at past
  rw [same] at required
  exact ⟨Prod.ext same before,fresh rfl,required.2.1,
    Prod.ext ((PairAuthority.frame p q a cut).1.trans same) after,spent,past.1⟩

-- Keep the parent prefix. Only the channel projection erases authority
-- samples and local edges; the remaining gaps are rejection stutters.
@[coder_level 1] def channel (es : List Event) :=
  (es.filterMap portEvent).filterMap Coupled.channelEvent

@[coder_level 3] theorem result_cut {s es u v k r} (init : Init p q a s)
    (path : Trace p q a dst i s es u)
    (consume : Step p q a dst i u (.writer (.operation (.consume k r))) v) :
    let log := channel es
    u.io.channel.queue = some (k,r) ∧ k.attempt = u.io.channel.retired ∧
    (∃ past w x y z, log = past ++ .issue k :: (w ++ .launch k :: (x ++
      .produce k r :: (y ++ .enqueue k r :: z))) ∧
      past.filter PortHistory.effect = (log.filterMap PortHistory.receipt).flatMap PortHistory.cycle ∧
      w.filter PortHistory.effect = [] ∧ x.filter PortHistory.effect = [] ∧
      y.filter PortHistory.effect = [] ∧ z.filter PortHistory.effect = []) := by
  intro log
  have run := (history p q a dst i init path).2.2
  have hit : Coupled.Step (PairPort.profile p q dst) u.io (.operation (.consume k r)) v.io := consume.2.2
  have ready := (port p q a dst i).reachable (path.reachable (.start init))
  have ok := (PairPort.safe p q dst).dispatch ready hit
  have auth : PairPort.Pending p q dst u.io k ∧ PairPort.fits k r ∧ u.io.channel.queue = some (k,r) := ok.2.2
  obtain ⟨⟨node,writing,_⟩,_,queued⟩ := auth
  have clock : PairPort.number u.io.host = u.io.channel.retired := PairPort.clock p q dst ready
  rw [writing] at clock
  have full : PortHistory.Trace {} (log ++ [.consume k r]) v.io.channel := by
    have suffix : PairPort.Trace p q dst u.io [.operation (.consume k r)] v.io := .cons hit .nil
    have ch := (PairPort.project p q dst (PairPort.append p q dst run suffix)).1
    rw [init.2.2,List.filterMap_append] at ch
    exact ch
  exact ⟨queued,clock,PortHistory.provenance (ys := []) full⟩

end Coder.System.PairCuts
