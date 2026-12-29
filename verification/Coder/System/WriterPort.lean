import Coder.System.ResponseCustody

/-! Two serial Full replies on a held desk. Queue ownership, reservation
and settlement share one live state; a physical attempt never increments
the logical bill on its own. No signal, storage failure or release here. -/
namespace Coder.System.WriterPort
open SecondWriter (Plan Point one waiting middle two pending final)
open ResponsesPort (Request Key)

@[coder_level 1] structure Policy where
  retries : Nat
  cap : Option Nat

variable (p : Bridge.Profile) (q : Plan) (a : Policy)

@[coder_level 1] def first : Request :=
  ⟨p.cfg,Session.initial p.cfg,one p,waiting p q,a.retries,a.cap⟩
@[coder_level 1] def second (l : Sigil.Ledger) : Request :=
  ⟨p.cfg,middle p q,two p q,pending p q l,a.retries,a.cap⟩
@[coder_level 1] def request : Point → Request
  | .first | .paid => first p q a
  | .sent l | .held l | .done l => second p q a l
@[coder_level 1] def live : Point → Session.State
  | .first => waiting p q
  | .paid => middle p q
  | .sent l | .held l => pending p q l
  | .done l => final p q l

@[coder_level 1] structure State where
  desk : Refresh.State
  point : Point
  port : ResponsesPort.State

@[coder_level 1] inductive Event where
  | wire (e : ResponsesPort.Event)
  | answer (k : Key)
  | deliver
  | reserve (k : Key)
  | settle (k : Key)

@[coder_level 1] def openPort : Point → Prop
  | .first | .sent _ => True
  | _ => False

-- Wire moves cannot silently consume a paid response. The two consuming
-- moves below check just the mailbox, not a postcondition of the writer.
@[coder_level 3] inductive Step : State → Event → State → Prop where
  | wire {d i s e t} : openPort i → ResponsesPort.localEvent e = none →
      ResponsesPort.Step (request p q a i) s e t → Step ⟨d,i,s⟩ (.wire e) ⟨d,i,t⟩
  | answer {d : Refresh.State} {s : ResponsesPort.State} {k} :
      d.gate = .ready q.key → q.text.update = .progress → s.io.queue = some (k,.ok q.text) →
      Step ⟨d,.first,s⟩ (.answer k) ⟨d,.paid,ResponseCustody.release (first p q a) s q.text⟩
  | deliver {d : Refresh.State} {s l} : d.gate = .ready q.key →
      Turns.Delivered p.cfg (middle p q) q.turn → Session.ticket p.cfg (middle p q) = some l →
      Step ⟨d,.paid,s⟩ .deliver ⟨d,.sent l,ResponsesPort.start (second p q a l)⟩
  | reserve {d : Refresh.State} {s : ResponsesPort.State} {k l} : d.gate = .ready q.key →
      q.turn.receipt.update = .complete → s.io.queue = some (k,.ok q.turn.receipt) →
      Step ⟨d,.sent l,s⟩ (.reserve k) ⟨d,.held l,s⟩
  | settle {d : Refresh.State} {s : ResponsesPort.State} {k l} : d.gate = .ready q.key →
      s.io.queue = some (k,.ok q.turn.receipt) → Step ⟨d,.held l,s⟩ (.settle k)
        ⟨d,.done l,ResponseCustody.release (second p q a l) s q.turn.receipt⟩

@[coder_invariant, coder_level 3] structure Valid (s : State) : Prop where
  writer : Reachable (SecondWriter.system p q) (s.desk,s.point)
  opened : ResponsesPort.Opened (request p q a s.point)
  past : ∃ es, ResponsesPort.Trace (request p q a s.point)
    (ResponsesPort.start (request p q a s.point)) es s.port
  joined : s.port.live = live p q s.point
  debt : ∀ l, s.point = .held l → ∃ k, s.port.io.queue = some (k,.ok q.turn.receipt)

@[coder_level 3] def Allowed (s : State) (e : Event) : Prop :=
  let grant := ResponsesPort.Allowed (request p q a s.point) s.port
  let writer := SecondWriter.Allowed p q (s.desk,s.point)
  Bridge.Owns p s.desk q.key ∧
  match e with
  | .wire x => grant x ∧ ResponsesPort.localEvent x = none
  | .answer k => writer (SecondWriter.answer p q) ∧ grant (.consume k (.ok q.text))
  | .deliver => writer (SecondWriter.deliver p q)
  | .reserve k => ∃ l, s.point = .sent l ∧ writer (SecondWriter.reserve p q l) ∧
      grant (.consume k (.ok q.turn.receipt))
  | .settle k => ∃ l, s.point = .held l ∧ writer (SecondWriter.settle p q l) ∧
      grant (.consume k (.ok q.turn.receipt))

@[coder_level 1] def start (d : Refresh.State) : State := ⟨d,.first,ResponsesPort.start (first p q a)⟩
@[coder_level 3] def system : Machine State Event :=
  ⟨fun s => ∃ d, SecondWriter.Launch p q d ∧ s = start p q a d, Step p q a,Valid p q a,Allowed p q a⟩

@[coder_level 3] theorem opening {d} (launch : SecondWriter.Launch p q d) :
    ResponsesPort.Opened (first p q a) := by
  refine ⟨.start ⟨rfl,p.admissible⟩,?_⟩
  simp [first,Session.step,one,waiting,launch.2.2]

@[coder_level 3] theorem safe : Safe (system p q a) := by
  constructor
  · rintro s ⟨d,h,rfl⟩
    exact ⟨.start ⟨h,rfl⟩,opening p q a h,⟨[],.nil⟩,rfl,by simp [start]⟩
  intro s e t ok hit
  change Valid p q a s at ok
  obtain ⟨es,pre⟩ := ok.past
  have v := (ResponsesPort.safe _).reachable (pre.reachable (.start ⟨ok.opened,rfl⟩))
  have launch := ((SecondWriter.safe p q).reachable ok.writer).1
  refine ⟨⟨(SecondWriter.enter p q launch).2.2.1,?_⟩,?_⟩ <;> change Step p q a s e t at hit
  · cases hit with
    | wire _ quiet edge => exact ⟨((ResponsesPort.safe _).transition _ _ _ v edge).1,quiet⟩
    | answer ready text mail =>
      have take := (ResponseCustody.consume _ _ _ _ ⟨ok.opened,pre,mail⟩).2.2.1
      exact ⟨(SecondWriter.safe p q).dispatch ok.writer (.answer ready text),
        ((ResponsesPort.safe _).transition _ _ _ v take).1⟩
    | deliver ready host ticket => exact (SecondWriter.safe p q).dispatch ok.writer (.deliver ready host ticket)
    | reserve ready tool mail =>
      have take := (ResponseCustody.consume _ _ _ _ ⟨ok.opened,pre,mail⟩).2.2.1
      exact ⟨_,rfl,(SecondWriter.safe p q).dispatch ok.writer (.reserve ready tool),
        ((ResponsesPort.safe _).transition _ _ _ v take).1⟩
    | settle ready mail =>
      have take := (ResponseCustody.consume _ _ _ _ ⟨ok.opened,pre,mail⟩).2.2.1
      exact ⟨_,rfl,(SecondWriter.safe p q).dispatch ok.writer (.settle ready),
        ((ResponsesPort.safe _).transition _ _ _ v take).1⟩
  · cases hit with
    | wire active quiet edge =>
      have stay := edge.2.2.1
      rw [quiet] at stay
      exact ⟨ok.writer,ok.opened,⟨_,ResponsesPort.append _ pre (.cons edge .nil)⟩,
        Eq.trans stay ok.joined,by intro l eq; cases eq; contradiction⟩
    | answer ready text mail =>
      have take := (ResponseCustody.consume _ _ _ _ ⟨ok.opened,pre,mail⟩).2.2.1
      exact ⟨.next ok.writer (.answer ready text),ok.opened,⟨_,ResponsesPort.append _ pre (.cons take .nil)⟩,
        congrArg (fun u => Session.posted p.cfg u q.text) ok.joined,by simp⟩
    | @deliver d s l ready host ticket =>
      have line := ((SecondWriter.safe p q).reachable ok.writer).2.1
      have reach := (SecondWriter.paid_window p q line).1
      have send : ResponsesPort.Opened (second p q a l) :=
        ⟨reach,by simp [second,two,Session.step,pending,ticket]⟩
      exact ⟨.next ok.writer (.deliver ready host ticket),send,⟨[],.nil⟩,rfl,by simp⟩
    | reserve ready tool mail =>
      exact ⟨.next ok.writer (.reserve ready tool),ok.opened,⟨_,pre⟩,ok.joined,fun _ _ => ⟨_,mail⟩⟩
    | settle ready mail =>
      have take := (ResponseCustody.consume _ _ _ _ ⟨ok.opened,pre,mail⟩).2.2.1
      exact ⟨.next ok.writer (.settle ready),ok.opened,⟨_,ResponsesPort.append _ pre (.cons take .nil)⟩,
        congrArg (fun u => Session.posted p.cfg u q.turn.receipt) ok.joined,by simp⟩

end Coder.System.WriterPort
