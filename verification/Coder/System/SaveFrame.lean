import Coder.System.SavePort

/-! Field support for the delayed-save machine. The entire label, including
its proposed result, is fixed. Copied fields are not operational reads.
Permission has its own support even on ill-formed states and rejected offers. -/
namespace Coder.System.SaveFrame
open SavePort

@[coder_level 0] inductive Cell where
  | slot | queue | issued | retired
  deriving DecidableEq

@[coder_level 0] abbrev Channel := Port.State Key Bridge.Ack
@[coder_level 0] abbrev Message := Port.Event Key Bridge.Ack

namespace Cell
@[coder_level 0] def Same (s t : Channel) : Cell → Prop
  | .slot => s.slot = t.slot
  | .queue => s.queue = t.queue
  | .issued => s.issued = t.issued
  | .retired => s.retired = t.retired

@[coder_level 1] def Agree (s t : Channel) (fs : List Cell) : Prop :=
  ∀ f ∈ fs, Same s t f

@[coder_level 1] def reads : Message → List Cell
  | .issue _ => [.slot,.issued]
  | .launch _ | .produce .. => [.slot]
  | .enqueue .. => [.slot,.queue]
  | .consume .. => [.queue,.retired]
  | .reject .. => [.queue]

@[coder_level 1] def writes : Message → List Cell
  | .issue _ => [.slot,.issued]
  | .launch _ | .produce .. => [.slot]
  | .enqueue .. => [.queue]
  | .consume .. => [.slot,.queue,.retired]
  | .reject .. => []

@[coder_level 1] def permissionReads : Message → List Cell
  | .reject .. => [.queue]
  | _ => [.slot,.queue]

variable {s t u : Channel} {e : Message}

@[coder_level 1] theorem frame (hit : Port.Step s e t) (f : Cell) (out : f ∉ writes e) :
    Same s t f := by
  cases hit <;> cases f <;> first | rfl | exact False.elim (out (by simp [writes]))

@[coder_level 1] theorem replay (hit : Port.Step s e t) (h : Agree s u (reads e)) :
    ∃ v, Port.Step u e v ∧ Agree t v (writes e) := by
  cases hit <;> simp [Agree,reads,Same] at h
  case issue off =>
    exact ⟨_,.issue (h.1.symm.trans off),by simp [Agree,writes,Same,h.2]⟩
  case launch ready =>
    exact ⟨_,.launch (h.symm.trans ready),by simp [Agree,writes,Same]⟩
  case produce live =>
    exact ⟨_,.produce (h.symm.trans live),by simp [Agree,writes,Same]⟩
  case enqueue done empty =>
    exact ⟨_,.enqueue (h.1.symm.trans done) (h.2.symm.trans empty),by simp [Agree,writes,Same]⟩
  case consume queued =>
    exact ⟨_,.consume (h.1.symm.trans queued),by simp [Agree,writes,Same,h.2]⟩
  case reject bad =>
    exact ⟨_,.reject (fun eq => bad (h.trans eq)),by simp [Agree,writes]⟩

@[coder_level 1] theorem permission_support (h : Agree s t (permissionReads e)) :
    Port.Allowed s e ↔ Port.Allowed t e := by
  cases e <;> simp [Agree,permissionReads,Same] at h <;> simp_all only [Port.Allowed]
end Cell

@[coder_level 0] inductive Field where
  | host (part : Bridge.Part)
  | channel (cell : Cell)
  deriving DecidableEq

@[coder_level 0] def Same (s t : State) : Field → Prop
  | .host part => Bridge.Same s.host t.host part
  | .channel cell => Cell.Same s.channel t.channel cell

@[coder_level 1] def Agree (s t : State) (fs : List Field) : Prop :=
  ∀ f ∈ fs, Same s t f

@[coder_level 0] def fields (hs : List Bridge.Part) (cs : List Cell) :=
  hs.map Field.host ++ cs.map Field.channel

@[coder_level 1] theorem agree_fields {s t : State} {hs cs} :
    Agree s t (fields hs cs) ↔ Bridge.Agree s.host t.host hs ∧ Cell.Agree s.channel t.channel cs := by
  constructor
  · intro h
    have host (a : Bridge.Part) (ha : a ∈ hs) : Bridge.Same s.host t.host a :=
      h (.host a) (by simp [fields,ha])
    exact ⟨⟨host .desk,host .front,host .window⟩,fun c hc => h (.channel c) (by simp [fields,hc])⟩
  · rintro ⟨⟨d,n,w⟩,c⟩ f mem
    cases f with
    | host a =>
      simp [fields] at mem
      cases a with
      | desk => exact d mem
      | front => exact n mem
      | window => exact w mem
    | channel a => exact c a (by simpa [fields] using mem)

@[coder_level 0] def hostEvent : Event → Option Bridge.Event
  | .localStep a => some a
  | .operation a => route a

@[coder_level 0] def support {E F : Type} (f : E → List F) : Option E → List F
  | none => []
  | some a => f a

@[coder_level 2] def reads (e : Event) :=
  fields (support Bridge.reads (hostEvent e)) (support Cell.reads (Coupled.channelEvent e))

@[coder_level 2] def writes (e : Event) :=
  fields (support Bridge.writes (hostEvent e)) (support Cell.writes (Coupled.channelEvent e))

variable (p : Bridge.Profile) (dst : Fence.Address)

@[coder_level 2] theorem step_iff {s t : State} {e : Event} :
    (system p dst).step s e t ↔ check dst e ∧
      Coupled.Move (Bridge.system p) s.host (hostEvent e) t.host ∧
      Coupled.Move (Port.system Key Bridge.Ack) s.channel (Coupled.channelEvent e) t.channel := by
  cases e <;> rfl

@[coder_level 3] theorem frame {s t : State} {e : Event} (hit : (system p dst).step s e t)
    (f : Field) (out : f ∉ writes e) : Same s t f := by
  obtain ⟨_,h,c⟩ := (step_iff p dst).mp hit
  cases f with
  | host a =>
    change Bridge.Same s.host t.host a
    cases he : hostEvent e with
    | none => simp only [he,Coupled.Move] at h; rw [h]; cases a <;> rfl
    | some b =>
      rw [he] at h
      exact Bridge.frame p (e := b) h a (by simpa [writes,fields,he,support] using out)
  | channel a =>
    change Cell.Same s.channel t.channel a
    cases he : Coupled.channelEvent e with
    | none => simp only [he,Coupled.Move] at c; rw [c]; cases a <;> rfl
    | some b =>
      rw [he] at c
      exact Cell.frame (e := b) c a (by simpa [writes,fields,he,support] using out)

@[coder_level 3] theorem host_replay {s t u : Bridge.State} {a : Option Bridge.Event}
    (hit : Coupled.Move (Bridge.system p) s a t)
    (h : Bridge.Agree s u (support Bridge.reads a)) :
    ∃ v, Coupled.Move (Bridge.system p) u a v ∧ Bridge.Agree t v (support Bridge.writes a) := by
  cases a with
  | none => exact ⟨u,rfl,by simp [Bridge.Agree,support]⟩
  | some b => exact Bridge.replay p (e := b) hit h

@[coder_level 1] theorem channel_replay {s t u : Channel} {a : Option Message}
    (hit : Coupled.Move (Port.system Key Bridge.Ack) s a t)
    (h : Cell.Agree s u (support Cell.reads a)) :
    ∃ v, Coupled.Move (Port.system Key Bridge.Ack) u a v ∧ Cell.Agree t v (support Cell.writes a) := by
  cases a with
  | none => exact ⟨u,rfl,by simp [Cell.Agree,support]⟩
  | some b => exact Cell.replay (e := b) hit h

-- The check is label-only; the two replayed moves use exactly the original label.
@[coder_level 3] theorem replay {s t u : State} {e : Event}
    (hit : (system p dst).step s e t) (h : Agree s u (reads e)) :
    ∃ v, (system p dst).step u e v ∧ Agree t v (writes e) := by
  obtain ⟨checkLabel,host,channel⟩ := (step_iff p dst).mp hit
  obtain ⟨hh,hc⟩ := agree_fields.mp h
  obtain ⟨x,hx,eqx⟩ := host_replay p host hh
  obtain ⟨y,hy,eqy⟩ := channel_replay channel hc
  exact ⟨⟨x,y⟩,(step_iff p dst).mpr ⟨checkLabel,hx,hy⟩,agree_fields.mpr ⟨eqx,eqy⟩⟩

-- Launch checks write authority without issuing a second Bridge.write.
-- Produce and enqueue need the pending binding even on a negative answer.
-- Consume already routes to Bridge: its permission reads cover Owns and
-- the writing window, and also the front on the saved branch.
@[coder_level 1] def extra : Event → List Bridge.Part
  | .operation (.launch _) => [.desk,.front,.window]
  | .operation (.produce ..) | .operation (.enqueue ..) => [.front,.window]
  | _ => []

@[coder_level 2] def permissionReads (e : Event) :=
  fields (support Bridge.permissionReads (hostEvent e) ++ extra e)
    (support Cell.permissionReads (Coupled.channelEvent e))

@[coder_level 3] theorem authority_support {s t : State} {e : Event}
    (h : Agree s t (permissionReads e)) : Authority p dst s e ↔ Authority p dst t e := by
  obtain ⟨hh,hc⟩ := agree_fields.mp h
  cases e with
  | localStep _ => rfl
  | operation a =>
    cases a with
    | issue | reject => rfl
    | launch | produce | enqueue =>
      simp [Bridge.Agree,support,hostEvent,route,extra] at hh
      simp_all only [Authority,Pending,Bridge.Authority,Fence.Accept]
    | consume k r =>
      have q : s.channel.queue = t.channel.queue := hc .queue (by simp [Coupled.channelEvent,
        support,Cell.permissionReads])
      cases r <;>
        simp [Bridge.Agree,support,hostEvent,route,extra,Bridge.Ack.event,Bridge.permissionReads,
          Bridge.reads] at hh <;>
        simp_all only [Authority,Fence.Accept,packet,Fence.Matches]

@[coder_level 3] theorem permission_support {s t : State} {e : Event}
    (h : Agree s t (permissionReads e)) :
    (system p dst).permitted s e ↔ (system p dst).permitted t e := by
  obtain ⟨hh,hc⟩ := agree_fields.mp h
  have host : Coupled.Granted (Bridge.system p) s.host (hostEvent e) ↔
      Coupled.Granted (Bridge.system p) t.host (hostEvent e) := by
    cases eq : hostEvent e with
    | none => rfl
    | some b =>
      rw [eq] at hh
      exact Bridge.permission_support p (e := b)
        ⟨fun m => hh.1 (List.mem_append_left _ m),
         fun m => hh.2.1 (List.mem_append_left _ m),fun m => hh.2.2 (List.mem_append_left _ m)⟩
  have channel : Coupled.Granted (Port.system Key Bridge.Ack) s.channel (Coupled.channelEvent e) ↔
      Coupled.Granted (Port.system Key Bridge.Ack) t.channel (Coupled.channelEvent e) := by
    cases eq : Coupled.channelEvent e with
    | none => rfl
    | some b =>
      rw [eq] at hc
      exact Cell.permission_support (e := b) hc
  have full := and_congr host (and_congr channel (authority_support p dst h))
  cases e <;> exact full

@[coder_level 1] theorem separates {s t : State} (h : ∀ f, Same s t f) : s = t := by
  rcases s with ⟨⟨d,n,w⟩,⟨a,b,i,r⟩⟩
  rcases t with ⟨⟨d',n',w'⟩,⟨a',b',i',r'⟩⟩
  have : d = d' := h (.host .desk)
  have : n = n' := h (.host .front)
  have : w = w' := h (.host .window)
  have : a = a' := h (.channel .slot)
  have : b = b' := h (.channel .queue)
  have : i = i' := h (.channel .issued)
  have : r = r' := h (.channel .retired)
  subst_vars; rfl

end Coder.System.SaveFrame
