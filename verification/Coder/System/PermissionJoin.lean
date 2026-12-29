import Coder.System.PermissionHistory
import Coder.System.PermissionWire

/-! One permission-reply stream. Only callbacks are counted against the
outbound capacity in this model; it is not a capacity bound for other RPCs
on a shared device. No peer effect is inferred from a reply. -/
namespace Coder.System.PermissionJoin
open PermissionLoop (Route Packet)

@[coder_level 1] abbrev Frame := PermissionWire.Frame Packet
@[coder_level 1] structure State where
  client : PermissionLoop.State
  wire : PermissionWire.State Packet

@[coder_level 1] inductive Event where
  | prompt (text : Nat)
  | issue (q : PermissionLoop.Question)
  | report (cancelled : Bool)
  | answer (yes : Bool) (p : Packet) (ok : Bool)
  | finish
  | interrupt
  | fault
  | take (f : Frame)
  | write (f : Frame)
  | read (f : Frame)
  | fail

@[coder_level 1] def clientEvent : Event → Option PermissionLoop.Event
  | .prompt x => some (.prompt x)
  | .issue q => some (.issue q)
  | .report b => some (.report b)
  | .answer yes _ true => some (.answer yes)
  | .answer _ _ false => some .fault
  | .finish => some .finish
  | .interrupt => some .interrupt
  | .fault => some .fault
  | .read _ => some .receive
  | _ => none

@[coder_level 1] def wireEvent : Event → Option (PermissionWire.Event Packet)
  | .answer _ p true => some (.enqueue p)
  | .answer _ p false => some (.reject p)
  | .take f => some (.take f)
  | .write f => some (.write f)
  | .read f => some (.read f)
  | .fail => some .fail
  | _ => none

-- The read label is selected by the pipe. No direct check against the client
-- queue or its authorization is part of Step.
@[coder_level 2] def Supply (r : Route) (s : State) : Event → Prop
  | .answer yes p _ => ∃ q, s.client.pending = some q ∧ p = PermissionLoop.make r s.client q yes
  | _ => True

@[coder_level 3] def Step (r : Route) (s : State) (e : Event) (t : State) : Prop :=
  Supply r s e ∧
  (match clientEvent e with
   | none => t.client = s.client
   | some f => PermissionLoop.next r s.client f = some t.client) ∧
  (match wireEvent e with
   | none => t.wire = s.wire
   | some f => PermissionWire.Step s.wire f t.wire)

@[coder_invariant, coder_level 3] def Linked (s : State) : Prop :=
  s.wire.sent.map PermissionWire.Frame.payload = PermissionLoop.accepted s.client ∧
  s.wire.read.map PermissionWire.Frame.payload = s.client.read

@[coder_invariant, coder_level 3] def Valid (r : Route) (s : State) : Prop :=
  PermissionLoop.Valid r s.client ∧ PermissionWire.Valid s.wire ∧ Linked s

@[coder_level 3] def LocalChecks (r : Route) (s : State) (e : Event) : Prop :=
  (match clientEvent e with | none => True | some f => PermissionLoop.Allowed r s.client f) ∧
  (match wireEvent e with | none => True | some f => PermissionWire.Allowed s.wire f) ∧
  match e with
  | .read f => PermissionLoop.Authorized r f.payload ∧ f.index = f.payload.occurrence ∧
      ∃ ps, s.client.queued = f.payload :: ps
  | .answer _ p _ => PermissionLoop.Authorized r p
  | _ => True

-- Local authorization of a packet cannot by itself bind it to the pending
-- dialog. Keep the binding in the effect contract even on failed enqueue.
@[coder_level 3] def Allowed (r : Route) (s : State) (e : Event) : Prop :=
  LocalChecks r s e ∧ Supply r s e

@[coder_level 3] def system (r : Route) : Machine State Event :=
  ⟨(· = ⟨PermissionLoop.initial r,{}⟩),Step r,Valid r,Allowed r⟩

@[coder_level 3] def loop (r : Route) : Projection (system r) (PermissionLoop.system r) where
  state := State.client
  event := clientEvent
  start := fun _ h => by cases h; rfl
  simulate := by
    intro s e t h
    have x := h.2.1
    cases eq : clientEvent e <;> rw [eq] at x <;> exact x

@[coder_level 3] def wire (r : Route) : Projection (system r) (PermissionWire.system Packet) where
  state := State.wire
  event := wireEvent
  start := fun _ h => by cases h; rfl
  simulate := by
    intro s e t h
    have x := h.2.2
    cases eq : wireEvent e <;> rw [eq] at x <;> exact x

-- FIFO and the two log equalities force a unique matching receiver slot.
@[coder_level 3] theorem align {s : State} {r f w}
    (v : Valid r s) (edge : PermissionWire.Step s.wire (.read f) w) :
    PermissionLoop.Authorized r f.payload ∧ f.index = f.payload.occurrence ∧
      ∃ ps, s.client.queued = f.payload :: ps := by
  have idx : PermissionWire.Next s.wire s.wire.read.length f ∧ _ :=
    ((PermissionWire.safe (α := Packet)).transition _ _ _ v.2.1 edge).1
  cases edge with
  | read h =>
    have log := v.2.2.1
    rw [v.2.1.fifo,v.2.1.delivery,h] at log
    simp only [List.map_append,List.map_cons,List.append_assoc,List.cons_append,
      v.2.2.2,PermissionLoop.accepted,List.append_cancel_left_eq] at log
    obtain ⟨auth,n⟩ := PermissionLoop.head v.1 log.symm
    rw [← v.2.2.2,List.length_map] at n
    exact ⟨auth,idx.1.1.trans n.symm,_,log.symm⟩

@[coder_level 3] theorem preserve {r s e t} (v : Valid r s) (h : Step r s e t) : Linked t := by
  obtain ⟨input,client,port⟩ := h
  obtain ⟨sent,old⟩ := v.2.2
  unfold Linked
  generalize t.wire = w at port ⊢
  cases e <;> simp only [clientEvent,wireEvent,Supply] at input client port
  case read f =>
    obtain ⟨_,_,ps,eq⟩ := align v port
    simp [PermissionLoop.next,eq] at client
    cases port
    rw [← client]
    exact ⟨by simpa [PermissionLoop.accepted,eq] using sent, by simp [old]⟩
  case answer yes p ok =>
    obtain ⟨q,eq,rfl⟩ := input
    cases ok <;> simp only at client port
    · cases port
      simp [PermissionLoop.next] at client
      rw [← client.2]; exact ⟨sent,old⟩
    · cases port
      simp [PermissionLoop.next,eq] at client
      rw [← client]
      simp [PermissionWire.push,PermissionLoop.accepted,sent,old]
  case take => cases port; rw [client]; exact ⟨sent,old⟩
  case write => cases port; rw [client]; exact ⟨sent,old⟩
  case fail => cases port; rw [client]; exact ⟨sent,old⟩
  all_goals
    rw [port]
    simp [PermissionLoop.next] at client
    repeat' split at client
    all_goals try simp at client
    all_goals
      first | rw [← client.2] | rw [← client]
      exact ⟨sent,old⟩

@[coder_level 3] theorem safe (r : Route) : Safe (system r) := by
  apply combine (loop r) (wire r) (PermissionLoop.safe r) PermissionWire.safe Linked
  · exact fun _ => Iff.rfl
  · rintro s (rfl : s = _); exact ⟨rfl,rfl⟩
  intro s e t valid edge
  change Valid r s at valid
  change Step r s e t at edge
  refine ⟨⟨⟨?_,?_,?_⟩,edge.1⟩,preserve valid edge⟩
  · have step := edge.2.1
    cases h : clientEvent e with
    | none => trivial
    | some f =>
      rw [h] at step
      exact ((PermissionLoop.safe r).transition _ f _ valid.1 step).1
  · have step := edge.2.2
    cases h : wireEvent e with
    | none => trivial
    | some f =>
      rw [h] at step
      exact (PermissionWire.safe.transition _ f _ valid.2.1 step).1
  · cases e <;> try trivial
    · obtain ⟨_,_,rfl⟩ := edge.1
      exact PermissionLoop.authentic ..
    · exact align valid edge.2.2

end Coder.System.PermissionJoin
