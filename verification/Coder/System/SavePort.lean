import Coder.System.Coupled
import Coder.System.Fence

/-! One explicit resume and a delayed save result. The producer reports
noncommit, uncertainty, or confirmation for the held payload. No other
host label may write or settle. Publication here is confirmed *logical*
publication; neither silence nor a generic I/O error proves noncommit. -/
namespace Coder.System.SavePort
open Bridge (Ack)

@[coder_level 1] structure Key where
  address : Fence.Address
  writer : Lease.Key
  attempt : Nat
  binding : Reservation.Binding

@[coder_level 1] abbrev State := Coupled.State Bridge.State Key Ack
@[coder_level 1] abbrev Event := Coupled.Event Bridge.Event Key Ack
@[coder_level 0] def packet (k : Key) (r : Ack) : Fence.Packet :=
  ⟨k.address,k.writer,k.attempt,r⟩

@[coder_level 1] def route : Port.Event Key Ack → Option Bridge.Event
  | .issue k => some (.write k.writer k.attempt k.binding)
  | .consume k r => some (r.event k.writer k.attempt)
  | _ => none

@[coder_level 1] def fits (k : Key) : Ack → Prop
  | .saved b => b = k.binding
  | _ => True

variable (p : Bridge.Profile) (dst : Fence.Address)
@[coder_level 1] def check : Event → Prop
  | .localStep (.write ..) | .localStep (.failed ..) | .localStep (.uncertain ..)
  | .localStep (.commit ..) => False
  | .operation (.issue k) => k.address = dst
  | .operation (.produce k r) => fits k r
  | _ => True

@[coder_invariant, coder_level 1] def Quiet (s : Bridge.State) : Prop :=
  ∀ w a, s.window ≠ .owed w (.writing a)

@[coder_invariant, coder_level 2] def Pending (s : Bridge.State) (k : Key) : Prop :=
  k.address = dst ∧ s.window = .owed k.writer (.writing k.attempt) ∧
  (Reservation.view s.front.1).2 = some k.binding

@[coder_invariant, coder_level 3] def Joined (s : State) : Prop :=
  match s.channel.slot with
  | none => Quiet s.host
  | some (k,f) => Pending dst s.host k ∧ ∀ r, f = .answered r → fits k r

@[coder_level 3] def Authority (s : State) : Event → Prop
  | .operation (.launch k) => Pending dst s.host k ∧
      Bridge.Authority p s.host (.write k.writer k.attempt k.binding)
  | .operation (.produce k r) | .operation (.enqueue k r) =>
      Pending dst s.host k ∧ Fence.Accept dst s.host (packet k r)
  | .operation (.consume k r) => Fence.Accept dst s.host (packet k r) ∧
      s.channel.queue = some (k,r) ∧ Bridge.Owns p s.host.desk k.writer
  | e => check dst e

@[coder_level 3] def profile : Coupled.Profile Bridge.State Bridge.Event Key Ack :=
  ⟨Bridge.system p,route,check dst,Joined dst,Authority p dst⟩
@[coder_level 3] abbrev system := Coupled.system (profile p dst)

@[coder_level 2] theorem accept {s k r} (h : Pending dst s k) (ok : fits k r) :
    Fence.Accept dst s (packet k r) := by
  refine ⟨h.1,h.2.1,?_⟩
  cases r with
  | saved b => change b = k.binding at ok; subst b; exact h.2.2
  | _ => trivial

@[coder_level 3] theorem active {s k} (v : Bridge.Valid p s) (h : Pending dst s k) :
    Bridge.Authority p s (.write k.writer k.attempt k.binding) := by
  obtain ⟨d,⟨ph,xs⟩,w⟩ := s
  obtain ⟨_,eq,held⟩ := h
  change w = _ at eq
  subst w
  cases ph with
  | held u b i =>
    have eq : b = k.binding := Option.some.inj held
    subst b
    obtain ⟨owns,permit,fresh⟩ := Bridge.holding p v
    exact ⟨owns,rfl,permit,fresh⟩
  | _ => cases held

@[coder_level 2] theorem occupied {s : State} {k f} (j : Joined dst s)
    (eq : s.channel.slot = some (k,f)) :
    Pending dst s.host k ∧ ∀ r, f = .answered r → fits k r := by
  unfold Joined at j; rwa [eq] at j

@[coder_level 3] theorem local_frame {s t : Bridge.State} {c e} (j : Joined dst ⟨s,c⟩)
    (allow : check dst (.localStep e)) (hit : Bridge.Step p s e t) : Joined dst ⟨t,c⟩ := by
  cases hit with
  | stale => exact j
  | write | failed | uncertain | commit => contradiction
  | _ =>
    unfold Joined at j ⊢
    cases eq : c.slot with
    | none => simp [Quiet]
    | some pair =>
      obtain ⟨k,f⟩ := pair
      simp [eq,Pending] at j

@[coder_level 3] theorem preserve (s : State) (e : Event) (t : State)
    (v : Coupled.Valid (profile p dst) s) (hit : Coupled.Step (profile p dst) s e t) :
    Authority p dst s e ∧ Joined dst t := by
  obtain ⟨s,c⟩ := s
  obtain ⟨t,d⟩ := t
  obtain ⟨v,ok,j⟩ := v
  obtain ⟨allow,h,g⟩ := hit
  change Bridge.Valid p s at v
  change Joined dst ⟨s,c⟩ at j
  change check dst e at allow
  cases e with
  | localStep e =>
    change d = c at g
    subst d
    exact ⟨allow,local_frame p dst j allow h⟩
  | operation e =>
    change Port.Step c e d at g
    cases g with
    | issue eq =>
      change Bridge.Step p s (.write ..) t at h
      cases h
      exact ⟨allow,⟨allow,rfl,rfl⟩,by simp⟩
    | launch eq =>
      change t = s at h; subst t
      have pen := (occupied dst j eq).1
      exact ⟨⟨pen,active p dst v pen⟩,pen,by simp⟩
    | produce eq =>
      change t = s at h; subst t
      have pen := (occupied dst j eq).1
      exact ⟨⟨pen,accept dst pen allow⟩,pen,by rintro _ h; cases h; exact allow⟩
    | enqueue eq _ =>
      change t = s at h; subst t
      have pen := occupied dst j eq
      refine ⟨⟨pen.1,accept dst pen.1 (pen.2 _ rfl)⟩,?_⟩
      unfold Joined; simp only [eq]; exact pen
    | @consume k r eq =>
      have pen := occupied dst j (ok.2 _ _ eq)
      refine ⟨⟨accept dst pen.1 (pen.2 _ rfl),eq,(active p dst v pen.1).1⟩,?_⟩
      change Bridge.Step p s (r.event k.writer k.attempt) t at h
      change Quiet t
      cases r <;> cases h <;> simp [Quiet]
    | reject _ =>
      change t = s at h; subst t
      exact ⟨trivial,j⟩

@[coder_level 3] theorem safe : Safe (system p dst) := by
  apply Coupled.safe _ (Bridge.safe p) _ (preserve p dst)
  rintro ⟨s,c⟩ ⟨rfl,rfl⟩
  change Quiet (Bridge.initial p)
  simp [Quiet,Bridge.initial]
end Coder.System.SavePort
