import Coder.System.Bridge
import Coder.System.Interleave

/-! Scoped routing contract, not a Rust wire format. The host binds each
packet to the writer incarnation which issued it. The pair (slot, birth)
is globally unique within this scope. Independent slots do not share files.
An acknowledgment is not authority to create a new write. -/
namespace Coder.System.Fence
open Bridge

@[coder_level 0] structure Address where
  slot : Nat
  birth : Nat
  deriving DecidableEq

@[coder_level 1] structure Packet where
  origin : Address
  key : Lease.Key
  attempt : Nat
  result : Ack

@[coder_level 0] def Packet.event (x : Packet) := x.result.event x.key x.attempt

@[coder_level 1] def Matches (phase : Reservation.Phase) : Ack → Prop
  | .saved b => (Reservation.view phase).2 = some b
  | _ => True

@[coder_level 2] def Accept (atSlot : Address) (s : State) (x : Packet) : Prop :=
  x.origin = atSlot ∧ s.window = .owed x.key (.writing x.attempt) ∧ Matches s.front.1 x.result

variable (p : Profile)

@[coder_level 3] theorem exact_route {s : State} (reach : Reachable (system p) s)
    (dst : Address) (x : Packet) :
    Accept dst s x ↔ x.origin = dst ∧ ∃ t, Step p s x.event t := by
  constructor
  · rintro ⟨addr,openWrite,matchAck⟩
    obtain ⟨b,held,⟨u,_,fail,_⟩,⟨z,uncertain⟩,t,paid,_⟩ := enabled p reach openWrite
    refine ⟨addr,?_⟩
    cases x with
    | mk i k a r => cases r with
      | failed => exact ⟨_,fail⟩
      | uncertain => exact ⟨_,uncertain⟩
      | saved c =>
        have eq : b = c := Option.some.inj (held.symm.trans matchAck)
        subst c; exact ⟨_,paid⟩
  · rintro ⟨addr,t,hit⟩
    have auth := (safe p).dispatch reach hit
    cases x with
    | mk i k a r => cases r with
      | saved b => exact ⟨addr,auth.1,auth.2.2.1⟩
      | failed | uncertain => exact ⟨addr,auth.1,trivial⟩

@[coder_level 3] theorem produced {s : State} {xs : List Event} (path : Trace p (initial p) xs s)
    {dst x} (pass : Accept dst s x) :
    ∃ b pre post, xs = pre ++ .write x.key x.attempt b :: post ∧
      (∀ e ∈ post, ∃ j, e = Event.stale j) ∧
      (Reservation.view s.front.1).2 = some b ∧ x.origin = dst ∧
      (∀ c, x.result = .saved c → c = b) := by
  obtain ⟨b,held,_⟩ := enabled p (path.reachable (.start rfl)) pass.2.1
  rcases write_origin p path pass.2.1 held with ⟨rfl,_⟩ | ⟨pre,post,order,inert⟩
  · cases pass.2.1
  refine ⟨b,pre,post,order,inert,held,pass.1,?_⟩
  intro c eq
  have a := pass.2.2
  rw [eq] at a
  exact Option.some.inj (Eq.trans (Eq.symm a) held)

@[coder_level 3] theorem consumes {s t dst x} (pass : Accept dst s x) (hit : Step p s x.event t)
    {ys u} (later : Trace p t ys u) (r : Ack) : ¬ Accept dst u {x with result := r} := by
  have past : Retired x.attempt t.window := by
    cases x with
    | mk i k a ack =>
      cases ack <;> cases hit <;> first | exact Nat.lt_succ_self _ | trivial
  have suffix : Retired x.attempt u.window := by
    clear hit pass
    induction later with
    | nil => exact past
    | cons step _ ih => exact ih (advances p past step)
  intro more
  have window : u.window = .owed x.key (.writing x.attempt) := more.2.1
  rw [window] at suffix
  exact Nat.lt_irrefl _ suffix

variable (profiles : Nat → Profile) (birth : Nat → Nat)
@[coder_level 3] def family := interleave (fun i => system (profiles i))

-- A refused packet is an observable stutter, not a write at its origin.
@[coder_level 3] inductive Deliver (i : Nat) (x : Packet) : (Nat → State) → Bool → (Nat → State) → Prop where
  | refuse {s} : ¬ Accept ⟨i,birth i⟩ (s i) x → Deliver i x s false s
  | take {s t} : Accept ⟨i,birth i⟩ (s i) x → (family profiles).step s (i,x.event) t → Deliver i x s true t

@[coder_level 3] theorem isolate {s t i x yes} (reach : Reachable (family profiles) s)
    (delivery : Deliver profiles birth i x s yes t) :
    Reachable (family profiles) t ∧
    (∀ j, j ≠ i → t j = s j) ∧
    (yes = true ↔ Accept ⟨i,birth i⟩ (s i) x) ∧
    (x.origin ≠ ⟨i,birth i⟩ → t = s ∧ yes = false) ∧
    (yes = true → EffectAllowed (profiles i) (s i) x.event) := by
  cases delivery with
  | refuse off => exact ⟨reach,fun _ _ => rfl,by simp [off],fun _ => ⟨rfl,rfl⟩,by simp⟩
  | take ok hit =>
    have good := interleave_safe (fun j => system (profiles j)) (fun j => safe (profiles j))
    exact ⟨.next reach hit,hit.2,iff_of_true rfl ok,fun bad => False.elim (bad ok.1),
      fun _ => good.dispatch reach hit⟩

@[coder_level 3] theorem total {s} (reach : Reachable (family profiles) s) (i : Nat) (x : Packet) :
    ∃ yes t, Deliver profiles birth i x s yes t := by
  by_cases pass : Accept ⟨i,birth i⟩ (s i) x
  · have localReach := (focus (fun j => system (profiles j)) i).reachable reach
    obtain ⟨_,u,hit⟩ := (exact_route (profiles i) localReach _ _).mp pass
    refine ⟨true,fun j => if j = i then u else s j,.take pass ?_⟩
    exact ⟨by simp only [ite_true]; exact hit,fun j ne => ite_eq_right ne⟩
  · exact ⟨false,s,.refuse pass⟩

@[coder_level 2] theorem exclusive {i j a b x u v}
    (one : Accept ⟨i,a⟩ u x) (two : Accept ⟨j,b⟩ v x) : i = j ∧ a = b :=
  Address.mk.inj (one.1.symm.trans two.1)

open Bridge.Example in
@[coder_level 4] theorem collision (graph : Bool) :
    let p := exampleProfile graph
    let q := {p with fd := {p.fd with ino := p.fd.ino+1}}
    let l : Sigil.Ledger := ⟨63,[visit p]⟩
    let r := GoalResume.billed .complete 2
    let s := waiting p l r false
    let t := waiting q l r false
    let b := frozen p l r false
    let packet (result : Ack) : Packet := ⟨⟨3,7⟩,key,1,result⟩
    p.fd ≠ q.fd ∧ Reachable (system p) s ∧ Reachable (system q) t ∧
    (∃ u, Step p s (.commit key 1 b) u) ∧ (∃ u, Step q t (.commit key 1 b) u) ∧
    (∀ result, routeAck s.window key 1 result = some (result.event key 1) ∧
       routeAck t.window key 1 result = some (result.event key 1) ∧
       ¬ Accept ⟨4,7⟩ t (packet result) ∧ ¬ Accept ⟨3,8⟩ s (packet result)) ∧
    Accept ⟨3,7⟩ s (packet (.saved b)) ∧ Accept ⟨3,7⟩ s (packet .failed) := by
  intro p q l r s t b packet
  obtain ⟨one,_,_,_,_,u,first,_⟩ := productive p (l := l) (r := r) rfl rfl false
  obtain ⟨two,_,_,_,_,v,second,_⟩ := productive q (l := l) (r := r) rfl rfl false
  refine ⟨fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg LockIdentity.Identity.ino h),
    one,two,⟨u,first⟩,⟨v,second⟩,?_,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,trivial⟩⟩
  intro result
  refine ⟨rfl,rfl,?_,?_⟩ <;> intro h <;> cases h.1

end Coder.System.Fence
