import Coder.System.PairPort
import Coder.System.PrivateGate

/-! A paid window, one input history, and fresh independent authority samples.
Both machines consume the same writer label. They do not assume agreement on
its destination. Keep the last authorized node as provenance after closing. -/
namespace Coder.System.PairJoin
open SecondWriter (Plan)

@[coder_level 1] structure State where
  auth : PairAuthority.State
  io : PairPort.State

@[coder_level 1] inductive Event where
  | sample (seen : Option PairAuthority.Scope)
  | writer (e : PairPort.Event)

@[coder_level 1] def authEvent : Event → Option PairAuthority.Event
  | .sample s => some (.sample s)
  | .writer (.localStep (.advance e)) => some (.act e)
  | _ => none

@[coder_level 1] def portEvent : Event → Option PairPort.Event
  | .sample _ => none
  | .writer e => some e

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (dst : Fence.Address)

-- Rebase without promoting arbitrary locally valid states to starting states.
@[coder_level 3] def segment : Machine PairAuthority.State PairAuthority.Event :=
  let m := PairAuthority.system p q a
  ⟨Reachable m,m.step,Reachable m,m.permitted⟩

@[coder_level 3] theorem segment_safe : Safe (segment p q a) :=
  ⟨fun _ h => h,fun _ _ _ h edge => ⟨(PairAuthority.safe p q a).dispatch h edge,.next h edge⟩⟩

@[coder_invariant, coder_level 3] def Linked (x : SecondWriter.Node) : PairPort.Host → Prop
  | .idle y _ | .writing y _ | .unknown y _ => x = y
  | .published d k => PublishPair.Submit p q x k.writer k.payload true d

@[coder_level 3] theorem deterministic {x e y z}
    (u : SecondWriter.Step p q x e y) (v : SecondWriter.Step p q x e z) : y = z := by
  cases u with
  | deliver _ _ g =>
    cases v with
    | deliver _ _ h => rw [Option.some.inj (g.symm.trans h)]
  | _ => cases v; rfl

@[coder_level 3] theorem parallel {x h j ev}
    (same : Linked p q x h)
    (right : Coupled.Move (PairPort.host p q dst) h
      (PairPort.route ev) j) : Linked p q x j := by
  cases ev with
  | issue k =>
    change PairPort.Move p q dst h (.write k) j at right
    cases right; exact same
  | consume k r =>
    change PairPort.Move p q dst h (.consume k r) j at right
    cases right with
    | saved accept => change _ = _ at same; rw [same]; exact accept
    | _ => exact same
  | _ => change j = h at right; rwa [right]

variable (i : WriterGate.Inputs)

@[coder_level 3] def Screen (s : State) (e : Event) : Prop :=
  s.auth.writer.2 = .paid → (∃ f, authEvent e = some (.act f)) →
    (WriterGate.result p q i).2 = .delivered

@[coder_level 3] def Init (s : State) :=
  Reachable (PairAuthority.system p q a) s.auth ∧ s.auth.writer.2 = .paid ∧
  s.io = ⟨.idle s.auth.writer 0,{}⟩

@[coder_level 3] def Step (s : State) (e : Event) (t : State) :=
  Screen p q i s e ∧ Coupled.Move (segment p q a) s.auth (authEvent e) t.auth ∧
  Coupled.Move (PairPort.system p q dst) s.io (portEvent e) t.io

@[coder_invariant, coder_level 3] def Valid (s : State) :=
  Reachable (PairAuthority.system p q a) s.auth ∧ (PairPort.system p q dst).valid s.io ∧
  Linked p q s.auth.writer s.io.host ∧ PairPort.Clock s.io

@[coder_level 3] def Allowed (s : State) (e : Event) :=
  Screen p q i s e ∧ Coupled.Granted (segment p q a) s.auth (authEvent e) ∧
  Coupled.Granted (PairPort.system p q dst) s.io (portEvent e)

@[coder_level 3] def system : Machine State Event :=
  ⟨Init p q a,Step p q a dst i,Valid p q a dst,Allowed p q a dst i⟩

@[coder_level 3] def auth : Projection (system p q a dst i) (segment p q a) :=
  ⟨State.auth,authEvent,fun _ h => h.1,fun _ _ _ h => h.2.1⟩

@[coder_level 3] def port : Projection (system p q a dst i) (PairPort.system p q dst) where
  state := State.io
  event := portEvent
  start := by
    intro s h
    rw [h.2.2]
    exact ⟨(PairAuthority.project p q a).reachable h.1,rfl⟩
  simulate := fun _ _ _ h => h.2.2

@[coder_level 3] theorem safe : Safe (system p q a dst i) := by
  apply combine (auth p q a dst i) (port p q a dst i) (segment_safe p q a) (PairPort.safe p q dst)
    (fun s => Linked p q s.auth.writer s.io.host ∧ PairPort.Clock s.io) (fun _ => Iff.rfl)
  · intro s h; rw [h.2.2]; exact ⟨rfl,rfl⟩
  intro s e t v step
  obtain ⟨screen,left,right⟩ := step
  refine ⟨⟨screen,Coupled.granted (segment_safe p q a) v.1 left,
    Coupled.granted (PairPort.safe p q dst) v.2.1 right⟩,?_,?_⟩
  case refine_2 =>
    cases e with
    | sample => change t.io = s.io at right; rw [right]; exact v.2.2.2
    | writer => exact PairPort.clock_step p q dst v.2.2.2 right
  have same := v.2.2.1
  obtain ⟨⟨x,xs,b⟩,⟨h,c⟩⟩ := s
  obtain ⟨⟨y,ys,f⟩,⟨j,d⟩⟩ := t
  change Linked p q x h at same
  change Linked p q y j
  cases e with
  | sample r =>
    change PairAuthority.Step p q a ⟨x,xs,b⟩ (.sample r) ⟨y,ys,f⟩ at left
    change Coupled.State.mk j d = Coupled.State.mk h c at right
    cases left; cases right; exact same
  | writer e =>
    change Coupled.Step (PairPort.profile p q dst) ⟨h,c⟩ e ⟨j,d⟩ at right
    cases e with
    | localStep e =>
      cases e with
      | advance e =>
        change PairAuthority.Step p q a ⟨x,xs,b⟩ (.act e) ⟨y,ys,f⟩ at left
        have move : PairPort.Move p q dst h (.advance e) j := right.2.1
        cases left with
        | act u =>
          cases move with
          | advance other =>
            change x = _ at same; subst x
            exact deterministic p q u other
      | _ => exact False.elim right.1
    | operation op =>
      change PairAuthority.State.mk y ys f = PairAuthority.State.mk x xs b at left
      cases left
      exact parallel p q dst (ev := op) same right.2.1

end Coder.System.PairJoin
