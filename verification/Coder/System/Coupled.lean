import Coder.System.Port

/-! Synchronize a machine with a single producer. An event cannot bypass the
protocol by choosing its own projections: the profile fixes both the host
label and which host-only labels are legal. Preserve the full event list;
filtered lists are component views, not global observations. -/
namespace Coder.System.Coupled
variable {H E K R : Type}

@[coder_level 1] structure State (H K R : Type) where
  host : H
  channel : Port.State K R := {}

@[coder_level 1] inductive Event (E K R : Type) where
  | localStep (e : E)
  | operation (e : Port.Event K R)

@[coder_level 1] structure Profile (H E K R : Type) where
  host : Machine H E
  route : Port.Event K R → Option E
  check : Event E K R → Prop
  joined : State H K R → Prop
  authority : State H K R → Event E K R → Prop

variable (p : Profile H E K R)
@[coder_level 0] def hostEvent : Event E K R → Option E
  | .localStep e => some e
  | .operation e => p.route e

@[coder_level 0] def channelEvent : Event E K R → Option (Port.Event K R)
  | .localStep _ => none
  | .operation e => some e

@[coder_level 1] def Move (m : Machine H E) (s : H) (e : Option E) (t : H) : Prop :=
  match e with
  | none => t = s
  | some a => m.step s a t

@[coder_level 1] def Granted (m : Machine H E) (s : H) (e : Option E) : Prop :=
  match e with
  | none => True
  | some a => m.permitted s a

@[coder_level 1] def Init (s : State H K R) := p.host.init s.host ∧ s.channel = {}
@[coder_level 2] def Step (s : State H K R) (e : Event E K R) (t : State H K R) :=
  p.check e ∧ Move p.host s.host (hostEvent p e) t.host ∧
  Move (Port.system K R) s.channel (channelEvent e) t.channel

@[coder_invariant, coder_level 2] def Valid (s : State H K R) :=
  p.host.valid s.host ∧ Port.Valid s.channel ∧ p.joined s

@[coder_level 2] def EffectAllowed (s : State H K R) (e : Event E K R) :=
  Granted p.host s.host (hostEvent p e) ∧
  Granted (Port.system K R) s.channel (channelEvent e) ∧ p.authority s e

@[coder_level 2] def system : Machine (State H K R) (Event E K R) :=
  ⟨Init p,Step p,Valid p,EffectAllowed p⟩

@[coder_level 2] def host : Projection (system p) p.host where
  state := State.host
  event := hostEvent p
  start := fun _ h => h.1
  simulate := fun _ _ _ h => h.2.1

@[coder_level 2] def channel : Projection (system p) (Port.system K R) where
  state := State.channel
  event := channelEvent
  start := fun _ h => h.2
  simulate := fun _ _ _ h => h.2.2

@[coder_level 2] theorem granted {m : Machine H E} (safe : Safe m) {s a t} (v : m.valid s)
    (h : Move m s a t) : Granted m s a := by
  cases a with
  | none => trivial
  | some _ => exact (safe.transition _ _ _ v h).1

@[coder_level 2] theorem safe (ok : Safe p.host)
    (init : ∀ s, Init p s → p.joined s)
    (preserve : ∀ s e t, Valid p s → Step p s e t → p.authority s e ∧ p.joined t) :
    Safe (system p) := by
  apply combine (host p) (channel p) ok Port.safe p.joined (fun _ => Iff.rfl) init
  intro s e t v step
  obtain ⟨auth,join⟩ := preserve _ _ _ v step
  exact ⟨⟨granted ok v.1 step.2.1,granted Port.safe v.2.1 step.2.2,auth⟩,join⟩

@[coder_level 2] theorem project {S F : Type} {m : Machine H E} {n : Machine S F}
    (a : Projection m n) {s xs t} (run : Execution m (fun e => [e]) s xs t) :
    Execution n (fun e => [e]) (a.state s) (xs.filterMap a.event) (a.state t) := by
  induction run with
  | nil => exact .nil
  | @cons s e t xs u h _ ih =>
    have sim := a.simulate _ _ _ h
    cases he : a.event e with
    | none => simp only [he] at sim; simpa [he,sim] using ih
    | some f => simp only [he] at sim; simpa [he] using Execution.cons sim ih

end Coder.System.Coupled
