import Coder.System.Authority

/-! Synchronize a writer epoch with authority samples. A busy acquire, a stale
release and failed identity checks must not consume a competing writer's
permission. An accepted reply is accounted locally, not a new dispatch. -/
namespace Coder.System.Authority
open Ownership

@[coder_level 0] abbrev Policy := Option (Nat × Bool)

@[coder_level 1] inductive LockMove where
  | reclaim (process : Nat) (sample : LockIdentity.Sample)
  | idle (key : Lease.Key)

@[coder_level 1] def lockAction : LockMove → LockIdentity.Action
  | .reclaim p obs => .reclaim p obs
  | .idle k => .idle k

@[coder_level 1] def rotates : LockIdentity.Result → Bool
  | .lease (.acquired _) | .lease .abandoned => true
  | _ => false

@[coder_level 2] inductive Event where
  | choose (o : Origin) (a : Choice) (rotation : Option Policy)
  | lock (op : LockMove) (v : LockIdentity.Result) (rotation : Option Policy)
  | inspect (g : Grant) (yes : Bool)
  | work (a : Action) (yes : Bool)

@[coder_level 1] def writerLabel : Event → Option (Action × Bool)
  | .choose _ _ rotation | .lock _ _ rotation => rotation.map fun p => (.rotate p,true)
  | .inspect .. => none
  | .work a yes => some (a,yes)

@[coder_level 1] def lockLabel : Event → Option LockIdentity.Event
  | .lock op v _ => some (lockAction op,v)
  | _ => none

-- Branch installation changes the selected writer. Rotation cannot be
-- requested as an ordinary writer event, even with an otherwise valid grant.
@[coder_level 1] def ordinary : Action → Prop
  | .rotate .. | .branch .. => False
  | _ => True

@[coder_level 3] def sample (c : Context) (s : Joint) (e : Environment) (b : Bool) : Option Policy × Joint :=
  if b then (some (policy c e),refresh c s e) else (none,s)

@[coder_level 3] def Step (c : Context) (s : Joint) (ev : Event) (t : Joint) : Prop :=
  match ev with
  | .choose o a r => sample c s (decideAt c s.env a) (o == .terminal && held c s.env) = (r,t)
  | .lock op v r =>
    let (verdict,l) := LockIdentity.apply c.owner.descriptor c.config s.env.lock (lockAction op)
    v = verdict ∧ sample c s {s.env with lock := l} (rotates verdict) = (r,t)
  | .inspect g b => b = (authority s.writer.selection == some g) ∧ t = s
  | .work a b => ordinary a ∧ b = (attempt s.writer a).isSome ∧ t = {s with writer := next s.writer a}

@[coder_level 2] def Join (c : Context) (s : Joint) : Prop :=
  s.writer.selection.binding = c.owner ∧ s.writer.selection.policy = policy c s.env

@[coder_level 3] def Effects (c : Context) (s : Joint) : Event → Prop
  | .choose o _ r => r ≠ none → o = .terminal ∧ held c s.env = true
  | .lock op v _ => (LockIdentity.apply c.owner.descriptor c.config s.env.lock (lockAction op)).1 = v
  | .inspect g b => (b = true ↔ Current c s g)
  | .work a b => if b then Permit s.writer a ∧ match a with
      | .reserve _ q => Current c s q.grant
      | .send x => Current c s x.request.grant
      | _ => True
    else attempt s.writer a = none

variable {c : Context} {s t : Joint} {r : Option Policy}

@[coder_level 3] theorem sampled {e : Environment} {b : Bool} (ok : Join c s)
    (hit : sample c s e b = (r,t)) : Join c t := by
  cases b <;> simp [sample] at hit
  · rw [← hit.2]; exact ok
  · rw [← hit.2]; exact ⟨ok.1,rfl⟩

@[coder_level 3] theorem still {a : Action} (ord : ordinary a) (ok : Join c s) :
    Join c {s with writer := next s.writer a} := by
  unfold next
  cases hit : attempt s.writer a with
  | none => exact ok
  | some u =>
    have bind := OwnerFrames.outside hit .binding (by
      cases a <;> simp [ordinary,OwnerFrames.writes] at *
      · rename_i i; cases i.cmd <;> simp
      · rename_i a; cases a <;> simp)
    have pol := OwnerFrames.outside hit .policy (by
      cases a <;> simp [ordinary,OwnerFrames.writes] at *
      · rename_i i; cases i.cmd <;> simp
      · rename_i a; cases a <;> simp)
    exact ⟨Eq.trans (Eq.symm bind) ok.1,Eq.trans (Eq.symm pol) ok.2⟩

@[coder_level 3] theorem bridge {ev : Event} (ok : Valid c s) (hit : Step c s ev t) :
    Effects c s ev ∧ Join c t := by
  cases ev with
  | choose o a r =>
    refine ⟨?_,sampled ok.2.2 hit⟩
    simp only [Step,sample,Effects,Bool.and_eq_true,beq_iff_eq] at hit ⊢
    split at hit
    · exact fun _ => by assumption
    · exact fun h => False.elim (h (congrArg Prod.fst hit.symm))
  | lock op v r =>
    simp only [Step] at hit
    exact ⟨hit.1.symm,sampled ok.2.2 hit.2⟩
  | inspect g b =>
    simp only [Step] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨beq_iff_eq.trans (current_iff ok),ok.2.2⟩
  | work a b =>
    simp only [Step] at hit
    obtain ⟨ord,rfl,rfl⟩ := hit
    refine ⟨?_,still ord ok.2.2⟩
    cases h : attempt s.writer a with
    | none => exact h
    | some u =>
      have permit := (accepted ok.1 h).1
      refine ⟨permit,?_⟩
      cases a with
      | reserve => exact (current_iff ok).mp permit.2.1
      | send => exact (current_iff ok).mp permit.1
      | _ => trivial

end Coder.System.Authority
