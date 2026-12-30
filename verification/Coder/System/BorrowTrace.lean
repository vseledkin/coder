import Coder.System.EnrolledWriter

/-! Extend the serialized authority machine at a fresh host boundary. The
setup edge carries the real lock/trust trace. A checked terminal admission
is distinct from a native choice. Once borrowed there is no dialog, lock,
branch or rotation edge. This is a single borrow, not a global allocator. -/
namespace Coder.System.Authority.BorrowTrace
open EnrolledWriter (Profile pre ctx seed base admitted waiting rebind renewed renewals joint grant)

@[coder_level 1] inductive Phase where
  | fresh | ready | selected | free | idle (xs : List Enroll.Input) | busy (xs : List Enroll.Input)

@[coder_level 2] inductive Label where
  | setup (events : List Event) | admit | release | renew (events : List Refresh.Event)
  | input (i : Enroll.Input) | borrow | act (ev : Event)

@[coder_level 1] def localOnly : Event → Prop
  | .inspect .. | .work .. => True
  | _ => False

variable (b : Profile)
@[coder_level 2] def boot := LeaseEnroll.boot (pre b) (seed b) b.host.route
@[coder_level 2] def setup := LeaseEnroll.events (pre b) b.host.route

@[coder_level 3] def dialog (xs : List Enroll.Input) (s : Joint) (i : Enroll.Input) :=
  match Enroll.choice (Enroll.screen b.host xs) i with
  | none => s
  | some _ => refresh (ctx b) s (EnrolledWriter.environment b (xs ++ [i]))

@[coder_level 3] inductive Edge : Phase × Joint → Label → Phase × Joint → Prop
  | setupPath (path : Trace (pre b) (seed b) (boot b) (setup b) (base b)) :
      Edge (.fresh,boot b) (.setup (setup b)) (.ready,base b)
  | admit : Edge (.ready,base b) .admit (.selected,admitted b)
  | release (hit : Step (pre b) (admitted b) (EnrolledWriter.release b) (waiting b)) :
      Edge (.selected,admitted b) .release (.free,waiting b)
  | renew (path : Refresh.Trace b.host.binding.descriptor b.cfg (seed b)
        (IdleClaim.idle (seed b)) (renewals b) (renewed b))
      (current : (renewed b).gate = .ready b.host.binding.lease) :
      Edge (.free,waiting b) (.renew (renewals b)) (.idle [],rebind b (waiting b))
  | input {s xs i} : Edge (.idle xs,s) (.input i) (.idle (xs ++ [i]),dialog b xs s i)
  | borrow {s xs} (quiet : (Enroll.screen b.host xs).menu = false) :
      Edge (.idle xs,s) .borrow (.busy xs,s)
  | act {s xs e t} (localEvent : localOnly e) (hit : Step (ctx b) s e t) :
      Edge (.busy xs,s) (.act e) (.busy xs,t)

@[coder_level 2] def context : Phase → Context
  | .idle _ | .busy _ => ctx b
  | _ => pre b

@[coder_level 3, coder_invariant] def Sound (u : Phase × Joint) : Prop :=
  Valid (context b u.1) u.2 ∧ match u.1 with
    | .fresh => u.2 = boot b
    | .ready => u.2 = base b
    | .selected => u.2 = admitted b
    | .free => u.2 = waiting b ∧ Ownership.authority u.2.writer.selection = none
    | .idle xs => u.2 = joint b xs
    | .busy xs => u.2.env = (joint b xs).env ∧ u.2.writer.selection = (joint b xs).writer.selection

@[coder_level 3] def Permitted (u : Phase × Joint) : Label → Prop
  | .setup es => u.2 = boot b ∧ es = setup b
  | .admit => held (pre b) u.2.env ∧ visible (pre b) u.2.env ∧ Enroll.eligible b.host
  | .release => Effects (pre b) u.2 (EnrolledWriter.release b)
  | .renew es => u.2.env.lock = (IdleClaim.idle (seed b)).lock ∧
      Ownership.authority u.2.writer.selection = none ∧ es = renewals b ∧
      (renewed b).gate = .ready b.host.binding.lease ∧ (renewed b).lock = EnrolledWriter.reclaimed b
  | .input i => ∀ xs, u.1 = .idle xs →
      (Enroll.choice (Enroll.screen b.host xs) i).isSome →
      Enroll.Dialog b.host xs ∧ ∃ on, i.event = .pick .terminal on
  | .borrow => ∀ xs, u.1 = .idle xs → (Enroll.screen b.host xs).menu = false ∧
      Current (ctx b) u.2 (grant b xs)
  | .act e => Effects (ctx b) u.2 e

@[coder_level 3] def machine : Machine (Phase × Joint) Label :=
  ⟨fun s => s = (.fresh,boot b),Edge b,Sound b,Permitted b⟩

@[coder_level 3] theorem frame {s t : Joint} {e : Event} (localEvent : localOnly e)
    (hit : Step (ctx b) s e t) : t.env = s.env ∧ t.writer.selection = s.writer.selection := by
  cases e with
  | choose | lock => contradiction
  | inspect => rw [hit.2]; exact ⟨rfl,rfl⟩
  | work a yes =>
    have h : (Ownership.machine s.writer.selection).step s.writer (a,yes) t.writer :=
      ⟨hit.2.1,congrArg Joint.writer hit.2.2⟩
    have ord := hit.1
    refine ⟨by rw [hit.2.2],(OwnerFrames.components h).1.trans ?_⟩
    cases yes <;> cases a <;> first | rfl | contradiction

@[coder_level 3] theorem checked {xs : List Enroll.Input} {i : Enroll.Input}
    (hit : (Enroll.choice (Enroll.screen b.host xs) i).isSome) :
    Enroll.Dialog b.host xs ∧ ∃ on, i.event = .pick .terminal on := by
  obtain ⟨ev,c⟩ := i
  cases ev with
  | text => contradiction
  | pick o on =>
    cases o <;> try contradiction
    refine ⟨Enroll.menu ?_,on,rfl⟩
    cases h : (Enroll.screen b.host xs).menu <;> simp [Enroll.choice,h] at hit ⊢

@[coder_level 3] theorem safe : Safe (machine b) := by
  have prior := Authority.safe (pre b) (seed b)
  obtain ⟨init,_,reach,adm,_⟩ := EnrolledWriter.opening b
  refine ⟨fun s h => ?_,fun s e t ok step => ?_⟩
  · change s = _ at h; subst s; exact ⟨prior.initial _ init,rfl⟩
  · cases step with
    | setupPath => exact ⟨⟨rfl,rfl⟩,prior.reachable reach,rfl⟩
    | admit =>
      exact ⟨⟨(LeaseEnroll.lock_eq ..).2.2.2.2.2,
        (LeaseEnroll.environment_eq ..).2.2.2.2.1,b.eligible⟩,adm,rfl⟩
    | release hit =>
      obtain ⟨allowed,valid⟩ := prior.transition (admitted b) (EnrolledWriter.release b) (waiting b) adm hit
      exact ⟨allowed,valid,rfl,rfl⟩
    | renew _ current =>
      obtain ⟨free,_,lock,_⟩ := EnrolledWriter.handoff b
      rw [EnrolledWriter.rejoined]
      exact ⟨⟨free,rfl,rfl,current,lock⟩,EnrolledWriter.valid b [],rfl⟩
    | @input s xs i =>
      have same : s = joint b xs := ok.2
      subst s
      rw [show dialog b xs (joint b xs) i = joint b (xs ++ [i]) from (EnrolledWriter.update b xs i).symm]
      refine ⟨?_,EnrolledWriter.valid b _,rfl⟩
      intro ys h
      cases h
      exact checked b
    | @borrow s xs quiet =>
      have same : s = joint b xs := ok.2
      subst s
      refine ⟨?_,ok.1,rfl,rfl⟩
      intro ys h
      cases h
      exact ⟨quiet,(EnrolledWriter.authorized b xs []).1⟩
    | act localEvent hit =>
      obtain ⟨allowed,valid⟩ := (Authority.safe (ctx b) (seed b)).transition _ _ _ ok.1 hit
      obtain ⟨env,sel⟩ := frame b localEvent hit
      exact ⟨allowed,valid,env.trans ok.2.1,sel.trans ok.2.2⟩

end Coder.System.Authority.BorrowTrace
