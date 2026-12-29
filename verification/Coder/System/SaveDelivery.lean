import Coder.System.SavePort

/-! Consuming is enabled exactly for a queued result, not merely one the
host could have received. A rejected substitute cannot destroy the queue. -/
namespace Coder.System.SavePort
open Bridge (Ack)
variable (p : Bridge.Profile) (dst : Fence.Address)
@[coder_level 1] abbrev Trace := Execution (system p dst) (fun e => [e])

@[coder_level 3] theorem evidence {s : State} {k r} (reach : Reachable (system p dst) s)
    (q : s.channel.queue = some (k,r)) :
    s.channel.slot = some (k,.answered r) ∧ Pending dst s.host k ∧ fits k r ∧
    Fence.Accept dst s.host (packet k r) := by
  have v := (safe p dst).reachable reach
  have eq := v.2.1.2 k r q
  have pen := occupied dst v.2.2 eq
  exact ⟨eq,pen.1,pen.2 _ rfl,accept dst pen.1 (pen.2 _ rfl)⟩

@[coder_level 3] theorem enabled {s : State} (reach : Reachable (system p dst) s) (k r) :
    (∃ t, (system p dst).step s (.operation (.consume k r)) t) ↔ s.channel.queue = some (k,r) := by
  constructor
  · rintro ⟨t,hit⟩; exact ((safe p dst).dispatch reach hit).2.1.2
  · intro eq
    have routeOK := (evidence p dst reach eq).2.2.2
    have host := (Coupled.host (profile p dst)).reachable reach
    obtain ⟨_,t,h⟩ := (Fence.exact_route p host dst _).mp routeOK
    exact ⟨⟨t,_⟩,trivial,h,Port.Step.consume eq⟩

@[coder_level 2] theorem refusal (s : State) (k r) (t : State) :
    (system p dst).step s (.operation (.reject k r)) t ↔ s.channel.queue ≠ some (k,r) ∧ t = s := by
  constructor
  · rintro ⟨_,h,g⟩
    change t.host = s.host at h
    change Port.Step s.channel (.reject k r) t.channel at g
    obtain ⟨s,c⟩ := s; obtain ⟨t,d⟩ := t
    change t = s at h; subst t
    cases g with | reject bad => exact ⟨bad,rfl⟩
  · rintro ⟨bad,rfl⟩; exact ⟨trivial,rfl,Port.Step.reject bad⟩

@[coder_level 3] theorem substitute {s : State} {k r} (reach : Reachable (system p dst) s)
    (eq : s.channel.queue = some (k,r)) (j a) (bad : (j,a) ≠ (k,r)) :
    (system p dst).step s (.operation (.reject j a)) s ∧
    (∀ t, ¬ (system p dst).step s (.operation (.consume j a)) t) ∧
    ∃ t, (system p dst).step s (.operation (.consume k r)) t := by
  have deny : s.channel.queue ≠ some (j,a) := fun h => bad (Option.some.inj (h.symm.trans eq))
  exact ⟨(refusal p dst _ _ _ _).mpr ⟨deny,rfl⟩,
    fun _ hit => deny ((enabled p dst reach _ _).mp ⟨_,hit⟩),(enabled p dst reach _ _).mpr eq⟩

@[coder_level 3] theorem retired {s t u : State} {k r xs}
    (hit : (system p dst).step s (.operation (.consume k r)) t) (tail : Trace p dst t xs u) :
    Bridge.Retired k.attempt u.host.window ∧
    (∀ j : Key, j.attempt = k.attempt → ∀ v, ¬ (system p dst).step u (.operation (.issue j)) v) ∧
    ∀ j : Key, j.attempt = k.attempt → ∀ a v, ¬ (system p dst).step u (.operation (.consume j a)) v := by
  have host : Bridge.Step p s.host (r.event k.writer k.attempt) t.host := hit.2.1
  have past : Bridge.Retired k.attempt t.host.window := by
    obtain ⟨t,d⟩ := t; obtain ⟨s,c⟩ := s
    change Bridge.Step p s _ t at host
    cases r <;> cases host <;> first | exact Nat.lt_succ_self _ | trivial
  have later : Bridge.Retired k.attempt u.host.window := by
    clear hit host
    induction tail with
    | nil => exact past
    | @cons s e t ys v h _ ih =>
      apply ih
      have sim := (Coupled.host (profile p dst)).simulate _ _ _ h
      change Coupled.Move (Bridge.system p) s.host (Coupled.hostEvent (profile p dst) e) t.host at sim
      unfold Coupled.Move at sim
      split at sim
      · rwa [sim]
      · exact Bridge.advances p past sim
  refine ⟨later,?_,?_⟩
  · intro j eq v h
    have issue : Bridge.Step p u.host (.write j.writer j.attempt j.binding) v.host := h.2.1
    rw [←eq] at later
    obtain ⟨u,c⟩ := u; obtain ⟨v,d⟩ := v
    change Bridge.Step p u _ v at issue
    cases issue; exact Nat.lt_irrefl _ later
  · intro j eq a v h
    have consume : Bridge.Step p u.host (a.event j.writer j.attempt) v.host := h.2.1
    rw [←eq] at later
    obtain ⟨u,c⟩ := u; obtain ⟨v,d⟩ := v
    change Bridge.Step p u _ v at consume
    cases a <;> cases consume <;> exact Nat.lt_irrefl _ later

@[coder_level 3] theorem uncertain {s t u : State} {k xs}
    (hit : (system p dst).step s (.operation (.consume k .uncertain)) t) (tail : Trace p dst t xs u) :
    u.host.front = s.host.front ∧ u.host.desk = s.host.desk ∧
    u.host.window = .owed k.writer (.unknown k.attempt) ∧
    (∀ j v, ¬ (system p dst).step u (.operation (.issue j)) v) ∧
    ∀ j a v, ¬ (system p dst).step u (.operation (.consume j a)) v := by
  have later : Bridge.Trace p t.host _ u.host := Coupled.project (Coupled.host (profile p dst)) tail
  obtain ⟨_,front,desk,window,_,off,blocked⟩ := Bridge.no_replay p (s := s.host)
    (k := k.writer) (a := k.attempt) hit.2.1 later
  exact ⟨front,desk,window,fun j v h => off _ _ _ v.host h.2.1,
    fun j a v h => (blocked j.writer j.attempt a).2 v.host h.2.1⟩
end Coder.System.SavePort
