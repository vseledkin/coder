import Coder.System.AuthoritySystem

/-! Provenance of a live tool offer. A saved grant is not by itself an
active grant. This slice starts disabled and permits an explicit enable in
an eligible terminal; it does not model grant inheritance on resume. -/
namespace Coder.System.Authority
open Ownership

@[coder_level 2] def Active (s : Joint) (route : Nat) : Prop :=
  s.env.shell.active = true ∧ s.env.route.route.identity = route

@[coder_level 2] def Enables (ev : Event) : Prop :=
  ∃ p, ev = .choose .terminal (.shell true true) (some p)

variable {c : Context} {s t : Joint} {route : Nat} {ev : Event}

@[coder_level 3] theorem origin (hit : Step c s ev t) (live : Active t route) :
    Active s route ∨ Enables ev := by
  cases ev with
  | inspect => rw [hit.2] at live; exact .inl live
  | work => simp only [Step] at hit; rw [hit.2.2] at live; exact .inl live
  | lock =>
    simp only [Step,sample] at hit
    obtain ⟨_,h⟩ := hit
    split at h <;> cases h <;> exact .inl live
  | choose o a r =>
    simp only [Step,sample,Bool.and_eq_true,beq_iff_eq] at hit
    split at hit
    · rename_i gate
      cases hit
      obtain ⟨rfl,_⟩ := gate
      cases a with
      | trust => exact .inl live
      | switch a =>
        simp only [Active,refresh,decideAt] at live
        split at live
        · rename_i eq; exact .inl ⟨live.1,eq.symm.trans live.2⟩
        · cases live.1
      | shell stored on =>
        cases on <;> cases stored
        · simp [Active,refresh,decideAt,BashGrants.menu] at live
        · simp [Active,refresh,decideAt,BashGrants.menu] at live
        · by_cases active : s.env.shell.active = true
          · exact .inl ⟨active,live.2⟩
          · simp [Active,refresh,decideAt,BashGrants.menu,active] at live
        · exact .inr ⟨_,rfl⟩
    · cases hit; exact .inl live

@[coder_level 2] abbrev Trace (c : Context) (seed : GoalResume.Saved) :=
  Execution (system c seed) (fun e => [e])

variable {seed : GoalResume.Saved} {xs : List Event}

-- Locate a real earlier enabling move on this route, with a valid lock at
-- the preceding state. The prefix and suffix are from the same history.
@[coder_level 3] theorem locate (run : Trace c seed s xs t) (off : s.env.shell.active = false)
    (live : Active t route) :
    ∃ pre u p v rest, xs = pre ++ .choose .terminal (.shell true true) (some p) :: rest ∧
      Trace c seed s pre u ∧ held c u.env = true ∧
      Step c u (.choose .terminal (.shell true true) (some p)) v ∧
      Active v route ∧ Trace c seed v rest t := by
  suffices aux : ∀ a ys, Trace c seed a ys t → Active a route ∨
      ∃ pre u p v rest, ys = pre ++ .choose .terminal (.shell true true) (some p) :: rest ∧
        Trace c seed a pre u ∧ held c u.env = true ∧
        Step c u (.choose .terminal (.shell true true) (some p)) v ∧
        Active v route ∧ Trace c seed v rest t by
    exact (aux s xs run).resolve_left (fun h => Bool.false_ne_true (off.symm.trans h.1))
  intro a ys history
  clear run off
  induction history with
  | nil => exact .inl live
  | @cons a ev b tail z hit after ih =>
    rcases ih live with h | ⟨pre,u,p,v,rest,rfl,head,atLock,enable,on,more⟩
    · rcases origin (show Step c a ev b from hit) h with prior | ⟨p,rfl⟩
      · exact .inl prior
      · refine .inr ⟨[],a,p,b,tail,rfl,.nil,?_,hit,h,after⟩
        change Step c a (.choose .terminal (.shell true true) (some p)) b at hit
        simp only [Step,sample,Bool.and_eq_true,beq_iff_eq] at hit
        split at hit
        · rename_i gate; exact gate.2
        · cases hit
    · exact .inr ⟨ev::pre,u,p,v,rest,rfl,.cons hit head,atLock,enable,on,more⟩

@[coder_level 3] theorem send_origin {x : Exchange} {u : Joint} (init : (system c seed).init s)
    (run : Trace c seed s xs t) (hit : Step c t (.work (.send x) true) u)
    (offer : x.request.grant.tools = true) :
    Current c t x.request.grant ∧ ∃ e ∈ xs, Enables e := by
  have ok := (safe c seed).reachable (run.reachable (.start init))
  have permits : Effects c t (.work (.send x) true) := (bridge ok hit).1
  have current : Current c t x.request.grant := permits.2
  obtain ⟨pre,_,p,_,rest,rfl,_⟩ := locate run init.2.2 (route := x.request.grant.route)
    ⟨current.2.2.2.2.2.symm.trans offer,current.2.2.2.2.1.symm⟩
  exact ⟨current,_,List.mem_append_right _ (List.mem_cons_self ..),p,rfl⟩

end Coder.System.Authority
