import Coder.System.ConsentTrail

/-! Last rising edge in the fixed-owner writer. The suffix certifies that
no intermediate state lost the *live* bit or changed the selected route.
This need not be the latest redundant dialog, trust sample or lease epoch.
Inheritance on a new open is a separate rule in the peer model. -/
namespace Coder.System.Authority.LiveChoice
open Ownership

@[coder_level 3] def interval (c : Context) (seed : GoalResume.Saved) (route : Nat) :=
  {system c seed with step := fun s e t => Active s route ∧ Step c s e t ∧ Active t route}

@[coder_level 3] abbrev Kept (c : Context) (seed : GoalResume.Saved) (route : Nat) :=
  Execution (interval c seed route) (fun e => [e])

variable {c : Context} {seed : GoalResume.Saved} {s t : Joint} {xs : List Event} {route : Nat}

@[coder_level 3] def Edge (c : Context) (seed : GoalResume.Saved) (route : Nat)
    (s : Joint) (xs : List Event) (t : Joint) : Prop :=
  ∃ pre u p v rest, xs = pre ++ .choose .terminal (.shell true true) (some p) :: rest ∧
    Trace c seed s pre u ∧ held c u.env = true ∧ u.env.shell.active = false ∧
    u.env.route.route.identity = route ∧ Step c u (.choose .terminal (.shell true true) (some p)) v ∧
    Active v route ∧ v.env.shell.grants c.owner.root.record = some route ∧ Kept c seed route v rest t

@[coder_level 3] theorem last (run : Trace c seed s xs t) (live : Active t route) :
    (Active s route ∧ Kept c seed route s xs t) ∨ Edge c seed route s xs t := by
  induction run with
  | nil => exact .inl ⟨live,.nil⟩
  | @cons a ev b tail z hit after ih =>
    change Step c a ev b at hit
    rcases ih live with ⟨now,rest⟩ | ⟨pre,u,p,v,ys,rfl,head,more⟩
    · by_cases was : Active a route
      · exact .inl ⟨was,.cons ⟨was,hit,now⟩ rest⟩
      obtain ⟨p,rfl⟩ := (origin hit now).resolve_left was
      refine .inr ⟨[],a,p,b,tail,rfl,.nil,?_,?_,?_,hit,now,?_,rest⟩
      all_goals
        simp only [Step,sample,Bool.and_eq_true,beq_iff_eq] at hit
        split at hit
        · rename_i gate
          cases hit
          have same : a.env.route.route.identity = route := now.2
          have off : a.env.shell.active = false := Bool.eq_false_iff.mpr (fun h => was ⟨h,same⟩)
          first | exact gate.2 | exact off | exact same |
            simp [refresh,decideAt,BashGrants.menu,BashGrants.write,off,same]
        · cases hit
    · exact .inr ⟨ev::pre,u,p,v,ys,rfl,.cons hit head,more⟩

@[coder_level 3] theorem dispatch {x : Exchange} {u : Joint} (init : (system c seed).init s)
    (run : Trace c seed s xs t) (hit : Step c t (.work (.send x) true) u)
    (tools : x.request.grant.tools = true) :
    Current c t x.request.grant ∧ Edge c seed x.request.grant.route s xs t := by
  have now := (send_origin init run hit tools).1
  have live : Active t x.request.grant.route := ⟨now.2.2.2.2.2.symm.trans tools,now.2.2.2.2.1.symm⟩
  exact ⟨now,(last run live).resolve_left (fun h => Bool.false_ne_true (init.2.2.symm.trans h.1.1))⟩

end Coder.System.Authority.LiveChoice
