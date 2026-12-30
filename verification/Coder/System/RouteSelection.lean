import Coder.System.ConsentPath
import Coder.System.AuthoritySystem

/-! Boundary between the conservative writer monitor and native reselection.
The former drops local permission on an identity change; the latter can
restore it from an exact saved fingerprint. The old reservation cannot use
the new selection even when the eventual policy is equal. -/
namespace Coder.System.Authority.RouteSelection
open Ownership

@[coder_level 1] def site (c : Context) : ConsentPath.Site := ⟨c.owner.root.record,c.projectKey⟩

@[coder_level 2] def snapshot (e : Environment) : ConsentPath.State := ⟨e.route,e.shell,e.trust⟩

@[coder_level 2] def project : Choice → ConsentPath.Event
  | .trust b => .project b
  | .shell w b => .tools true w (some b)
  | .switch a => .connect a

@[coder_level 3] def select (c : Context) (s : Joint) (a : Choice) : Joint :=
  let result := ConsentPath.advance (site c) (snapshot s.env) (project a)
  refresh c s ⟨s.env.lock,result.projects,result.session,result.chat⟩

variable {c : Context} {s : Joint}

-- Apply only after a held terminal sample. Merely carrying a restored bit
-- does not transfer the previous writer's send permission.
@[coder_level 3] theorem rotate (ok : Valid c s) (a : Choice) :
    let t := select c s a
    Valid c t ∧ t.writer.outstanding = s.writer.outstanding ∧
    t.writer.journal = s.writer.journal ∧ (∀ x, launch t.writer x = none) ∧
    snapshot t.env = ConsentPath.advance (site c) (snapshot s.env) (project a) := by
  intro t
  have h := refreshed (e := t.env) ok (show LockIdentity.Valid _ _ t.env.lock from ok.2.1)
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,rfl⟩

@[coder_level 3] theorem same (c : Context) (s : Joint) (a : Choice)
    (unchanged : ∀ att, a = .switch att → Connection.step s.env.route att = s.env.route) :
    select c s a = refresh c s (decideAt c s.env a) := by
  cases a with
  | switch att => simp [select,project,decideAt,ConsentPath.advance,snapshot,unchanged att rfl]
  | _ => rfl

@[coder_level 3] theorem switched (c : Context) (s : Joint) (a : Connection.Attempt)
    (changed : (Connection.step s.env.route a).route.identity ≠ s.env.route.route.identity) :
    let old := decideAt c s.env (.switch a)
    let now := (select c s (.switch a)).env
    old.shell.active = false ∧ old.route = now.route ∧ old.trust = now.trust ∧
    old.lock = now.lock ∧ old.shell.grants = now.shell.grants ∧
    (now.shell.active = true ↔ s.env.shell.grants c.owner.root.record = some now.route.route.identity) ∧
    (s.env.shell.grants c.owner.root.record = some s.env.route.route.identity → now.shell.active = false) := by
  have moved : (Connection.step s.env.route a).epoch ≠ s.env.route.epoch := by
    unfold Connection.step at changed ⊢
    split at * <;> simp_all
  simp only [decideAt,changed,ite_false,select,project,refresh,snapshot,ConsentPath.advance,moved]
  exact ⟨trivial,trivial,trivial,trivial,rfl,ConsentPath.restored ..,fun h => Connection.no_grant_transfer _ _ _ _ h changed⟩

-- When live permission is restored, the originating Enable can be before
-- multiple connection changes and need not be the last action.
@[coder_level 3] theorem inherited (c : Context) (s : Joint) (a : Connection.Attempt)
    (changed : (Connection.step s.env.route a).route.identity ≠ s.env.route.route.identity)
    (tools : (select c s (.switch a)).env.shell.active = true)
    (start : ConsentPath.State) (es : List ConsentPath.Event)
    (prior : ConsentPath.run (site c) start es = snapshot s.env)
    (empty : start.chat.grants (site c).key = none) :
    ∃ pre post, es = pre ++ .tools true true (some true) :: post ∧
      let t := ConsentPath.run (site c) start pre
      t.chat.active = false ∧ t.session.route.identity = (select c s (.switch a)).env.route.route.identity ∧
      ConsentPath.Retained (site c) (ConsentPath.advance (site c) t (.tools true true (some true)))
        post t.session.route.identity := by
  let id := (select c s (.switch a)).env.route.route.identity
  have saved : (ConsentPath.run (site c) start es).chat.grants (site c).key = some id := by
    rw [prior]; exact (switched c s a changed).2.2.2.2.2.1.mp tools
  rcases ConsentPath.origin _ _ _ _ saved with held|⟨pre,post,split,off,route,_,stable⟩
  · have clash : start.chat.grants (site c).key = some id := held [] es rfl
    rw [empty] at clash; contradiction
  · exact ⟨pre,post,split,off,route,route.symm ▸ stable⟩

end Coder.System.Authority.RouteSelection
