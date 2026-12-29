import Coder.System.RouteLive

/-! The old request is still prepared. A discrepant observation need not
invalidate its private handles to prevent reuse of this writer segment. -/
namespace Coder.System.StaleWindow
open RouteCursor RouteLive
open PairAuthority (Scope record)

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : Scope) (screen : Bool)
variable {z u : Cursor} {v : Handles.Value} {id : Sigil.Visit}

@[coder_level 1] def again (z : Cursor) (b a : Scope) : Cursor :=
  {z with writer := refresh (refresh z.writer (some b)) (some a)}

-- Host steps may still occur. Do not infer an unchanged PC or consumption
-- of a pending private token from invalidation of the writer.
@[coder_invariant, coder_level 3] def Blocked (z : Cursor) : Prop :=
  ∀ es d, Trace p q a screen z es d →
    d.writer.live = z.writer.live ∧ d.writer.auth.writer = z.writer.auth.writer ∧
    ∀ val k, Action.send val k ∉ es ∧ ¬ Permit p q a screen d (.send val k) ∧
      ∀ w, ¬ Move p q a screen d (.send val k) w

@[coder_level 3] theorem retained {b : Scope} (bad : b ≠ a)
    (seen : some b ∈ z.writer.auth.observed) : Blocked p q a screen z := by
  intro es d run
  unfold Trace at run
  induction run with
  | nil =>
    refine ⟨rfl,rfl,fun val k => ⟨by simp,?_,?_⟩⟩
    · intro permit
      have allowed : ForegroundSpine.Allowed p q a screen _ .send := permit.1
      have paid : _ = SecondWriter.Point.paid := allowed.2.2.1
      have off := PairAuthority.invalidated p q a (s := _) (t := _) (.nil) seen
        (fun eq => bad (Option.some.inj eq)) (by rw [paid]; rfl) (SecondWriter.deliver p q)
      exact off.1 allowed.2.1
    · intro w go
      cases go with
      | send _ _ all _ => exact bad (Option.some.inj (all _ seen))
  | @cons c e t es d step _ ih =>
    change Move p q a screen c e t at step
    cases step with
    | sample =>
      obtain ⟨live,desk,off⟩ := ih (List.mem_cons_of_mem _ seen)
      exact ⟨live,desk,fun val k => ⟨by simp [(off val k).1],(off val k).2⟩⟩
    | host =>
      obtain ⟨live,desk,off⟩ := ih seen
      exact ⟨live,desk,fun val k => ⟨by simp [(off val k).1],(off val k).2⟩⟩
    | send _ _ all _ => exact (bad (Option.some.inj (all _ seen))).elim

-- The record alias derives from terminal.session and cwd, not cfg.owner.
-- Require both correspondences explicitly: the record is not a Scope read.
@[coder_level 3] theorem incompatible {old disk : Stale.Record} {b : Scope}
    (registered : old.identity = (record a old.stamp).identity)
    (observed : disk.identity = (record b disk.stamp).identity)
    {force s cap} (failed : Stale.enter old disk force s cap = none)
    (seen : some b ∈ z.writer.auth.observed) : Blocked p q a screen z := by
  have diff := (Stale.guard old disk force s cap).1.mp failed
  refine retained p q a screen (b := b) ?_ seen
  intro eq
  subst b
  exact diff (observed.trans registered.symm)

-- Compare branches of a single actual send-enabled cursor. The same
-- prepared ask survives both samples. Only the joined edge cares about b.
@[coder_level 3] theorem compare (here : Reachable (machine p q a screen) z)
    (go : Move p q a screen z (.send v id) u) (b : Scope) :
    let r := again z b a
    Trace p q a screen z [.sample (some b),.sample (some a)] r ∧
    Reachable (machine p q a screen) r ∧ r.pc = z.pc ∧ r.marks = z.marks ∧
    (∃ y, HandlePath.Step p.cfg (RouteWriter.session p q screen r.writer.edits)
      r.pc [.ask v id] y) ∧
    ((∃ w, Move p q a screen r (.send v id) w) ↔ b = a) ∧
    (b ≠ a → Blocked p q a screen r) := by
  intro r
  have path : Trace p q a screen z [.sample (some b),.sample (some a)] r :=
    prepend p q a screen (.sample _) (prepend p q a screen (.sample _) .nil)
  have seen : some b ∈ r.writer.auth.observed := by simp [r,again,refresh]
  refine ⟨path,path.reachable here,rfl,rfl,?_,⟨?_,?_⟩,fun bad => retained p q a screen bad seen⟩
  · cases go with | send edge _ _ _ => exact ⟨_,edge⟩
  · rintro ⟨w,edge⟩
    refine Classical.byContradiction fun bad => ?_
    exact ((retained p q a screen bad seen [] r .nil).2.2 v id).2.2 w edge
  · rintro rfl
    cases go with
    | send edge _ all log =>
      refine ⟨_,.send edge rfl ?_ log⟩
      simpa [refresh] using all

-- Both substitutions keep the private transition available. Only one
-- fails the same-stamp record probe. Neither needs a second writer.
open ScreenReplay in
@[coder_level 4] theorem witness :
    let p := profile true
    let a := PairAuthority.Controls.registered
    let old := record a 9
    let moved := {a with terminal := {a.terminal with session := 102}}
    let expired := {a with grantEpoch := 150}
    ∃ z v id u, Reachable (machine p plan a true) z ∧ Move p plan a true z (.send v id) u ∧
      (∀ b, let r := again z b a
        Trace p plan a true z [.sample (some b),.sample (some a)] r ∧
        Reachable (machine p plan a true) r ∧
        ∃ y, HandlePath.Step p.cfg (RouteWriter.session p plan true r.writer.edits)
          r.pc [.ask v id] y) ∧
      (∃ w, Move p plan a true (again z a a) (.send v id) w) ∧
      (∀ s cap, Stale.enter old (record moved 9) false s cap = none) ∧
      Blocked p plan a true (again z moved a) ∧
      Refresh.check false (Stale.sample old (record expired 9)) = .current ∧
      Blocked p plan a true (again z expired a) := by
  intro p a old moved expired
  obtain ⟨here,es,u,_,run,one,_⟩ := Controls.positive
  obtain ⟨_,z,v,id,_,_,_,reach,_,go⟩ := atSend p plan a true here run one
  have cut := compare p plan a true reach go
  have reject (s cap) : Stale.enter old (record moved 9) false s cap = none :=
    (Stale.guard ..).1.mpr (by decide +kernel)
  refine ⟨z,v,id,u,reach,go,?_,(cut a).2.2.2.2.2.1.mpr rfl,reject,?_,rfl,
    (cut expired).2.2.2.2.2.2 (by decide +kernel)⟩
  · intro b
    obtain ⟨path,live,_,_,ask,_⟩ := cut b
    exact ⟨path,live,ask⟩
  · exact incompatible p plan a true (b := moved) rfl rfl
      (reject (AccountedGoal.start old.identity.id) none) (by simp [again,refresh])

end Coder.System.StaleWindow
