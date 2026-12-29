import Coder.System.AnswerDispatch

/-! Insert the same failed check and matching sample on either side of
the dispatch edge. A final scope history alone cannot tell them apart. -/
namespace Coder.System.CursorTrace
open ForegroundSpine Handles HandlePath RouteWriter RouteCursor RouteLive

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : PairAuthority.Scope) (screen : Bool)

@[coder_level 2] theorem chain {c d u : Cursor} {xs ys : List Action}
    (left : Trace p q a screen c xs d) (right : Trace p q a screen d ys u) :
    Trace p q a screen c (xs ++ ys) u := by
  unfold Trace at left
  induction left with
  | nil => exact right
  | cons go _ ih => exact prepend p q a screen go (ih right)

@[coder_level 3] theorem stale {c d : Cursor} {xs : List Action}
    (bad : none ∈ c.writer.auth.observed) (run : Trace p q a screen c xs d) :
    ∀ v id, Action.send v id ∉ xs := by
  unfold Trace at run
  induction run with
  | nil => simp
  | @cons c e u es d go tail ih =>
    change Move p q a screen c e u at go
    cases go with
    | sample => simp [ih (List.mem_cons_of_mem _ bad)]
    | host => simp [ih bad]
    | send _ _ all _ => cases all none bad

@[coder_level 3] theorem resampled {c : Cursor} (sent : Sent p q a screen c) :
    let samples := [Action.sample none, .sample (some a)]
    ∃ pre z v id early late l,
      Trace p q a screen c pre z ∧ Permit p q a screen z (.send v id) ∧
      Trace p q a screen c (pre ++ samples) early ∧
      Trace p q a screen c (pre ++ Action.send v id :: samples) late ∧
      early.pc = z.pc ∧ early.marks = z.marks ∧
      early.writer.auth.observed = some a :: none :: z.writer.auth.observed ∧
      early.writer.auth.observed = late.writer.auth.observed ∧
      late.writer.auth.writer.2 = .sent l ∧ late.writer.live = SecondWriter.pending p q l ∧
      (∀ es d, Trace p q a screen early es d → ∀ val k, Action.send val k ∉ es) ∧
      (∀ es d, Trace p q a screen late es d → ∀ val k, Action.send val k ∉ es) := by
  intro samples
  obtain ⟨here,es,u,l,run,one,_,fired,mark,live,_⟩ := sent
  obtain ⟨pre,z,v,id,rfl,path,same,reach,permit,go⟩ := atSend p q a screen here run one
  have paired : z.writer.auth.observed = u.writer.auth.observed := by
    rw [same]
    have keep : ∀ s t, next p q a screen s .send = some t → s.auth.observed = t.auth.observed := by
      intro s t hit
      simp only [next] at hit
      split at hit <;> try contradiction
      split at hit <;> try contradiction
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      rfl
    exact keep _ _ fired
  let after := fun x : Cursor => {x with writer := refresh (refresh x.writer none) (some a)}
  have two (x : Cursor) : Trace p q a screen x samples (after x) :=
    prepend p q a screen (.sample none) (prepend p q a screen (.sample (some a)) .nil)
  refine ⟨pre,z,v,id,after z,after u,l,path,permit,chain p q a screen path (two z),
    chain p q a screen path (prepend p q a screen go (two u)),rfl,rfl,rfl,?_,mark,live,?_,?_⟩
  · simp [after,refresh,paired]
  · intro es d more; exact stale p q a screen (by simp [after,refresh]) more
  · intro es d more; exact stale p q a screen (by simp [after,refresh]) more

open ScreenReplay in
@[coder_level 4] theorem challenge :
    let p := profile true
    let a := PairAuthority.Controls.registered
    let c := begin p (paid true true)
    ∃ pre z v id early late,
      Trace p plan a true c pre z ∧ Permit p plan a true z (.send v id) ∧
      Trace p plan a true c (pre ++ [.sample none,.sample (some a)]) early ∧
      Trace p plan a true c (pre ++ [.send v id,.sample none,.sample (some a)]) late ∧
      early.writer.auth.observed = late.writer.auth.observed ∧
      ∀ es d, Trace p plan a true early es d → ∀ val k, Action.send val k ∉ es := by
  intro p a c
  obtain ⟨pre,z,v,id,early,late,_,path,permit,left,right,_,_,_,eq,_,_,off,_⟩ :=
    resampled p plan a true Controls.positive
  exact ⟨pre,z,v,id,early,late,path,permit,left,right,eq,off⟩

end Coder.System.CursorTrace
