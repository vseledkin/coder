import Coder.System.AnswerDispatch
import Coder.System.ForegroundSpine
import Coder.System.Continuation

/-! Use the actual private ask, not merely a matching callback report.
The authority projection and the continuation replay share that edge. -/
namespace Coder.System.TurnEdge
open ForegroundSpine RouteCursor SecondWriter Continuation

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (screen : Bool)
variable {z u : Cursor} {v : Handles.Value} {id : Sigil.Visit}

@[coder_level 3] theorem issued (here : Reachable (machine p q a screen) z)
    (go : Move p q a screen z (.send v id) u) (xs : List (Option Nat)) :
    let s := middle p q
    let w := PendingInputs.latched u.writer.live (xs.map latch)
    let t := PendingInputs.latched (Turns.next p.cfg s q.turn) (xs.map latch)
    PairAuthority.Access p q a z.writer.auth.writer.1 z.writer.auth.observed ∧
    z.writer.live = s ∧ id = two p q ∧
    u.writer.auth.observed = z.writer.auth.observed ∧ u.writer.auth.sampled = false ∧
    Issued p.cfg s q.turn xs w t := by
  obtain ⟨_,edge,_,_,_,_,key,_⟩ := CursorTrace.origin p q a screen here go
  have pre := ((RouteCursor.safe p q a screen).reachable here).1
  have paid : z.writer.auth.writer.2 = .paid := stage p q a screen edge
  have ok := (ForegroundSpine.safe p q a screen).reachable pre
  have auth : PairAuthority.EffectAllowed p q a z.writer.auth (.act (deliver p q)) :=
    ((ForegroundSpine.safe p q a screen).dispatch pre (e := .send) edge).2.1
  have allowed := auth.2.1
  rw [paid] at allowed
  have desk := (PairAuthority.safe p q a).reachable ok.1
  have line := desk.2.1.2.1
  rw [paid] at line
  have ready := paid_window p q line
  obtain ⟨send,act,_⟩ := simulate p q a screen ok edge
  have motion : PairAuthority.Step p q a z.writer.auth (.act (deliver p q)) u.writer.auth := act
  obtain ⟨_,_,same,off⟩ := PairAuthority.frame p q a motion
  have move : Session.step p.cfg z.writer.live (.send (two p q)) = some u.writer.live := send
  have after := ((ForegroundSpine.safe p q a screen).transition _ .send _ ok edge).2
  have done := (PairAuthority.safe p q a).reachable after.1
  obtain ⟨_,edits,_,_,mark,tickets,_⟩ := ForegroundSpine.splice p q a screen ⟨0,0⟩ ok edge
  have point : u.writer.auth.writer.2 = .sent u.writer.live.tickets := by
    rw [tickets]; exact mark
  have history := done.2.1.2.2
  rw [point] at history
  have host : Turns.Delivered p.cfg (middle p q) q.turn := history.2.1
  have eq := ok.2.2
  unfold Link at eq
  rw [paid] at eq
  have link := after.2.2
  unfold Link at link
  rw [point] at link
  have empty := link.2.1
  rw [edits] at empty
  have clean : z.writer.live = middle p q := by
    rw [eq]; simp [InputSource.posted,empty,PendingInputs.latched,middle]
  rw [clean] at move
  obtain ⟨w,issued⟩ := issue p.cfg _ _ xs ready host
  obtain ⟨y,step,rest⟩ := (PendingInputs.cons_iff _ _ _ _ _).mp issued.run
  have eqy : y = u.writer.live := Option.some.inj (step.symm.trans move)
  subst y
  have eqw := (PendingInputs.endpoint _ _ _ _).mp rest
  subst w
  exact ⟨allowed.2.1,clean,key,same,off,issued⟩

end Coder.System.TurnEdge
