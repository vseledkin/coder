import Coder.System.PrivateGate
import Coder.System.ScreenReplay
namespace Coder.System.RouteChecks
open Session Handles HandlePath

@[coder_level 3] theorem paid_cut (p : Bridge.Profile) (q : SecondWriter.Plan)
    (a : PairAuthority.Scope) (screen : Bool) {d obs b live edits}
    (pre : Reachable (ForegroundSpine.system p q a screen) ⟨⟨(d,.paid),obs,b⟩,live,edits⟩) :
    let state : ForegroundSpine.State := ⟨⟨(d,.paid),obs,b⟩,live,edits⟩
    let i := ForegroundSpine.inputs screen edits
    let s := WriterGate.observed p q i
    let f := expected p.cfg.limit 0
    let g := expected p.cfg.limit 1
    Handles.start p.cfg.limit = some f ∧ Aligned p.cfg s 0 f ∧
    (∀ l, ForegroundSpine.next p q a screen state .send =
        some ⟨⟨(d,.sent l),obs,false⟩,SecondWriter.pending p q l,edits⟩ ↔
      Run p.cfg s (.final f.host) (script p.cfg s 0)
        (.sent (Handles.pending p.cfg.limit 1) g.ask.value (some (dispatched s l))) ∧
      b = true ∧ (∀ x ∈ obs, x = some a) ∧
        q.turn.events = Delivery.success p.cfg ⟨SecondWriter.middle p q,a.view⟩) := by
  intro state i s f g
  obtain ⟨auth,_,link⟩ := (ForegroundSpine.safe p q a screen).reachable pre
  have eq : live = InputSource.posted p q i := link
  obtain ⟨opened,aligned,_,both,_⟩ := PrivateGate.coupled p q a auth screen p.graph edits
  refine ⟨opened,aligned,fun l => Iff.trans ?_ (both l)⟩
  constructor
  · intro stepOk
    have ready : ForegroundSpine.ready p q a screen state = true := by
      apply Classical.byContradiction; intro no
      simp [ForegroundSpine.next,state,show ForegroundSpine.ready p q a screen
        ⟨⟨(d,.paid),obs,b⟩,live,edits⟩ ≠ true from no] at stepOk
    obtain ⟨k,hit⟩ := (ForegroundSpine.send_iff p q a screen auth eq).mp ready
    have unique := Option.some.inj (stepOk.symm.trans (ForegroundSpine.fire p q a screen auth eq hit).1)
    have same : l = k := congrArg (fun z => z.live.tickets) unique
    exact same.symm ▸ hit
  · intro hit
    exact (ForegroundSpine.fire p q a screen auth eq hit).1

open Handles.Demo in
@[coder_level 4] theorem raw_repeat :
    let f := expected 3 0
    let g := expected 3 1
    let l : Sigil.Ledger := ⟨1,[key cfg 2,key cfg 1]⟩
    let x := Node.sent (pending 3 1) g.ask.value (some (dispatched s1 l))
    Run cfg s1 (.final f.host) (script cfg s1 0) x ∧
    (send (pending 3 1) g.turn.value g.context.value true true).isSome = true ∧
    (∀ j, Session.step cfg (dispatched s1 l) (.send j) = none) ∧
    ∀ es y, Run cfg s1 x es y → es = [] ∧ y = x := by
  intro f g l x
  refine ⟨Controls.reset.2.2.1,rfl,?_,fun _ _ h => terminal rfl h⟩
  intro j
  simp [Session.step,ticket,dispatched]

open Handles.Demo VisitBridge in
@[coder_level 4] theorem skip_turn :
    let log := submission ++ closeView 19 true ++ [root 21 "ask" "returned"]
    VisitLink.accepts cfg log (VisitLink.notifications cfg log) = true ∧
    Delivery.Settled cfg ⟨s1,0⟩ ∧
    (∀ y, ¬Run cfg s1 (.final (expected 3 0).host)
      ((script cfg s1 0).take 2 ++ [.ask (expected 3 1).ask.value (key cfg 2)]) y) := by
  refine ⟨by decide +kernel,positive.2.2.1,?_⟩
  have a : Aligned cfg s1 0 (expected 3 0) := ⟨positive.2.2.1,rfl,rfl⟩
  intro y h
  have sub := (single a h).1
  revert sub
  decide +kernel

end Coder.System.RouteChecks
